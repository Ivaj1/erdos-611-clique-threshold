import Mathlib
open Finset Classical

namespace E611
set_option autoImplicit false

/-- `S` is independent in `H`. -/
def Indep {V : Type*} (H : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y

/-- `I` is a maximal independent set: independent and dominating. -/
def MIS {V : Type*} (H : SimpleGraph V) (I : Finset V) : Prop :=
  Indep H I ∧ ∀ v, v ∉ I → ∃ u ∈ I, H.Adj v u

lemma exists_mis {V : Type*} [Fintype V] (H : SimpleGraph V) (S : Finset V) (hS : Indep H S) :
    ∃ I, MIS H I ∧ S ⊆ I := by
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image
    ((univ : Finset (Finset V)).filter (fun I => Indep H I ∧ S ⊆ I)) Finset.card ⟨S, by simp [hS]⟩
  simp only [mem_filter, mem_univ, true_and] at hI hmax
  refine ⟨I, ⟨hI.1, fun v hv => ?_⟩, hI.2⟩
  by_contra hcon
  push Not at hcon
  have h1 : Indep H (insert v I) := by
    intro x hx y hy hxy
    rcases mem_insert.1 hx with rfl | hx'
    · rcases mem_insert.1 hy with rfl | hy'
      · exact H.loopless.irrefl _ hxy
      · exact hcon y hy' hxy
    · rcases mem_insert.1 hy with rfl | hy'
      · exact hcon x hx' hxy.symm
      · exact hI.1 x hx' y hy' hxy
  have := hmax (insert v I) ⟨h1, hI.2.trans (subset_insert _ _)⟩
  rw [card_insert_of_notMem hv] at this
  omega

/-- Multicolour Ramsey for pairs. -/
theorem ramsey {κ : Type*} [Fintype κ] [Nonempty κ] : ∀ (s : ℕ) (M : κ → ℕ), ∑ c, M c = s →
    ∃ N : ℕ, ∀ {α : Type*} (S : Finset α) (Q : κ → α → α → Prop),
      (∀ c x y, Q c x y → Q c y x) → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ c, Q c x y) → N ≤ S.card →
      ∃ c, ∃ T ⊆ S, M c ≤ T.card ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Q c x y := by
  intro s
  induction s with
  | zero =>
    intro M hM
    refine ⟨0, fun S Q _ _ _ => ⟨Classical.arbitrary κ, ∅, empty_subset _, ?_, by simp⟩⟩
    have := (Finset.sum_eq_zero_iff.1 hM) (Classical.arbitrary κ) (mem_univ _)
    simp [this]
  | succ s ih =>
    intro M hM
    by_cases h0 : ∃ c, M c = 0
    · obtain ⟨c, hc⟩ := h0
      exact ⟨0, fun S Q _ _ _ => ⟨c, ∅, empty_subset _, by simp [hc], by simp⟩⟩
    push Not at h0
    have key : ∀ c, ∑ d, (Function.update M c (M c - 1)) d = s := by
      intro c
      have h1 := Finset.sum_update_of_mem (mem_univ c) M (M c - 1)
      have h2 := Finset.add_sum_erase univ M (mem_univ c)
      have h3 := h0 c
      rw [h1, ← Finset.erase_eq]
      omega
    choose N hN using fun c => ih _ (key c)
    refine ⟨1 + ∑ c, N c, fun {α} S Q hsym htot hcard => ?_⟩
    have hne : S.Nonempty := card_pos.1 (by omega)
    obtain ⟨x, hx⟩ := hne
    let P : κ → Finset α := fun c => (S.erase x).filter (Q c x)
    have hcov : S.erase x ⊆ univ.biUnion P := by
      intro y hy
      obtain ⟨c, hc⟩ := htot x hx y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm
      exact mem_biUnion.2 ⟨c, mem_univ _, mem_filter.2 ⟨hy, hc⟩⟩
    have hle : ∑ c, N c ≤ ∑ c, (P c).card := by
      have h1 := (card_le_card hcov).trans card_biUnion_le
      rw [card_erase_of_mem hx] at h1
      omega
    obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le univ_nonempty hle
    obtain ⟨d, T, hT, hTc, hTQ⟩ := hN c (P c) Q hsym
      (fun u hu v hv huv => htot u (mem_of_mem_erase (mem_filter.1 hu).1) v
        (mem_of_mem_erase (mem_filter.1 hv).1) huv) hc
    have hTS : T ⊆ S := fun u hu => mem_of_mem_erase (mem_filter.1 (hT hu)).1
    by_cases hdc : d = c
    · subst hdc
      have hxT : x ∉ T := fun h => (ne_of_mem_erase (mem_filter.1 (hT h)).1) rfl
      refine ⟨d, insert x T, insert_subset hx hTS, ?_, ?_⟩
      · rw [card_insert_of_notMem hxT]
        rw [Function.update_self] at hTc
        omega
      · intro u hu v hv huv
        rcases mem_insert.1 hu with rfl | hu'
        · rcases mem_insert.1 hv with rfl | hv'
          · exact absurd rfl huv
          · exact (mem_filter.1 (hT hv')).2
        · rcases mem_insert.1 hv with rfl | hv'
          · exact hsym _ _ _ (mem_filter.1 (hT hu')).2
          · exact hTQ u hu' v hv' huv
    · refine ⟨d, T, hTS, ?_, hTQ⟩
      rwa [Function.update_of_ne hdc] at hTc

lemma greedy {α : Type*} (S : Finset α) (bad : α → α → Prop) (hsym : ∀ x y, bad x y → bad y x)
    (D : ℕ) (hD : ∀ x ∈ S, (S.filter (bad x)).card ≤ D) :
    ∀ R : ℕ, R * (D + 1) ≤ S.card →
      ∃ T ⊆ S, T.card = R ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ bad x y := by
  intro R
  induction R with
  | zero => exact fun _ => ⟨∅, empty_subset _, rfl, by simp⟩
  | succ R ih =>
    intro hR
    obtain ⟨T, hTS, hTc, hT⟩ := ih (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ R)) hR)
    let U := T.biUnion (fun x => insert x (S.filter (bad x)))
    have hU : U.card ≤ R * (D + 1) := by
      rw [← hTc]
      refine card_biUnion_le_card_mul _ _ _ fun x hx => ?_
      exact (card_insert_le _ _).trans (Nat.succ_le_succ (hD x (hTS hx)))
    have : ∃ y ∈ S, y ∉ U := by
      by_contra hcon
      push Not at hcon
      have := card_le_card hcon
      have h3 : (R + 1) * (D + 1) = R * (D + 1) + (D + 1) := by ring
      omega
    obtain ⟨y, hyS, hyU⟩ := this
    have hy : ∀ x ∈ T, y ≠ x ∧ ¬ bad x y := by
      intro x hx
      have h1 : y ∉ insert x (S.filter (bad x)) := fun h => hyU (mem_biUnion.2 ⟨x, hx, h⟩)
      rw [mem_insert, mem_filter] at h1
      push Not at h1
      exact ⟨h1.1, h1.2 hyS⟩
    have hyT : y ∉ T := fun h => (hy y h).1 rfl
    refine ⟨insert y T, insert_subset hyS hTS, by rw [card_insert_of_notMem hyT, hTc], ?_⟩
    intro u hu v hv huv
    rcases mem_insert.1 hu with rfl | hu'
    · rcases mem_insert.1 hv with rfl | hv'
      · exact absurd rfl huv
      · exact fun h => (hy v hv').2 (hsym _ _ h)
    · rcases mem_insert.1 hv with rfl | hv'
      · exact (hy u hu').2
      · exact hT u hu' v hv' huv

/-- Bonferroni-type bound. -/
lemma sum_le_biUnion {ι α : Type*} (S : ι → Finset α) (l : ℝ) (hl : 0 ≤ l) (T : Finset ι)
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ((S x ∩ S y).card : ℝ) ≤ l) :
    ∑ x ∈ T, ((S x).card : ℝ) ≤ ((T.biUnion S).card : ℝ) + (T.card : ℝ) ^ 2 * l := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have ih' := ih fun x hx y hy => h x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
    rw [sum_insert ha, biUnion_insert, card_insert_of_notMem ha]
    have h1 : ((S a ∪ T.biUnion S).card : ℝ) + ((S a ∩ T.biUnion S).card : ℝ)
        = (S a).card + (T.biUnion S).card := by exact_mod_cast card_union_add_card_inter _ _
    have h2 : ((S a ∩ T.biUnion S).card : ℝ) ≤ T.card * l := by
      rw [inter_biUnion]
      have h3 : ((T.biUnion fun x => S a ∩ S x).card : ℝ) ≤ ∑ x ∈ T, ((S a ∩ S x).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      refine h3.trans ?_
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun x hx => ?_
      exact h a (mem_insert_self _ _) x (mem_insert_of_mem hx) (fun h => ha (h ▸ hx))
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) T.card) hl]

end E611

namespace E611
set_option autoImplicit false

section core
variable {V : Type*} [Fintype V] (H : SimpleGraph V)

/-- Neighbourhood as a finset. -/
noncomputable def Nb (v : V) : Finset V := univ.filter (H.Adj v)

lemma mem_Nb {v u : V} : u ∈ Nb H v ↔ H.Adj v u := by simp [Nb]

lemma loss {m : ℝ} (hm : ∀ I, MIS H I → ((univ \ I).card : ℝ) ≤ m) {J : Finset V}
    (hJ : Indep H J) (S : Finset V) (hS : ∀ v ∈ S, ∃ u ∈ J, H.Adj u v) : (S.card : ℝ) ≤ m := by
  obtain ⟨I, hI, hJI⟩ := exists_mis H J hJ
  refine le_trans ?_ (hm I hI)
  have : S ⊆ univ \ I := by
    intro v hv
    obtain ⟨u, hu, huv⟩ := hS v hv
    simp only [mem_sdiff, mem_univ, true_and]
    exact fun hvI => hI.1 u (hJI hu) v hvI huv
  exact_mod_cast card_le_card this

lemma indep_singleton (v : V) : Indep H {v} := by
  intro x hx y hy
  rw [mem_singleton] at hx hy
  subst hx; subst hy
  exact H.loopless.irrefl _

/-- Double counting of edges between two finsets. -/
lemma dc (S T : Finset V) :
    ∑ a ∈ S, (T.filter (H.Adj a)).card = ∑ b ∈ T, (S.filter (H.Adj b)).card := by
  have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := T) (H.Adj)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
  rw [this]
  refine sum_congr rfl fun b _ => ?_
  congr 1
  ext a
  simp [H.adj_comm]

/-- First stage: a maximal independent set `B`, a bounded degree part `B'`, the heavy vertices
`A2` outside `B`, and many vertices `B3` of small weight. -/
lemma stage1 {x C ε δ : ℝ} {K : ℕ} (hx : 0 < x) (hn : (Fintype.card V : ℝ) = x ^ 2)
    (hC0 : 0 ≤ C) (hε : 0 < ε) (hε' : 8 * ε ≤ 1) (hδ : 0 < δ)
    (hm : ∀ I, MIS H I → ((univ \ I).card : ℝ) ≤ C * x)
    (hiso : ∀ v, ∃ u, H.Adj v u)
    (h1 : C * x ≤ ε * x ^ 2) (h2 : C ^ 2 ≤ ε * K) (h3 : C * δ ≤ ε) :
    ∃ B B' A2 B3 : Finset V, MIS H B ∧ B' ⊆ B ∧ (∀ a ∈ A2, a ∉ B) ∧
      (∀ b ∈ B', (Nb H b).card ≤ K) ∧
      (∀ a ∈ A2, δ * x ≤ ((B'.filter (H.Adj a)).card : ℝ)) ∧
      B3 ⊆ B' ∧ (∀ b ∈ B3, Nb H b ⊆ A2) ∧
      (∀ b ∈ B3, (∑ a ∈ Nb H b, 1 / ((B'.filter (H.Adj a)).card : ℝ)) * ((1 - 4 * ε) * x ^ 2)
        ≤ A2.card) ∧
      ε * x ^ 2 ≤ B3.card := by
  obtain ⟨B, hB, -⟩ := exists_mis H ∅ (by simp [Indep])
  set A : Finset V := univ \ B with hA
  have hAc : (A.card : ℝ) ≤ C * x := hm B hB
  have hdeg : ∀ a (S : Finset V), ((S.filter (H.Adj a)).card : ℝ) ≤ C * x := by
    intro a S
    refine loss H hm (indep_singleton H a) _ fun v hv => ⟨a, mem_singleton_self a, ?_⟩
    exact (mem_filter.1 hv).2
  set B' : Finset V := B.filter (fun b => (Nb H b).card ≤ K) with hB'
  set A2 : Finset V := A.filter (fun a => δ * x ≤ ((B'.filter (H.Adj a)).card : ℝ)) with hA2
  set B2 : Finset V := B'.filter (fun b => Nb H b ⊆ A2) with hB2
  set w : V → ℝ := fun b => ∑ a ∈ Nb H b, 1 / ((B'.filter (H.Adj a)).card : ℝ) with hw
  set B3 : Finset V := B2.filter (fun b => w b * ((1 - 4 * ε) * x ^ 2) ≤ A2.card) with hB3
  have hCx : 0 ≤ C * x := by positivity
  have hx2 : 0 < x ^ 2 := by positivity
  have hBnbr : ∀ b ∈ B, Nb H b = A.filter (H.Adj b) := by
    intro b hb
    ext a
    simp only [mem_Nb, mem_filter, hA, mem_sdiff, mem_univ, true_and]
    exact ⟨fun h => ⟨fun ha => hB.1 b hb a ha h, h⟩, fun h => h.2⟩
  -- |B| 
  have cB : (A.card : ℝ) + B.card = x ^ 2 := by
    rw [← hn, hA]
    exact_mod_cast card_sdiff_add_card_eq_card (subset_univ B)
  -- |B \ B'|
  have cB' : ((B \ B').card : ℝ) ≤ ε * x ^ 2 := by
    have e1 : ((B \ B').card : ℝ) * K ≤ ∑ b ∈ B, ((Nb H b).card : ℝ) := by
      calc ((B \ B').card : ℝ) * K = ∑ b ∈ B \ B', (K : ℝ) := by simp
        _ ≤ ∑ b ∈ B \ B', ((Nb H b).card : ℝ) := by
            refine sum_le_sum fun b hb => ?_
            simp only [hB', mem_sdiff, mem_filter, not_and, not_le] at hb
            exact_mod_cast (hb.2 hb.1).le
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by positivity
    have e2 : ∑ b ∈ B, ((Nb H b).card : ℝ) ≤ (C * x) * (C * x) := by
      have : ∑ b ∈ B, ((Nb H b).card : ℝ) = ∑ a ∈ A, ((B.filter (H.Adj a)).card : ℝ) := by
        have := dc H A B
        rw [sum_congr rfl fun b hb => by rw [hBnbr b hb]]
        exact_mod_cast this.symm
      rw [this]
      calc _ ≤ ∑ a ∈ A, C * x := sum_le_sum fun a _ => hdeg a B
        _ = A.card * (C * x) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hAc hCx
    by_cases hK : (K : ℝ) = 0
    · -- then `C = 0`, so there are no vertices outside `B`, contradicting `hiso`
      have hC : C = 0 := by
        rw [hK] at h2
        nlinarith [sq_nonneg C]
      have hA0 : A.card = 0 := by
        have : (A.card : ℝ) ≤ 0 := by simpa [hC] using hAc
        exact_mod_cast le_antisymm this (by positivity)
      have : B = ∅ := by
        by_contra hne
        obtain ⟨b, hb⟩ := ne_empty_iff_nonempty.1 hne
        obtain ⟨u, hu⟩ := hiso b
        have h5 : u ∈ Nb H b := (mem_Nb H).2 hu
        rw [hBnbr b hb, card_eq_zero.1 hA0] at h5
        simp at h5
      rw [this]
      simp only [empty_sdiff, card_empty, Nat.cast_zero]
      positivity
    · have hKpos : 0 < (K : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hK)
      have : ((B \ B').card : ℝ) * K ≤ ε * x ^ 2 * K := by
        calc _ ≤ (C * x) * (C * x) := e1.trans e2
          _ = C ^ 2 * x ^ 2 := by ring
          _ ≤ ε * K * x ^ 2 := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_right this hKpos
  have hB'B : B' ⊆ B := filter_subset _ _
  have cB'2 : ((B \ B').card : ℝ) + B'.card = B.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hB'B
  -- |B' \ B2|
  have cB2 : ((B' \ B2).card : ℝ) ≤ ε * x ^ 2 := by
    have hsub : B' \ B2 ⊆ (A \ A2).biUnion (fun a => B'.filter (H.Adj a)) := by
      intro b hb
      simp only [hB2, mem_sdiff, mem_filter, not_and] at hb
      obtain ⟨a, ha, ha2⟩ := not_subset.1 (hb.2 hb.1)
      have haA : a ∈ A := by
        rw [hBnbr b (hB'B hb.1)] at ha
        exact (mem_filter.1 ha).1
      exact mem_biUnion.2 ⟨a, mem_sdiff.2 ⟨haA, ha2⟩,
        mem_filter.2 ⟨hb.1, ((mem_Nb H).1 ha).symm⟩⟩
    calc ((B' \ B2).card : ℝ) ≤ ∑ a ∈ A \ A2, ((B'.filter (H.Adj a)).card : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ a ∈ A \ A2, δ * x := by
          refine sum_le_sum fun a ha => ?_
          simp only [hA2, mem_sdiff, mem_filter, not_and, not_le] at ha
          exact (ha.2 ha.1).le
      _ = (A \ A2).card * (δ * x) := by simp
      _ ≤ (C * x) * (δ * x) := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ hAc) (by positivity)
          exact_mod_cast card_le_card sdiff_subset
      _ = C * δ * x ^ 2 := by ring
      _ ≤ _ := by gcongr
  have cB2' : ((B' \ B2).card : ℝ) + B2.card = B'.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (filter_subset _ _)
  have cB2l : (1 - 3 * ε) * x ^ 2 ≤ B2.card := by nlinarith
  have hA2pos : ∀ a ∈ A2, 0 < ((B'.filter (H.Adj a)).card : ℝ) := by
    intro a ha
    exact lt_of_lt_of_le (by positivity) (mem_filter.1 ha).2
  -- total weight
  have hwsum : ∑ b ∈ B2, w b ≤ A2.card := by
    have e1 : ∑ b ∈ B2, w b
        = ∑ a ∈ A2, ∑ b ∈ B2.filter (H.Adj a), 1 / ((B'.filter (H.Adj a)).card : ℝ) := by
      refine Finset.sum_comm' fun b a => ?_
      simp only [mem_filter, mem_Nb]
      constructor
      · rintro ⟨hb, hab⟩
        exact ⟨⟨hb, hab.symm⟩, (mem_filter.1 hb).2 ((mem_Nb H).2 hab)⟩
      · rintro ⟨⟨hb, hab⟩, -⟩
        exact ⟨hb, hab.symm⟩
    rw [e1]
    calc _ ≤ ∑ a ∈ A2, (1 : ℝ) := by
          refine sum_le_sum fun a ha => ?_
          rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_one (hA2pos a ha)]
          exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
      _ = _ := by simp
  have hB2ne : B2.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < B2.card := lt_of_lt_of_le (by nlinarith) cB2l
    exact_mod_cast this
  have hαpos : 0 < (A2.card : ℝ) := by
    obtain ⟨b, hb⟩ := hB2ne
    obtain ⟨u, hu⟩ := hiso b
    have : u ∈ A2 := (mem_filter.1 hb).2 ((mem_Nb H).2 hu)
    exact_mod_cast card_pos.2 ⟨u, this⟩
  have hw0 : ∀ b, 0 ≤ w b := fun b => sum_nonneg fun _ _ => by positivity
  have hy : 0 < (1 - 4 * ε) * x ^ 2 := by
    have : 0 < 1 - 4 * ε := by linarith
    positivity
  have cB3 : ((B2 \ B3).card : ℝ) ≤ (1 - 4 * ε) * x ^ 2 := by
    have e1 : ((B2 \ B3).card : ℝ) * A2.card ≤ ((1 - 4 * ε) * x ^ 2) * A2.card := by
      calc ((B2 \ B3).card : ℝ) * A2.card = ∑ b ∈ B2 \ B3, (A2.card : ℝ) := by simp
        _ ≤ ∑ b ∈ B2 \ B3, w b * ((1 - 4 * ε) * x ^ 2) := by
            refine sum_le_sum fun b hb => ?_
            simp only [hB3, mem_sdiff, mem_filter, not_and, not_le] at hb
            exact (hb.2 hb.1).le
        _ ≤ ∑ b ∈ B2, w b * ((1 - 4 * ε) * x ^ 2) :=
            sum_le_sum_of_subset_of_nonneg sdiff_subset
              fun b _ _ => mul_nonneg (hw0 b) hy.le
        _ = (∑ b ∈ B2, w b) * ((1 - 4 * ε) * x ^ 2) := by rw [sum_mul]
        _ ≤ A2.card * ((1 - 4 * ε) * x ^ 2) := mul_le_mul_of_nonneg_right hwsum hy.le
        _ = _ := by ring
    exact le_of_mul_le_mul_right e1 hαpos
  have cB3' : ((B2 \ B3).card : ℝ) + B3.card = B2.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (filter_subset _ _)
  refine ⟨B, B', A2, B3, hB, hB'B, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact (mem_sdiff.1 (mem_filter.1 ha).1).2
  · exact fun b hb => (mem_filter.1 hb).2
  · exact fun a ha => (mem_filter.1 ha).2
  · exact (filter_subset _ _).trans (filter_subset _ _)
  · exact fun b hb => (mem_filter.1 (mem_filter.1 hb).1).2
  · exact fun b hb => (mem_filter.1 hb).2
  · nlinarith

/-- Index of a neighbour of `b`. -/
noncomputable def idx (b a : V) : ℕ :=
  if h : a ∈ Nb H b then ((Nb H b).equivFin ⟨a, h⟩ : ℕ) else 0

lemma idx_lt {b a : V} (h : a ∈ Nb H b) : idx H b a < (Nb H b).card := by
  simp only [idx, h, dite_true]
  exact Fin.is_lt _

lemma idx_inj {b a a' : V} (h : a ∈ Nb H b) (h' : a' ∈ Nb H b) (e : idx H b a = idx H b a') :
    a = a' := by
  simp only [idx, h, h', dite_true] at e
  have := (Nb H b).equivFin.injective (Fin.ext e)
  exact congrArg Subtype.val this

/-- Rounded sizes of the neighbours, by index. -/
noncomputable def sig (f : V → ℕ) (r : ℝ) (K : ℕ) (b : V) : Fin K → ℕ := fun p =>
  if h : ∃ a ∈ Nb H b, idx H b a = p then ⌊(f h.choose : ℝ) / r⌋₊ else 0

lemma sig_eq (f : V → ℕ) (r : ℝ) (K : ℕ) {b a : V} (ha : a ∈ Nb H b) (hK : idx H b a < K) :
    sig H f r K b ⟨idx H b a, hK⟩ = ⌊(f a : ℝ) / r⌋₊ := by
  have h : ∃ a' ∈ Nb H b, idx H b a' = ((⟨idx H b a, hK⟩ : Fin K) : ℕ) := ⟨a, ha, rfl⟩
  have h1 : sig H f r K b ⟨idx H b a, hK⟩ = ⌊(f h.choose : ℝ) / r⌋₊ := by
    unfold sig
    rw [dite_eq_left h]
  rw [h1, idx_inj H h.choose_spec.1 ha h.choose_spec.2]

/-- If the signature is positive at `p` then there is a neighbour of index `p`. -/
lemma sig_pos (f : V → ℕ) (r : ℝ) (K : ℕ) {b : V} {p : Fin K} (h : sig H f r K b p ≠ 0) :
    ∃ a ∈ Nb H b, idx H b a = p := by
  by_contra hcon
  exact h (by unfold sig; rw [dite_eq_right hcon])

end core
end E611

namespace E611
set_option autoImplicit false

section core2
variable {V : Type} [Fintype V] (H : SimpleGraph V)

/-- The relations fed to Ramsey's theorem. -/
def Rel {K : ℕ} : Option (Fin K) → V → V → Prop
  | none => fun b b' => ∀ a ∈ Nb H b, ∀ a' ∈ Nb H b', idx H b a = idx H b' a' → H.Adj a a'
  | some p => fun b b' => ∃ a ∈ Nb H b, ∃ a' ∈ Nb H b',
      idx H b a = p ∧ idx H b' a' = p ∧ ¬ H.Adj a a'

lemma stage2 {x C ε δ μ ρ : ℝ} {K P Q M D1 R t : ℕ} (hx : 0 < x) (ht : 1 ≤ t)
    (hC0 : 0 ≤ C) (hε : 8 * ε ≤ 1) (hδ : 0 < δ) (hμ : 0 < μ) (hρ : 0 < ρ)
    (hm : ∀ I, MIS H I → ((univ \ I).card : ℝ) ≤ C * x)
    (havoid : ∀ T : Finset V, T.card ≤ t → ∃ I, MIS H I ∧ Disjoint I T)
    (hP : K * C ≤ μ * P) (hQ : C ≤ ρ * Q) (hD1 : C * x ≤ D1)
    (hM2 : 2 ≤ M) (htM : t ≤ M) (hMδ : C + (M : ℝ) ^ 2 * μ < M * δ)
    (htμ : t * μ ≤ δ) (hρδ : ρ ≤ δ)
    (hR : ∀ (S : Finset V) (Q : Option (Fin K) → V → V → Prop),
      (∀ c x y, Q c x y → Q c y x) → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ c, Q c x y) → R ≤ S.card →
      ∃ c, ∃ T ⊆ S, M ≤ T.card ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Q c x y)
    (hbig : (((Q + 1) ^ K * (R * (K * (P * D1) + 1)) : ℕ) : ℝ) ≤ ε * x ^ 2)
    (hfin : C * x < 2 * t * ((1 - 4 * ε) * x) - t * P - t * (ρ * x) - (t : ℝ) ^ 2 * (μ * x))
    {B B' A2 B3 : Finset V} (hB : MIS H B) (hB'B : B' ⊆ B) (hA2B : ∀ a ∈ A2, a ∉ B)
    (hK : ∀ b ∈ B', (Nb H b).card ≤ K)
    (hA2 : ∀ a ∈ A2, δ * x ≤ ((B'.filter (H.Adj a)).card : ℝ))
    (hB3 : B3 ⊆ B') (hB3A : ∀ b ∈ B3, Nb H b ⊆ A2)
    (hw : ∀ b ∈ B3, (∑ a ∈ Nb H b, 1 / ((B'.filter (H.Adj a)).card : ℝ)) * ((1 - 4 * ε) * x ^ 2)
        ≤ A2.card)
    (hB3c : ε * x ^ 2 ≤ B3.card) : False := by
  set N' : V → Finset V := fun a => B'.filter (H.Adj a) with hN'
  have hCx : 0 ≤ C * x := by positivity
  have hρx : 0 < ρ * x := by positivity
  have hμx : 0 < μ * x := by positivity
  have hdeg : ∀ a (S : Finset V), ((S.filter (H.Adj a)).card : ℝ) ≤ C * x := by
    intro a S
    refine loss H hm (indep_singleton H a) _ fun v hv => ⟨a, mem_singleton_self a, ?_⟩
    exact (mem_filter.1 hv).2
  let Near : V → V → Prop := fun a a' => μ * x ≤ ((N' a ∩ N' a').card : ℝ)
  -- few near vertices
  have hnear : ∀ a, (univ.filter (Near a)).card ≤ P := by
    intro a
    have e0 : ∀ a', N' a ∩ N' a' = (N' a).filter (H.Adj a') := by
      intro a'
      ext v
      simp only [hN', mem_inter, mem_filter]
      tauto
    have e1 : ((univ.filter (Near a)).card : ℝ) * (μ * x) ≤ P * (μ * x) := by
      calc ((univ.filter (Near a)).card : ℝ) * (μ * x)
          = ∑ a' ∈ univ.filter (Near a), μ * x := by simp
        _ ≤ ∑ a' ∈ univ.filter (Near a), (((N' a).filter (H.Adj a')).card : ℝ) := by
            refine sum_le_sum fun a' ha' => ?_
            rw [← e0 a']
            exact (mem_filter.1 ha').2
        _ ≤ ∑ a' : V, (((N' a).filter (H.Adj a')).card : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = ∑ b ∈ N' a, ((Nb H b).card : ℝ) := by
            exact_mod_cast dc H univ (N' a)
        _ ≤ ∑ b ∈ N' a, (K : ℝ) := by
            refine sum_le_sum fun b hb => ?_
            exact_mod_cast hK b (mem_filter.1 hb).1
        _ = (N' a).card * (K : ℝ) := by simp
        _ ≤ (C * x) * K := mul_le_mul_of_nonneg_right (hdeg a B') (by positivity)
        _ = (K * C) * x := by ring
        _ ≤ (μ * P) * x := mul_le_mul_of_nonneg_right hP hx.le
        _ = _ := by ring
    exact_mod_cast le_of_mul_le_mul_right e1 hμx
  -- pigeonhole on signatures
  obtain ⟨y, -, hyc⟩ : ∃ y ∈ Fintype.piFinset (fun _ : Fin K => range (Q + 1)),
      R * (K * (P * D1) + 1) ≤
        (B3.filter (fun b => sig H (fun a => (N' a).card) (ρ * x) K b = y)).card := by
    refine Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to ?_ ?_ ?_
    · intro b _
      rw [Fintype.mem_piFinset]
      intro p
      rw [mem_range, Nat.lt_succ_iff]
      unfold sig
      split_ifs with h
      · refine Nat.floor_le_of_le ?_
        rw [div_le_iff₀ hρx]
        calc _ ≤ C * x := hdeg _ B'
          _ ≤ (ρ * Q) * x := mul_le_mul_of_nonneg_right hQ hx.le
          _ = _ := by ring
      · exact Nat.zero_le _
    · exact ⟨fun _ => 0, by simp [Fintype.mem_piFinset]⟩
    · rw [Fintype.card_piFinset]
      simp only [card_range, prod_const, card_univ, Fintype.card_fin]
      exact_mod_cast hbig.trans hB3c
  set F : Finset V := B3.filter (fun b => sig H (fun a => (N' a).card) (ρ * x) K b = y) with hF
  have hFB3 : F ⊆ B3 := filter_subset _ _
  let bad : V → V → Prop := fun b b' => ∃ a ∈ Nb H b, ∃ a' ∈ Nb H b', Near a a'
  have hbadsym : ∀ b b', bad b b' → bad b' b := by
    rintro b b' ⟨a, ha, a', ha', h⟩
    refine ⟨a', ha', a, ha, ?_⟩
    change μ * x ≤ ((N' a' ∩ N' a).card : ℝ)
    rw [inter_comm]
    exact h
  have hbadc : ∀ b ∈ F, (F.filter (bad b)).card ≤ K * (P * D1) := by
    intro b hb
    have hsub : F.filter (bad b) ⊆
        (Nb H b).biUnion fun a => (univ.filter (Near a)).biUnion fun a' => Nb H a' := by
      intro b' hb'
      obtain ⟨a, ha, a', ha', h⟩ := (mem_filter.1 hb').2
      refine mem_biUnion.2 ⟨a, ha, mem_biUnion.2 ⟨a', mem_filter.2 ⟨mem_univ _, h⟩, ?_⟩⟩
      exact (mem_Nb H).2 ((mem_Nb H).1 ha').symm
    refine (card_le_card hsub).trans ?_
    refine le_trans (card_biUnion_le_card_mul _ _ (P * D1) fun a _ => ?_)
      (Nat.mul_le_mul_right _ (hK b (hB3 (hFB3 hb))))
    refine le_trans (card_biUnion_le_card_mul _ _ D1 fun a' _ => ?_)
      (Nat.mul_le_mul_right _ (hnear a))
    exact_mod_cast (hdeg a' univ).trans hD1
  obtain ⟨T0, hT0F, hT0c, hT0⟩ := greedy F bad hbadsym (K * (P * D1))
    (fun b hb => by convert hbadc b hb) R hyc
  -- Ramsey
  obtain ⟨c, T1', hT1', hT1'c, hT1'Q⟩ := hR T0 (Rel H) (by
      rintro (_ | p) b b' h
      · intro a ha a' ha' e
        exact (h a' ha' a ha e.symm).symm
      · obtain ⟨a, ha, a', ha', e, e', hn⟩ := h
        exact ⟨a', ha', a, ha, e', e, fun h => hn h.symm⟩) (by
      intro b hb b' hb' _
      by_cases h : ∀ a ∈ Nb H b, ∀ a' ∈ Nb H b', idx H b a = idx H b' a' → H.Adj a a'
      · exact ⟨none, h⟩
      · push Not at h
        obtain ⟨a, ha, a', ha', e, hn⟩ := h
        have hlt : idx H b a < K :=
          (idx_lt H ha).trans_le (hK b (hB3 (hFB3 (hT0F hb))))
        exact ⟨some ⟨idx H b a, hlt⟩, a, ha, a', ha', rfl, e.symm, hn⟩) hT0c.ge
  obtain ⟨T1, hT1sub, hT1c⟩ := exists_subset_card_eq hT1'c
  have hT1T0 : T1 ⊆ T0 := hT1sub.trans hT1'
  have hT1Q : ∀ b ∈ T1, ∀ b' ∈ T1, b ≠ b' → Rel H c b b' :=
    fun b hb b' hb' => hT1'Q b (hT1sub hb) b' (hT1sub hb')
  have hT1F : T1 ⊆ F := hT1T0.trans hT0F
  -- overlaps of neighbours of distinct picks are small
  have hov : ∀ b ∈ T1, ∀ b' ∈ T1, b ≠ b' → ∀ a ∈ Nb H b, ∀ a' ∈ Nb H b',
      ((N' a ∩ N' a').card : ℝ) ≤ μ * x := by
    intro b hb b' hb' hne a ha a' ha'
    by_contra hcon
    exact hT0 b (hT1T0 hb) b' (hT1T0 hb') hne ⟨a, ha, a', ha', (not_le.1 hcon).le⟩
  have hlow : ∀ b ∈ T1, ∀ a ∈ Nb H b, δ * x ≤ ((N' a).card : ℝ) :=
    fun b hb a ha => hA2 a (hB3A b (hFB3 (hT1F hb)) ha)
  rcases c with _ | p
  swap
  · -- a large independent set of vertices of equal index
    have hg : ∀ b, ∃ a, b ∈ T1 → a ∈ Nb H b ∧ idx H b a = p := by
      intro b
      by_cases hb : b ∈ T1
      · obtain ⟨b', hb', hne⟩ := exists_mem_ne (by omega : 1 < T1.card) b
        obtain ⟨a, ha, _, _, e, _⟩ := hT1Q b hb b' hb' hne.symm
        exact ⟨a, fun _ => ⟨ha, e⟩⟩
      · exact ⟨b, fun h => absurd h hb⟩
    choose g hg using hg
    have hJ : Indep H (T1.image g) := by
      intro u hu v hv
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hu
      obtain ⟨b', hb', rfl⟩ := mem_image.1 hv
      by_cases hne : b = b'
      · subst hne; exact H.loopless.irrefl _
      · obtain ⟨a, ha, a', ha', e, e', hn⟩ := hT1Q b hb b' hb' hne
        rw [idx_inj H (hg b hb).1 ha ((hg b hb).2.trans e.symm),
          idx_inj H (hg b' hb').1 ha' ((hg b' hb').2.trans e'.symm)]
        exact hn
    have h1 := loss H hm hJ (T1.biUnion fun b => N' (g b)) (by
      intro v hv
      obtain ⟨b, hb, hvb⟩ := mem_biUnion.1 hv
      exact ⟨g b, mem_image_of_mem _ hb, (mem_filter.1 hvb).2⟩)
    have h2 := sum_le_biUnion (fun b => N' (g b)) (μ * x) hμx.le T1
      fun b hb b' hb' hne => hov b hb b' hb' hne _ (hg b hb).1 _ (hg b' hb').1
    have h3 : (M : ℝ) * (δ * x) ≤ ∑ b ∈ T1, ((N' (g b)).card : ℝ) := by
      calc (M : ℝ) * (δ * x) = ∑ b ∈ T1, δ * x := by simp [hT1c]
        _ ≤ _ := sum_le_sum fun b hb => hlow b hb _ (hg b hb).1
    rw [hT1c] at h2
    have h4 : (C + (M : ℝ) ^ 2 * μ) * x < M * δ * x := mul_lt_mul_of_pos_right hMδ hx
    nlinarith
  · -- the main case
    obtain ⟨T, hTT1, hTc⟩ := exists_subset_card_eq (htM.trans hT1c.ge)
    obtain ⟨I, hI, hIT⟩ := havoid T hTc.le
    have hg : ∀ b, ∃ a, b ∈ T → a ∈ I ∧ a ∈ Nb H b := by
      intro b
      by_cases hb : b ∈ T
      · obtain ⟨a, ha, hab⟩ := hI.2 b (fun h => disjoint_left.1 hIT h hb)
        exact ⟨a, fun _ => ⟨ha, (mem_Nb H).2 hab⟩⟩
      · exact ⟨b, fun h => absurd h hb⟩
    choose g hg using hg
    set J : Finset V := T.image g with hJ
    have hJI : J ⊆ I := by
      intro u hu
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hu
      exact (hg b hb).1
    have hJ1 : Indep H (J ∪ B.filter (fun v => ∀ u ∈ J, ¬ H.Adj u v)) := by
      intro u hu v hv huv
      rcases mem_union.1 hu with hu | hu <;> rcases mem_union.1 hv with hv | hv
      · exact hI.1 u (hJI hu) v (hJI hv) huv
      · exact (mem_filter.1 hv).2 u hu huv
      · exact (mem_filter.1 hu).2 v hv huv.symm
      · exact hB.1 u (mem_filter.1 hu).1 v (mem_filter.1 hv).1 huv
    obtain ⟨I', hI', hJI'⟩ := exists_mis H _ hJ1
    set S : Finset V := T.biUnion fun b => N' (g b) with hS
    have hgI' : ∀ b ∈ T, g b ∈ I' := fun b hb =>
      hJI' (mem_union_left _ (mem_image_of_mem _ hb))
    have hgA2 : ∀ b ∈ T, g b ∈ A2 := fun b hb => hB3A b (hFB3 (hT1F (hTT1 hb))) (hg b hb).2
    -- total loss
    have hdisj : Disjoint (A2 \ I') S := by
      rw [disjoint_left]
      intro v hv hvS
      obtain ⟨b, _, hvb⟩ := mem_biUnion.1 hvS
      exact hA2B v (mem_sdiff.1 hv).1 (hB'B (mem_filter.1 hvb).1)
    have hloss : ((A2 \ I').card : ℝ) + S.card ≤ C * x := by
      refine le_trans ?_ (hm I' hI')
      have hsub : (A2 \ I') ∪ S ⊆ univ \ I' := by
        intro v hv
        rw [mem_sdiff]
        refine ⟨mem_univ _, ?_⟩
        rcases mem_union.1 hv with hv | hv
        · exact (mem_sdiff.1 hv).2
        · obtain ⟨b, hb, hvb⟩ := mem_biUnion.1 hv
          exact fun h => hI'.1 _ (hgI' b hb) v h (mem_filter.1 hvb).2
      have := card_le_card hsub
      rw [card_union_of_disjoint hdisj] at this
      exact_mod_cast this
    have hTne : T.Nonempty := card_pos.1 (by omega)
    have hAI : ((A2 ∩ I').card : ℝ) ≤ t * P := by
      have hsub : A2 ∩ I' ⊆ T.biUnion fun b => univ.filter (Near (g b)) := by
        intro a ha
        obtain ⟨haA, haI⟩ := mem_inter.1 ha
        by_contra hcon
        have hfar : ∀ b ∈ T, ((N' (g b) ∩ N' a).card : ℝ) < μ * x := by
          intro b hb
          by_contra h
          exact hcon (mem_biUnion.2 ⟨b, hb, mem_filter.2 ⟨mem_univ _, not_lt.1 h⟩⟩)
        have hcov : N' a ⊆ T.biUnion fun b => N' (g b) ∩ N' a := by
          intro v hv
          have hvB : v ∈ B := hB'B (mem_filter.1 hv).1
          have hvI : v ∉ I' := fun h => hI'.1 a haI v h (mem_filter.1 hv).2
          have : ∃ u ∈ J, H.Adj u v := by
            by_contra hno
            push Not at hno
            exact hvI (hJI' (mem_union_right _ (mem_filter.2 ⟨hvB, hno⟩)))
          obtain ⟨u, hu, huv⟩ := this
          obtain ⟨b, hb, rfl⟩ := mem_image.1 hu
          exact mem_biUnion.2 ⟨b, hb, mem_inter.2
            ⟨mem_filter.2 ⟨(mem_filter.1 hv).1, huv⟩, hv⟩⟩
        have h1 : ((N' a).card : ℝ) ≤ ∑ b ∈ T, ((N' (g b) ∩ N' a).card : ℝ) := by
          exact_mod_cast (card_le_card hcov).trans card_biUnion_le
        have h2 : ∑ b ∈ T, ((N' (g b) ∩ N' a).card : ℝ) < ∑ b ∈ T, μ * x :=
          sum_lt_sum_of_nonempty hTne hfar
        have h3 : ∑ b ∈ T, μ * x = (t * μ) * x := by simp [hTc]; ring
        have h4 := hA2 a haA
        have h5 : (t * μ) * x ≤ δ * x := mul_le_mul_of_nonneg_right htμ hx.le
        linarith
      have := (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ P fun b _ => hnear (g b))
      rw [hTc] at this
      exact_mod_cast this
    have hA2split : ((A2 \ I').card : ℝ) + (A2 ∩ I').card = A2.card := by
      exact_mod_cast card_sdiff_add_card_inter A2 I'
    have hSsum : ∑ b ∈ T, ((N' (g b)).card : ℝ) ≤ S.card + (t : ℝ) ^ 2 * (μ * x) := by
      have := sum_le_biUnion (fun b => N' (g b)) (μ * x) hμx.le T
        fun b hb b' hb' hne => hov b (hTT1 hb) b' (hTT1 hb') hne _ (hg b hb).2 _ (hg b' hb').2
      rwa [hTc] at this
    -- transfer to a single vertex `b1`
    obtain ⟨b1, hb1⟩ := hTne
    have hb1F : b1 ∈ F := hT1F (hTT1 hb1)
    have hh : ∀ b, ∃ a, b ∈ T → a ∈ Nb H b1 ∧ idx H b1 a = idx H b (g b) ∧
        ((N' a).card : ℝ) ≤ (N' (g b)).card + ρ * x := by
      intro b
      by_cases hb : b ∈ T
      swap
      · exact ⟨b, fun h => absurd h hb⟩
      have hbF : b ∈ F := hT1F (hTT1 hb)
      have hlt : idx H b (g b) < K :=
        (idx_lt H (hg b hb).2).trans_le (hK b (hB3 (hFB3 hbF)))
      have e1 := sig_eq H (fun a => (N' a).card) (ρ * x) K (hg b hb).2 hlt
      have e2 : sig H (fun a => (N' a).card) (ρ * x) K b1
          = sig H (fun a => (N' a).card) (ρ * x) K b :=
        (mem_filter.1 hb1F).2.trans (mem_filter.1 hbF).2.symm
      have hpos : 1 ≤ ⌊((N' (g b)).card : ℝ) / (ρ * x)⌋₊ := by
        rw [Nat.one_le_floor_iff, le_div_iff₀ hρx, one_mul]
        exact (mul_le_mul_of_nonneg_right hρδ hx.le).trans (hlow b (hTT1 hb) _ (hg b hb).2)
      have e3 : sig H (fun a => (N' a).card) (ρ * x) K b1 ⟨idx H b (g b), hlt⟩
          = ⌊((N' (g b)).card : ℝ) / (ρ * x)⌋₊ := by rw [e2, e1]
      obtain ⟨a, ha, hai⟩ := sig_pos H (fun a => (N' a).card) (ρ * x) K
        (b := b1) (p := ⟨idx H b (g b), hlt⟩) (by rw [e3]; omega)
      refine ⟨a, fun _ => ⟨ha, hai, ?_⟩⟩
      have hai' : idx H b1 a = idx H b (g b) := hai
      have e4 := sig_eq H (fun a => (N' a).card) (ρ * x) K ha (hai'.symm ▸ hlt)
      have e5 : ⌊((N' a).card : ℝ) / (ρ * x)⌋₊ = ⌊((N' (g b)).card : ℝ) / (ρ * x)⌋₊ := by
        rw [← e3]
        rw [← e4]
        congr 1
        exact Fin.ext hai'
      have h1 := Nat.lt_floor_add_one (((N' a).card : ℝ) / (ρ * x))
      have h2 := Nat.floor_le (a := ((N' (g b)).card : ℝ) / (ρ * x)) (by positivity)
      rw [e5] at h1
      have h3 : ((N' a).card : ℝ) / (ρ * x) < ((N' (g b)).card : ℝ) / (ρ * x) + 1 := by linarith
      rw [div_lt_iff₀ hρx, add_mul, div_mul_cancel₀ _ hρx.ne', one_mul] at h3
      exact h3.le
    choose h hh using hh
    have hinj : Set.InjOn h (T : Set V) := by
      intro b hb b' hb' e
      by_contra hne
      have hb := mem_coe.1 hb
      have hb' := mem_coe.1 hb'
      have h1 : idx H b (g b) = idx H b' (g b') := by
        rw [← (hh b hb).2.1, ← (hh b' hb').2.1, e]
      have h2 := hT1Q b (hTT1 hb) b' (hTT1 hb') hne (g b) (hg b hb).2 (g b') (hg b' hb').2 h1
      exact hI.1 _ (hg b hb).1 _ (hg b' hb').1 h2
    have hposA : ∀ a ∈ A2, 0 < ((N' a).card : ℝ) := fun a ha =>
      lt_of_lt_of_le (by positivity) (hA2 a ha)
    have hb1B3 : b1 ∈ B3 := hFB3 hb1F
    have hW : ∑ b ∈ T, 1 / ((N' (h b)).card : ℝ) ≤ ∑ a ∈ Nb H b1, 1 / ((N' a).card : ℝ) := by
      rw [← sum_image (f := fun a => 1 / ((N' a).card : ℝ)) hinj]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro u hu
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hu
      exact (hh b hb).1
    set z : ℝ := (1 - 4 * ε) * x with hz
    have hWz : (∑ b ∈ T, 1 / ((N' (h b)).card : ℝ)) * z ^ 2 ≤ A2.card := by
      refine le_trans ?_ (hw b1 hb1B3)
      have hnn : 0 ≤ ∑ b ∈ T, 1 / ((N' (h b)).card : ℝ) := sum_nonneg fun _ _ => by positivity
      have hzz : z ^ 2 ≤ (1 - 4 * ε) * x ^ 2 := by
        have h1 : 0 ≤ 1 - 4 * ε := by linarith
        have hε0 : 0 ≤ ε ∨ ε < 0 := le_or_gt 0 ε
        have h2 : (1 - 4 * ε) ^ 2 ≤ 1 - 4 * ε := by
          have h3 : 0 ≤ ε * x ^ 2 := le_trans (by positivity) hbig
          have h4 : 0 ≤ ε := nonneg_of_mul_nonneg_left h3 (by positivity)
          nlinarith
        calc z ^ 2 = (1 - 4 * ε) ^ 2 * x ^ 2 := by rw [hz]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
      exact mul_le_mul hW hzz (by positivity) (hnn.trans hW)
    have hsum1 : ∑ b ∈ T, (2 * z - 1 / ((N' (h b)).card : ℝ) * z ^ 2)
        ≤ ∑ b ∈ T, ((N' (h b)).card : ℝ) := by
      refine sum_le_sum fun b hb => ?_
      have hp := hposA (h b) (hB3A b1 hb1B3 (hh b hb).1)
      set d : ℝ := ((N' (h b)).card : ℝ)
      have e : d - (2 * z - 1 / d * z ^ 2) = (d - z) ^ 2 / d := by
        field_simp
        ring
      have : 0 ≤ (d - z) ^ 2 / d := by positivity
      linarith
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hTc, ← sum_mul] at hsum1
    have hsum2 : ∑ b ∈ T, ((N' (h b)).card : ℝ) ≤ ∑ b ∈ T, ((N' (g b)).card : ℝ) + t * (ρ * x) := by
      calc _ ≤ ∑ b ∈ T, (((N' (g b)).card : ℝ) + ρ * x) :=
            sum_le_sum fun b hb => (hh b hb).2.2
        _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, hTc]
    nlinarith

end core2

/-- **Upper bound.** If `C < 2t`, `n` is large and every maximal independent set of an `n`-vertex
graph misses at most `C√n` vertices, then some `t` vertices meet all maximal independent sets. -/
theorem upper (t : ℕ) (ht : 1 ≤ t) (C : ℝ) (hC0 : 0 ≤ C) (hCt : C < 2 * t) :
    ∃ n0 : ℕ, ∀ (V : Type) [Fintype V] (H : SimpleGraph V), n0 ≤ Fintype.card V →
      (∀ I, MIS H I → ((univ \ I).card : ℝ) ≤ C * √(Fintype.card V)) →
      ∃ T : Finset V, T.card ≤ t ∧ ∀ I, MIS H I → ¬ Disjoint I T := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  set g : ℝ := 2 * t - C with hg
  have hg0 : 0 < g := by linarith
  set ε : ℝ := g / (32 * t) with hε
  have hε0 : 0 < ε := by positivity
  have hεt : ε * t = g / 32 := by rw [hε]; field_simp
  have hε8 : 8 * ε ≤ 1 := by
    rw [hε, ← mul_div_assoc, div_le_one (by positivity)]
    linarith
  set K : ℕ := ⌈C ^ 2 / ε⌉₊ with hK
  have hK1 : C ^ 2 ≤ ε * K := by
    have := Nat.le_ceil (C ^ 2 / ε)
    rw [div_le_iff₀ hε0] at this
    linarith
  set δ : ℝ := ε / (C + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : (C + 1) * δ = ε := by rw [hδ]; field_simp
  set M : ℕ := max (max t 2) ⌈(C + 1) / δ⌉₊ with hM
  have hMt : t ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM2 : 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hMδ : C + 1 ≤ M * δ := by
    have h1 := Nat.le_ceil ((C + 1) / δ)
    have h2 : (⌈(C + 1) / δ⌉₊ : ℝ) ≤ M := by exact_mod_cast le_max_right _ _
    have := h1.trans h2
    rwa [div_le_iff₀ hδ0] at this
  set μ : ℝ := min (δ / t) (min (1 / (2 * (M : ℝ) ^ 2)) (g / (8 * (t : ℝ) ^ 2))) with hμ
  have hμ0 : 0 < μ := by positivity
  have hμ1 : t * μ ≤ δ := by
    have h1 : μ ≤ δ / t := min_le_left _ _
    rw [le_div_iff₀ ht0] at h1
    linarith
  have hμ2 : (M : ℝ) ^ 2 * μ ≤ 1 / 2 := by
    have h1 : μ ≤ 1 / (2 * (M : ℝ) ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hμ3 : (t : ℝ) ^ 2 * μ ≤ g / 8 := by
    have h1 : μ ≤ g / (8 * (t : ℝ) ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set ρ : ℝ := min δ (g / (8 * t)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ δ := min_le_left _ _
  have hρ2 : t * ρ ≤ g / 8 := by
    have h1 : ρ ≤ g / (8 * t) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set Q : ℕ := ⌈C / ρ⌉₊ with hQ
  have hQ1 : C ≤ ρ * Q := by
    have := Nat.le_ceil (C / ρ)
    rw [div_le_iff₀ hρ0] at this
    linarith
  set P : ℕ := ⌈K * C / μ⌉₊ with hP
  have hP1 : K * C ≤ μ * P := by
    have := Nat.le_ceil (K * C / μ)
    rw [div_le_iff₀ hμ0] at this
    linarith
  obtain ⟨R, hR⟩ := ramsey (κ := Option (Fin K)) _ (fun _ => M) rfl
  set G : ℝ := ((Q : ℝ) + 1) ^ K * (R * (K * (P * (C + 1)) + 1)) with hG
  have hG0 : 0 ≤ G := by positivity
  set X0 : ℝ := 1 + C / ε + G / ε + 2 * t * P / g with hX0
  refine ⟨⌈X0 ^ 2⌉₊, fun V _ H hn hm => ?_⟩
  set x : ℝ := √(Fintype.card V) with hx
  have hX00 : 0 ≤ X0 := by positivity
  have hxX : X0 ≤ x := by
    rw [hx]
    refine Real.le_sqrt_of_sq_le ?_
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have a1 : 0 ≤ C / ε := by positivity
  have a2 : 0 ≤ G / ε := by positivity
  have a3 : 0 ≤ 2 * t * P / g := by positivity
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hnx : (Fintype.card V : ℝ) = x ^ 2 := by
    rw [hx, Real.sq_sqrt (by positivity)]
  have b1 : C ≤ ε * x := by
    have : C / ε ≤ x := by linarith
    rw [div_le_iff₀ hε0] at this
    linarith
  have b2 : G ≤ ε * x := by
    have : G / ε ≤ x := by linarith
    rw [div_le_iff₀ hε0] at this
    linarith
  have b3 : 2 * t * P < g * x := by
    have : 2 * t * P / g < x := by linarith
    rw [div_lt_iff₀ hg0] at this
    linarith
  by_contra hcon
  push Not at hcon
  have havoid : ∀ T : Finset V, T.card ≤ t → ∃ I, MIS H I ∧ Disjoint I T := hcon
  have hiso : ∀ v, ∃ u, H.Adj v u := by
    intro v
    obtain ⟨I, hI, hd⟩ := havoid {v} (by simpa using ht)
    obtain ⟨u, _, hu⟩ := hI.2 v (fun h => disjoint_left.1 hd h (mem_singleton_self v))
    exact ⟨u, hu⟩
  obtain ⟨B, B', A2, B3, hB, hB'B, hA2B, hBK, hA2, hB3, hB3A, hw, hB3c⟩ :=
    stage1 H (K := K) hx0 hnx hC0 hε0 hε8 hδ0 hm hiso (by nlinarith) hK1 (by nlinarith)
  set D1 : ℕ := ⌈C * x⌉₊ with hD1
  have hD1' : (D1 : ℝ) ≤ (C + 1) * x := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ C * x)).le
    linarith
  refine stage2 H (R := R) (D1 := D1) (M := M) hx0 ht hC0 hε8 hδ0 hμ0 hρ0 hm havoid hP1 hQ1
    (Nat.le_ceil _) hM2 hMt (by linarith) hμ1 hρ1 (fun S Q => hR S Q) ?_ ?_
    hB hB'B hA2B hBK hA2 hB3 hB3A hw hB3c
  · push_cast
    calc ((Q : ℝ) + 1) ^ K * (R * (K * (P * D1) + 1))
        ≤ ((Q : ℝ) + 1) ^ K * (R * (K * (P * ((C + 1) * x)) + 1 * x)) := by gcongr; linarith
      _ = G * x := by rw [hG]; ring
      _ ≤ (ε * x) * x := mul_le_mul_of_nonneg_right b2 hx0.le
      _ = _ := by ring
  · have c1 : (t : ℝ) * (ρ * x) ≤ g * x / 8 := by
      calc (t : ℝ) * (ρ * x) = (t * ρ) * x := by ring
        _ ≤ g / 8 * x := mul_le_mul_of_nonneg_right hρ2 hx0.le
        _ = _ := by ring
    have c2 : (t : ℝ) ^ 2 * (μ * x) ≤ g * x / 8 := by
      calc (t : ℝ) ^ 2 * (μ * x) = ((t : ℝ) ^ 2 * μ) * x := by ring
        _ ≤ g / 8 * x := mul_le_mul_of_nonneg_right hμ3 hx0.le
        _ = _ := by ring
    have c3 : 2 * t * ((1 - 4 * ε) * x) = 2 * t * x - g * x / 4 := by
      have : 2 * t * ((1 - 4 * ε) * x) = 2 * t * x - 8 * (ε * t) * x := by ring
      rw [this, hεt]; ring
    have c4 : 2 * (t : ℝ) * x - C * x = g * x := by rw [hg]; ring
    linarith

end E611

namespace E611
set_option autoImplicit false

/-- The rook board with reservoirs, on `Fin n`: with `L` rows, vertex `v` lies in row `v % L` and
has height `v / L`; heights `< t` are board squares (columns), the others are reservoir vertices. -/
def rook (n t L : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u.val % L = v.val % L ∧ (u.val / L < t ∨ v.val / L < t)) ∨
    (u.val / L < t ∧ v.val / L < t ∧ u.val / L = v.val / L))
  symm := ⟨fun u v h => by
    obtain ⟨h1, h2⟩ := h
    refine ⟨h1.symm, ?_⟩
    rcases h2 with ⟨a, b⟩ | ⟨a, b, c⟩
    · exact Or.inl ⟨a.symm, b.symm⟩
    · exact Or.inr ⟨b, a, c.symm⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

lemma fin_ext_div {n L : ℕ} {u v : Fin n} (h1 : u.val % L = v.val % L)
    (h2 : u.val / L = v.val / L) : u = v := by
  apply Fin.ext
  rw [← Nat.div_add_mod u.val L, ← Nat.div_add_mod v.val L, h1, h2]

lemma rook_loss {n t L : ℕ} (hL : 0 < L) {I : Finset (Fin n)}
    (hI : MIS (rook n t L) I) :
    (univ \ I).card ≤ t * L + t * ((n - 1) / L + 1 - t) := by
  set core : Finset (Fin n) := univ.filter (fun v => v.val / L < t) with hcore
  set J : Finset (Fin n) := I.filter (fun v => v.val / L < t) with hJ
  have hsub : univ \ I ⊆ core ∪ J.biUnion
      (fun u => univ.filter (fun v => t ≤ v.val / L ∧ v.val % L = u.val % L)) := by
    intro v hv
    have hvI : v ∉ I := (mem_sdiff.1 hv).2
    by_cases hc : v.val / L < t
    · exact mem_union_left _ (by simp [hcore, hc])
    · obtain ⟨u, hu, -, h⟩ := hI.2 v hvI
      refine mem_union_right _ (mem_biUnion.2 ⟨u, ?_, ?_⟩)
      · refine mem_filter.2 ⟨hu, ?_⟩
        rcases h with ⟨_, h | h⟩ | ⟨h, _, _⟩
        · exact absurd h hc
        · exact h
        · exact absurd h hc
      · refine mem_filter.2 ⟨mem_univ _, not_lt.1 hc, ?_⟩
        rcases h with ⟨h, _⟩ | ⟨h, _, _⟩
        · exact h
        · exact absurd h hc
  have h1 : core.card ≤ t * L := by
    calc core.card ≤ (range (t * L)).card := by
          refine card_le_card_of_injOn (fun v => v.val) ?_ (fun a _ b _ h => Fin.ext h)
          intro v hv
          have := (mem_filter.1 (mem_coe.1 hv)).2
          exact mem_coe.2 (mem_range.2 ((Nat.div_lt_iff_lt_mul hL).1 this))
      _ = _ := card_range _
  have h2 : J.card ≤ t := by
    calc J.card ≤ (range t).card := by
          refine card_le_card_of_injOn (fun v => v.val / L) ?_ ?_
          · intro v hv
            exact mem_coe.2 (mem_range.2 (mem_filter.1 (mem_coe.1 hv)).2)
          · intro a ha b hb h
            have ha := mem_filter.1 (mem_coe.1 ha)
            have hb := mem_filter.1 (mem_coe.1 hb)
            by_contra hne
            exact hI.1 a ha.1 b hb.1 ⟨hne, Or.inr ⟨ha.2, hb.2, h⟩⟩
      _ = _ := card_range _
  have h3 : ∀ u ∈ J, (univ.filter (fun v : Fin n => t ≤ v.val / L ∧ v.val % L = u.val % L)).card
      ≤ (n - 1) / L + 1 - t := by
    intro u _
    calc _ ≤ (Finset.Ico t ((n - 1) / L + 1)).card := by
          refine card_le_card_of_injOn (fun v => v.val / L) ?_ ?_
          · intro v hv
            have hv := (mem_filter.1 (mem_coe.1 hv)).2
            refine mem_coe.2 (Finset.mem_Ico.2 ⟨hv.1, Nat.lt_succ_of_le ?_⟩)
            exact Nat.div_le_div_right (by have := v.isLt; omega)
          · intro a ha b hb h
            have ha := (mem_filter.1 (mem_coe.1 ha)).2
            have hb := (mem_filter.1 (mem_coe.1 hb)).2
            exact fin_ext_div (ha.2.trans hb.2.symm) h
      _ = _ := Nat.card_Ico _ _
  calc (univ \ I).card ≤ _ := card_le_card hsub
    _ ≤ core.card + _ := card_union_le _ _
    _ ≤ t * L + J.card * ((n - 1) / L + 1 - t) :=
        Nat.add_le_add h1 (card_biUnion_le_card_mul _ _ _ h3)
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ h2) _

lemma rook_avoid {n t L : ℕ} (hL : 0 < L) (htn : (t + 1) * L ≤ n) (T : Finset (Fin n))
    (hT : T.card ≤ t) : ∃ I, MIS (rook n t L) I ∧ Disjoint I T := by
  set T1 : Finset (Fin n) := T.filter (fun v => ¬ v.val / L < t) with hT1
  set T2 : Finset (Fin n) := T.filter (fun v => v.val / L < t) with hT2
  have hT12 : T2.card + T1.card = T.card := card_filter_add_card_filter_not _
  set Q : Finset ℕ := T1.image (fun v => v.val % L) with hQ
  have hQc : Q.card ≤ t := card_image_le.trans (by omega)
  obtain ⟨e, he, hinj⟩ : ∃ e : ℕ → ℕ, (∀ r ∈ Q, e r < t) ∧ ∀ r ∈ Q, ∀ r' ∈ Q, e r = e r' → r = r' := by
    refine ⟨fun r => if h : r ∈ Q then (Q.equivFin ⟨r, h⟩ : ℕ) else 0, ?_, ?_⟩
    · intro r hr
      simp only [hr, dite_true]
      exact (Fin.is_lt _).trans_le hQc
    · intro r hr r' hr' h
      simp only [hr, hr', dite_true] at h
      exact congrArg Subtype.val (Q.equivFin.injective (Fin.ext h))
  -- a cyclic shift avoiding the squares of `T`
  obtain ⟨s, hs⟩ : ∃ s : ℕ, ∀ v ∈ T, v.val / L < t → v.val % L ∈ Q →
      v.val / L ≠ (e (v.val % L) + s) % t := by
    by_cases h0 : T1 = ∅
    · refine ⟨0, fun v _ _ h => ?_⟩
      rw [hQ, h0] at h
      simp at h
    · have hT1pos : 0 < T1.card := card_pos.2 (ne_empty_iff_nonempty.1 h0)
      by_contra hcon
      push Not at hcon
      choose φ hφT hφc hφQ hφ using hcon
      have : t ≤ T2.card := by
        calc t = (range t).card := (card_range t).symm
          _ ≤ T2.card := by
            refine card_le_card_of_injOn φ ?_ ?_
            · intro s _
              exact mem_coe.2 (mem_filter.2 ⟨hφT s, hφc s⟩)
            · intro s hs s' hs' h
              have hs := mem_range.1 (mem_coe.1 hs)
              have hs' := mem_range.1 (mem_coe.1 hs')
              have h1 := hφ s
              have h2 := hφ s'
              rw [← h] at h2
              have h3 : s ≡ s' [MOD t] := Nat.ModEq.add_left_cancel' _ (h1.symm.trans h2)
              rwa [Nat.ModEq, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hs'] at h3
      omega
  have hcell : ∀ c r, r < L → (c * L + r) % L = r ∧ (c * L + r) / L = c := by
    intro c r hr
    constructor
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    · rw [Nat.add_div_of_dvd_right (Dvd.intro_left c rfl), Nat.mul_div_cancel _ hL,
        Nat.div_eq_of_lt hr, add_zero]
  set I : Finset (Fin n) := univ.filter (fun v => (t ≤ v.val / L ∧ v.val % L ∉ Q) ∨
    (v.val / L < t ∧ v.val % L ∈ Q ∧ v.val / L = (e (v.val % L) + s) % t)) with hI
  have hmem : ∀ v, v ∈ I ↔ ((t ≤ v.val / L ∧ v.val % L ∉ Q) ∨
    (v.val / L < t ∧ v.val % L ∈ Q ∧ v.val / L = (e (v.val % L) + s) % t)) := by
    intro v; simp [hI]
  refine ⟨I, ⟨?_, ?_⟩, ?_⟩
  · intro u hu v hv hadj
    rw [hmem] at hu hv
    obtain ⟨hne, h⟩ := hadj
    rcases hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2, hu3⟩ <;> rcases hv with ⟨hv1, hv2⟩ | ⟨hv1, hv2, hv3⟩
    · omega
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩
      · exact hu2 (h ▸ hv2)
      · omega
    · rcases h with ⟨h, _⟩ | ⟨_, h, _⟩
      · exact hv2 (h ▸ hu2)
      · omega
    · rcases h with ⟨h, _⟩ | ⟨_, _, h⟩
      · exact hne (fin_ext_div h (by rw [hu3, hv3, h]))
      · have h1 : (e (u.val % L) + s) % t = (e (v.val % L) + s) % t := by rw [← hu3, ← hv3, h]
        have h2 : e (u.val % L) ≡ e (v.val % L) [MOD t] := Nat.ModEq.add_right_cancel' _ h1
        rw [Nat.ModEq, Nat.mod_eq_of_lt (he _ hu2), Nat.mod_eq_of_lt (he _ hv2)] at h2
        exact hne (fin_ext_div (hinj _ hu2 _ hv2 h2) h)
  · intro v hv
    rw [hmem] at hv
    push Not at hv
    have hr : v.val % L < L := Nat.mod_lt _ hL
    by_cases hQv : v.val % L ∈ Q
    · have htpos : 0 < t := lt_of_le_of_lt (Nat.zero_le _) (he _ hQv)
      set c := (e (v.val % L) + s) % t with hc
      have hct : c < t := Nat.mod_lt _ htpos
      obtain ⟨h1, h2⟩ := hcell c _ hr
      have hlt : c * L + v.val % L < n := by
        calc _ < c * L + L := by omega
          _ = (c + 1) * L := by ring
          _ ≤ (t + 1) * L := Nat.mul_le_mul_right _ (by omega)
          _ ≤ n := htn
      refine ⟨⟨c * L + v.val % L, hlt⟩, ?_, ?_, ?_⟩
      · rw [hmem]
        refine Or.inr ?_
        simp only [h1, h2]
        exact ⟨hct, hQv, rfl⟩
      · intro heq
        have h3 : v.val / L = c := by rw [heq]; exact h2
        exact hv.2 (by omega) hQv h3
      · refine Or.inl ⟨by simp only [h1], Or.inr (by simp only [h2]; exact hct)⟩
    · have hvc : v.val / L < t := by
        by_contra h
        exact hQv (hv.1 (not_lt.1 h))
      obtain ⟨h1, h2⟩ := hcell t _ hr
      have hlt : t * L + v.val % L < n := by
        calc _ < t * L + L := by omega
          _ = (t + 1) * L := by ring
          _ ≤ n := htn
      refine ⟨⟨t * L + v.val % L, hlt⟩, ?_, ?_, ?_⟩
      · rw [hmem]
        refine Or.inl ?_
        simp only [h1, h2]
        exact ⟨le_rfl, hQv⟩
      · intro heq
        have h3 : v.val / L = t := by rw [heq]; exact h2
        omega
      · exact Or.inl ⟨by simp only [h1], Or.inl hvc⟩
  · rw [disjoint_left]
    intro v hv hvT
    rw [hmem] at hv
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact h2 (mem_image.2 ⟨v, mem_filter.2 ⟨hvT, not_lt.2 h1⟩, rfl⟩)
    · exact hs v hvT h1 h2 h3

lemma sqrt_bound (n : ℕ) (hn : 1 ≤ n) :
    ((Nat.sqrt n : ℕ) : ℝ) + (((n - 1) / Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * √n + 1 := by
  set s := Nat.sqrt n with hs
  have hs0 : 0 < s := Nat.sqrt_pos.2 hn
  have h1 : s * s ≤ n := Nat.sqrt_le n
  have h2 : n ≤ s * s + s + s := Nat.sqrt_le_add n
  by_cases h : n ≤ s * s + s
  · have h3 : (n - 1) / s ≤ s := by
      refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hs0).2 ?_)
      change n - 1 < (s + 1) * s
      have : (s + 1) * s = s * s + s := by ring
      omega
    have h4 : (s : ℝ) ≤ √n := Real.le_sqrt_of_sq_le (by exact_mod_cast (by rw [sq]; exact h1))
    have h5 : (((n - 1) / s : ℕ) : ℝ) ≤ s := by exact_mod_cast h3
    push_cast at h5 ⊢
    linarith
  · have h3 : (n - 1) / s ≤ s + 1 := by
      refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hs0).2 ?_)
      change n - 1 < (s + 1 + 1) * s
      have : (s + 1 + 1) * s = s * s + s + s := by ring
      omega
    have h4 : (s : ℝ) + 1 / 2 ≤ √n := by
      refine Real.le_sqrt_of_sq_le ?_
      have h6 : ((s * s + s + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : s * s + s + 1 ≤ n)
      push_cast at h6
      nlinarith
    have h5 : (((n - 1) / s : ℕ) : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at h5 ⊢
    linarith

/-- **Lower bound.** -/
theorem lower (t n : ℕ) (h : (t + 1) ^ 2 ≤ n) :
    ∃ H : SimpleGraph (Fin n), (∀ I, MIS H I → ((univ \ I).card : ℝ) ≤ 2 * t * √n) ∧
      ∀ T : Finset (Fin n), T.card ≤ t → ∃ I, MIS H I ∧ Disjoint I T := by
  have hn : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by omega)) h
  set L := Nat.sqrt n with hL
  have hL0 : 0 < L := Nat.sqrt_pos.2 hn
  have htL : t + 1 ≤ L := Nat.le_sqrt'.2 h
  have htn : (t + 1) * L ≤ n := (Nat.mul_le_mul_right _ htL).trans (Nat.sqrt_le n)
  refine ⟨rook n t L, fun I hI => ?_, fun T hT => rook_avoid hL0 htn T hT⟩
  have h1 := rook_loss hL0 hI
  have h2 := sqrt_bound n hn
  rw [← hL] at h2
  set c := (n - 1) / L + 1 with hc
  have h3 : t ≤ c := by
    have : t ≤ (n - 1) / L := by
      rw [Nat.le_div_iff_mul_le hL0]
      have : (t + 1) * L = t * L + L := by ring
      omega
    omega
  have h4 : ((univ \ I).card : ℝ) ≤ t * L + t * ((c : ℝ) - t) := by
    have : ((univ \ I).card : ℝ) ≤ ((t * L + t * (c - t) : ℕ) : ℝ) := by exact_mod_cast h1
    rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h3] at this
  have h5 : (t : ℝ) * (1 - t) ≤ 0 := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ t := by exact_mod_cast h0
      nlinarith
  have h6 : (t : ℝ) * (L + c) ≤ t * (2 * √n + 1) := mul_le_mul_of_nonneg_left h2 (by positivity)
  nlinarith

/-! ### Statement for cliques -/

/-- `s` is an inclusion-maximal clique of `G`. -/
def IsMaxClique {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : Prop :=
  Maximal (fun s : Finset (Fin n) => G.IsClique (s : Set (Fin n))) s

/-- The clique transversal number: the least size of a set meeting every maximal clique. -/
noncomputable def tau {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k | ∃ T : Finset (Fin n), T.card = k ∧ ∀ s, IsMaxClique G s → ∃ v ∈ s, v ∈ T}

lemma indep_iff {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    Indep Gᶜ s ↔ G.IsClique (s : Set (Fin n)) := by
  constructor
  · intro h x hx y hy hxy
    have := h x (mem_coe.1 hx) y (mem_coe.1 hy)
    rw [SimpleGraph.compl_adj] at this
    by_contra hcon
    exact this ⟨hxy, hcon⟩
  · intro h x hx y hy hxy
    rw [SimpleGraph.compl_adj] at hxy
    exact hxy.2 (h (mem_coe.2 hx) (mem_coe.2 hy) hxy.1)

lemma mis_iff {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    MIS Gᶜ s ↔ IsMaxClique G s := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(indep_iff G s).1 h1, fun s' hs' hss' v hv => ?_⟩
    by_contra hvs
    obtain ⟨u, hu, huv⟩ := h2 v hvs
    exact (indep_iff G s').2 hs' v hv u (hss' hu) huv
  · intro h
    have h1 := (indep_iff G s).2 h.prop
    refine ⟨h1, fun v hv => ?_⟩
    obtain ⟨I, hI, hsI⟩ := exists_mis Gᶜ s h1
    have : I ⊆ s := h.le_of_ge ((indep_iff G I).1 hI.1) hsI
    have hIs : I = s := Subset.antisymm this hsI
    rw [← hIs] at hv ⊢
    exact hI.2 v hv

lemma card_compl_real {n : ℕ} (s : Finset (Fin n)) :
    ((univ \ s).card : ℝ) + s.card = n := by
  have := card_sdiff_add_card_eq_card (subset_univ s)
  rw [card_univ, Fintype.card_fin] at this
  exact_mod_cast this

/-- **Main theorem.** For every real `C ≥ 0` and all large `n`, the largest clique transversal
number of an `n`-vertex graph all of whose maximal cliques have at least `n - C√n` vertices is
exactly `⌊C/2⌋ + 1`. -/
theorem main (C : ℝ) (hC : 0 ≤ C) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
    IsGreatest {k : ℕ | ∃ G : SimpleGraph (Fin n),
      (∀ s, IsMaxClique G s → (n : ℝ) - C * √n ≤ s.card) ∧ tau G = k} (⌊C / 2⌋₊ + 1) := by
  set t := ⌊C / 2⌋₊ with ht
  have hlt : C < 2 * ((t + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (C / 2)
    push_cast
    linarith
  obtain ⟨n0, hn0⟩ := upper (t + 1) (by omega) C hC hlt
  have hup : ∀ n, n0 ≤ n → ∀ G : SimpleGraph (Fin n),
      (∀ s, IsMaxClique G s → (n : ℝ) - C * √n ≤ s.card) → tau G ≤ t + 1 := by
    intro n hn G hG
    obtain ⟨T, hT, hTI⟩ := hn0 (Fin n) Gᶜ (by simpa using hn) (by
      intro I hI
      have h1 := hG I ((mis_iff G I).1 hI)
      have h2 := card_compl_real I
      rw [Fintype.card_fin]
      convert (by linarith : ((univ \ I).card : ℝ) ≤ C * √n))
    refine le_trans (Nat.sInf_le ⟨T, rfl, fun s hs => ?_⟩) hT
    exact not_disjoint_iff.1 (hTI s ((mis_iff G s).2 hs))
  refine ⟨max n0 ((t + 1) ^ 2), fun n hn => ⟨?_, ?_⟩⟩
  · obtain ⟨H, hH1, hH2⟩ := lower t n ((le_max_right _ _).trans hn)
    have hG : ∀ s, IsMaxClique Hᶜ s → (n : ℝ) - C * √n ≤ s.card := by
      intro s hs
      have h0 := (mis_iff Hᶜ s).2 hs
      rw [compl_compl] at h0
      have h1 := hH1 s h0
      have h2 := card_compl_real s
      have h3 : (t : ℝ) ≤ C / 2 := Nat.floor_le (by positivity)
      have h4 : 2 * (t : ℝ) * √n ≤ C * √n :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      linarith
    refine ⟨Hᶜ, hG, le_antisymm (hup n ((le_max_left _ _).trans hn) _ hG) ?_⟩
    have hne : {k | ∃ T : Finset (Fin n), T.card = k ∧
        ∀ s, IsMaxClique Hᶜ s → ∃ v ∈ s, v ∈ T}.Nonempty := by
      by_contra hcon
      have h1 : tau Hᶜ = 0 := by
        unfold tau
        rw [Set.not_nonempty_iff_eq_empty.1 hcon, Nat.sInf_empty]
      -- `univ` is a transversal since maximal cliques are nonempty
      refine hcon ⟨_, univ, rfl, fun s hs => ?_⟩
      have h0 := (mis_iff Hᶜ s).2 hs
      have hpos : 0 < n := lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans hn)
      by_cases hse : s = ∅
      · obtain ⟨u, hu, _⟩ := h0.2 ⟨0, hpos⟩ (by simp [hse])
        exact ⟨u, hu, mem_univ _⟩
      · obtain ⟨v, hv⟩ := ne_empty_iff_nonempty.1 hse
        exact ⟨v, hv, mem_univ _⟩
    obtain ⟨T, hTc, hT⟩ := Nat.sInf_mem hne
    change t + 1 ≤ sInf _
    rw [← hTc]
    by_contra hcon
    obtain ⟨I, hI, hd⟩ := hH2 T (by omega)
    obtain ⟨v, hv, hvT⟩ := hT I ((mis_iff Hᶜ I).1 (by rwa [compl_compl]))
    exact disjoint_left.1 hd hv hvT
  · rintro k ⟨G, hG, rfl⟩
    exact hup n ((le_max_left _ _).trans hn) G hG

end E611

#print axioms E611.main
#print axioms E611.upper
#print axioms E611.lower
