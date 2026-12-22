# The Bollobás–Erdős clique-transversal threshold for every fixed transversal number (Erdős #611, second-order regime)

## 1. Statement

G is a finite simple graph on n vertices, a *maximal clique* is an inclusion-maximal complete vertex
set, and τ(G) is the least size of a vertex set meeting every maximal clique.

**Theorem 1.** For every real C ≥ 0 there is n₀(C) such that for every n ≥ n₀(C)

  max { τ(G) : |V(G)| = n and every maximal clique of G has at least n − C√n vertices } = ⌊C/2⌋ + 1.

It follows from two statements.

**Theorem 2 (upper bound).** Let t ≥ 1 be an integer and 0 ≤ C < 2t. There is n₀(t,C) such that if n ≥ n₀ and
every maximal clique of an n-vertex graph G has at least n − C√n vertices, then τ(G) ≤ t.

**Theorem 3 (lower bound).** Let t ≥ 0 and n ≥ (t+1)². There is an n-vertex graph with τ ≥ t+1, all of
whose maximal cliques have at least n − t⌈2√n⌉ + t² + t ≥ n − 2t√n vertices.

*Theorem 1 from 2 and 3.* Upper bound: Theorem 2 with t = ⌊C/2⌋+1. Lower bound: Theorem 3 with
t = ⌊C/2⌋, since 2t√n ≤ C√n; the two together give equality for n ≥ max(n₀, (⌊C/2⌋+1)²).

**Corollary.** For fixed t ≥ 1 and n ≥ (t+1)² let K_t(n) be the largest q for which some n-vertex graph has all maximal
cliques of size ≥ q and τ ≥ t+1. Then K_t(n) = n − (2t+o(1))√n, more precisely
n − t⌈2√n⌉ + t² + t ≤ K_t(n) ≤ n − 2t√n + o(√n) (the left inequality for n ≥ (t+1)²).

The formula n − t⌈2√n⌉ + t² + t is only a lower bound for K_t(n): for t = 2 and n = 10 it gives 2, while the true value is 4. Nothing is claimed about the size of n₀ (it comes from Ramsey's theorem and is enormous), about the
o(√n) term, or about t growing with n.

**Lean.** Theorems 1, 2 and 3 (the last with the bound n − 2t√n) are proved in Lean 4.37.1/Mathlib:
`E611.main`, `E611.upper`, `E611.lower` in `lean/E611.lean`. No `sorry`; axioms propext,
Classical.choice, Quot.sound. The sharper form n − t⌈2√n⌉ + t² + t is proved by hand below and tested by
`check_rook.py`; it is not in the Lean file.

## 2. What was known

* t = 1: Bollobás–Erdős, in Erdős–Gallai–Tuza, Discrete Math. 108 (1992) 279–289 (note added in proof):
  q ≥ n+3−⌈2√n⌉ forces τ = 1, and this is sharp. In the complement it is the bound i(H) ≤ n+2−2√n on
  independent domination (Bollobás–Cockayne; Favaron).
* The graph of Section 3 and the value τ = t+1 are essentially Construction 5.1 ("rook board with reservoirs") of the
  preprint by GitHub user 21ybv, https://doi.org/10.5281/zenodo.24820859. We claim no novelty for it. Differences: there all rows have
  equally many reservoir vertices, here the numbers may differ by one, so that every n is covered without padding, and the transversal argument is a cyclic
  shift instead of a greedy choice.
* For fixed t the *order* √n of n − K_t(n) is noted in the survey file of
  https://github.com/21ybv/erdos-clique-transversals (`proofs/611/LITERATURE_SURVEY.md`), which quotes the bound i ≤ n+2δ−2√(δn) of Sun–Wang,
  JCTB 76 (1999) 240–246, for independent domination; we did not read that paper. Our own remark: τ ≥ t+1 forces minimum degree ≥ t in the complement (a vertex and
  its neighbours in the complement form a transversal), and the bound decreases in δ for δ < n/4, so K_t(n) ≤ n − 2√(tn) + 2t for large n.
  The rook board gives n − 2t√n + O(1). These differ by the factor √t.
* The two questions of #611 in the linear regime (cliques of size cn) were studied by Cooper and Hollars (arXiv:2607.15486) and answered by Cinna Davis
  (https://itsdavis.com/solved-conjectures/results/erdos-611-clique-transversals/); a Lean version by Hong Haomiao is in
  https://github.com/dumbjack/erdos-611-lean. That regime is not touched here.

**New here, as far as a search found (22 Dec 2026):** Theorem 2 for t ≥ 2, i.e. that the constant is 2t and not
something between 2√t and 2t, and hence the exact value ⌊C/2⌋+1 in Theorem 1.

## 3. Complement language and proof of Theorem 3

Let H be the complement of G. Maximal cliques of G are the maximal independent sets (MIS) of H, i.e. the
independent sets I such that every vertex outside I has a neighbour in I. An MIS I *misses* the n−|I|
vertices outside it. Every independent set extends to an MIS.

Put L = ⌊√n⌋ ≥ t+1. Write v ∈ {0,…,n−1} as (row, height) = (v mod L, ⌊v/L⌋). Vertices of height < t are
*squares* (the height is the column); the others are *reservoir* vertices. Since n ≥ L² ≥ (t+1)L, all tL squares
exist and every row has a reservoir vertex. Two vertices are adjacent in H if they are in the same row and at least
one is a square, or both are squares in the same column.

*Size.* Let I be an MIS. The squares in I are in distinct rows and distinct columns; let h ≤ t be their
number. If a row has a square in I, none of its reservoir vertices is in I; if not, all its reservoir vertices are
(their only neighbours are the squares of the row). A row has at most c − t reservoir vertices, c = ⌈n/L⌉. So I
misses at most (tL − h) + h(c−t) = tL + h(c−t−1) ≤ tL + t(c−t−1) = t(L+c) − t² − t vertices (c ≥ t+1). Finally
L + ⌈n/L⌉ = ⌈2√n⌉: with s = ⌊√n⌋ both sides are 2s, 2s+1, 2s+2 for n = s², s² < n ≤ s²+s,
s²+s < n ≤ s²+2s respectively. So |I| ≥ n − t⌈2√n⌉ + t² + t ≥ n − 2t√n (as t⌈2√n⌉ ≤ 2t√n + t).

*Transversals.* Let |T| ≤ t. Let Q be the set of rows containing a reservoir vertex of T. If Q ≠ ∅, number
the rows of Q by e: Q → {0,…,|Q|−1}; |Q| ≤ t. For s ∈ {0,…,t−1} put a rook on row r ∈ Q, column e(r)+s mod t; the
columns are distinct. A square of T is used by at most one s, and T has at most t−1 squares, so some s avoids T. Take
these squares and all reservoir vertices of the rows outside Q (if Q = ∅: all reservoir vertices). This set is
independent, disjoint from T, and dominating: a vertex in a row of Q is, or is adjacent to, the chosen square of
its row; a square in another row is adjacent to that row's reservoir. So T misses an MIS, and τ ≥ t+1. ∎

## 4. Proof of Theorem 2

Suppose it fails for some t ≥ 1, 0 ≤ C < 2t. Then for arbitrarily large n there is a graph H on n vertices such that,
with x = √n,

(a) every MIS misses at most Cx vertices;
(b) for every vertex set T with |T| ≤ t there is an MIS disjoint from T.

Consequences. (a′) If J is independent then at most Cx vertices have a neighbour in J (extend J to an MIS).
In particular all degrees are ≤ Cx. (b′) There is no isolated vertex (apply (b) to T = {v}). So C > 0, since for C = 0
there would be no edges.

**Constants** (depending only on t, C). g = 2t−C > 0; ε = g/(32t) ≤ 1/16; K = ⌈C²/ε⌉;
δ = ε/(C+1); an integer M ≥ max(t, 2, (C+1)/δ); μ = min(δ/t, 1/(2M²), g/(8t²)); ρ = min(δ, g/(8t));
P = ⌈KC/μ⌉; R a Ramsey number defined in Step 3. "n large" means large in terms of these.

**Step 1 (weights).** Let B be an MIS, A its complement, |A| ≤ Cx. Neighbours of vertices of B are in A. Define

* B′ = {b ∈ B : deg b ≤ K}. There are at most |A|·Cx ≤ C²n edges between A and B, so |B∖B′| ≤ C²n/K ≤ εn.
* For any vertex a, N′(a) = N(a) ∩ B′ and d(a) = |N′(a)|.
* A₂ = {a ∈ A : d(a) ≥ δx}, α = |A₂|.
* B₂ = {b ∈ B′ : N(b) ⊆ A₂}. A vertex of B′∖B₂ lies in N′(a) for some a ∈ A∖A₂, so |B′∖B₂| ≤ Cx·δx ≤ εn.

For large n also |A| ≤ εn, so |B₂| ≥ (1−3ε)n. For b ∈ B₂ let w(b) = Σ_{a∈N(b)} 1/d(a). Interchanging sums,
Σ_{b∈B₂} w(b) ≤ Σ_{a∈A₂} |N(a)∩B₂|/d(a) ≤ α, and α > 0 by (b′). So the number of b ∈ B₂ with
w(b)(1−4ε)n > α is at most (1−4ε)n. Hence

  B₃ = {b ∈ B₂ : w(b)·(1−4ε)n ≤ α} has |B₃| ≥ εn.

**Step 2 (well-separated vertices with the same signature).** Call a, a′ *near* if |N′(a) ∩ N′(a′)| ≥ μx.
For fixed a, Σ_{a′} |N′(a)∩N′(a′)| = Σ_{b∈N′(a)} deg b ≤ K·Cx, so a has at most KC/μ ≤ P near vertices. Every
a ∈ A₂ is near itself (μ ≤ δ).

For each b ∈ B₃ number its at most K neighbours injectively with indices in {1,…,K}. The *signature* of b
gives for each index p the number ⌊d(a)/(ρx)⌋, where a is the neighbour of b of index p, and 0 if there is none. As d(a) ≤ Cx,
the number of signatures is bounded by a constant. As d(a) ≥ δx ≥ ρx, the entry is ≥ 1 when the neighbour exists. So some
set F ⊆ B₃ of vertices with equal signature has |F| ≥ c·n, c > 0 constant.

Call b, b′ *bad* if some neighbour of b is near some neighbour of b′. Each b ∈ F is bad with at most
K·P·Cx = O(√n) vertices, so for large n a greedy choice gives R vertices of F, no two of them bad.

**Step 3 (Ramsey).** For two distinct chosen vertices b, b′ at least one of these holds:

 (0) whenever a ∈ N(b), a′ ∈ N(b′) have equal index, a and a′ are adjacent;
 (p) for the index p: b and b′ have neighbours a, a′ of index p, and a, a′ are not adjacent (1 ≤ p ≤ K).

By Ramsey's theorem with K+1 colours, if R is large (in terms of M, K), there are M chosen vertices for which all
pairs satisfy the same alternative.

*Alternative (p) is impossible.* The neighbours a₁,…,a_M of index p of the M vertices form an independent set. Each
has d ≥ δx, and |N′(a_i)∩N′(a_j)| < μx for i ≠ j (not bad; in particular a_i ≠ a_j). So at least Mδx − M²μx ≥
(C + 1 − ½)x > Cx vertices have a neighbour in this independent set, contradicting (a′).

**Step 4 (conclusion).** So (0) holds for all pairs. As M ≥ t, let T consist of t of the M vertices. By (b) there is an
MIS I with I∩T = ∅; each b ∈ T has a neighbour a_b ∈ I. Let J = {a_b : b ∈ T}, an independent subset of A₂. *The indices
of the a_b in N(b), b ∈ T, are distinct*: if b ≠ b′ had equal indices then a_b, a_{b′} would be adjacent by (0),
but both are in I.

(i) Σ_{b∈T} d(a_b) ≥ 2t(1−4ε)x − α − tρx. Fix b₁ ∈ T. All vertices in T have the same signature, so for each b ∈ T
there is a neighbour h_b of b₁ whose index is that of a_b, with ⌊d(h_b)/(ρx)⌋ = ⌊d(a_b)/(ρx)⌋; hence
d(h_b) ≤ d(a_b) + ρx. The h_b are distinct, so Σ_b 1/d(h_b) ≤ w(b₁) ≤ α/((1−4ε)n). With z = (1−4ε)x and
d ≥ 2z − z²/d (that is (d−z)² ≥ 0), Σ_b d(h_b) ≥ 2tz − z²·α/((1−4ε)n) = 2tz − (1−4ε)α ≥ 2tz − α.

(ii) *A good MIS.* J ∪ {v ∈ B : v has no neighbour in J} is independent; let I′ be an MIS containing it. It
misses S = ⋃_{b∈T} N′(a_b) ⊆ B. Overlaps are less than μx, so |S| ≥ Σ_b d(a_b) − t²μx.

(iii) |A₂ ∩ I′| ≤ tP. Let a ∈ A₂∩I′. A vertex of N′(a) is in B and not in I′, so it has a neighbour in J. So
N′(a) is covered by the t sets N′(a)∩N′(a_b), and as |N′(a)| ≥ δx ≥ tμx one of them has at least μx elements:
a is near some a_b. There are at most tP such a.

A₂ and S are disjoint, so I′ misses at least

 (α − tP) + |S| ≥ α − tP + 2t(1−4ε)x − α − tρx − t²μx = 2tx − 8tεx − tρx − t²μx − tP
  ≥ (2t − g/4 − g/8 − g/8)x − tP = (C + g/2)x − tP

vertices, which exceeds Cx for large n. This contradicts (a). ∎

## 5. How to check

* `python check_rook.py` (standard library, under a second): for t = 1, 2, 3 and 80 pairs (t,n), n ≤ 40, lists all MIS of the
  graph of Section 3, compares with the matching description, checks the size bound in exact arithmetic and τ = t+1
  exhaustively.
* `cd lean`, `lake exe cache get`, `lake build` (Lean 4.37.1, Mathlib v4.37.1; the file itself takes about one minute); the build prints the axioms.
  The definitions to read are `IsMaxClique`, `tau` and the statement `main`. `tau` counts all maximal cliques; `cliqueTransversalNumber` of Formal Conjectures ignores
  those with one vertex, which do not occur here for large n. `main` is not one of the statements in the Formal Conjectures file for #611.
