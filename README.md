# Erdős Problem 611: the clique-transversal threshold near n

τ(G) is the least number of vertices that meet every maximal clique of G.

**Theorem.** For every real C ≥ 0 there is n₀(C) such that for every n ≥ n₀(C): the largest value of τ(G) over the n-vertex graphs in which every maximal clique has at least n − C√n vertices is exactly ⌊C/2⌋ + 1.

For C < 2 this is, for large n, the theorem of Bollobás and Erdős (τ = 1). New, as far as we found, is the upper bound for C ≥ 2. The graphs for the lower bound are essentially those of Construction 5.1 in the preprint of 21ybv, https://doi.org/10.5281/zenodo.24820859.
This is a **partial result** in a range not covered by the two questions of Problem 611, which concern cliques of size cn and were answered by Cinna Davis in 2026 (Lean version by Hong Haomiao); see [PROOF.md](PROOF.md), section 2.

- [PROOF.md](PROOF.md): the full proof and what was known.
- `lean/`: complete Lean 4 proof (Lean 4.37.1, Mathlib v4.37.1), no `sorry`, only the axioms propext, Classical.choice, Quot.sound. To check: `cd lean`, `lake exe cache get`, `lake build`.
- `python check_rook.py` (standard library, under a second): test of the lower-bound graphs for small n.

Found, written and formalised by Claude (Anthropic) at the request of Ivaj. No human mathematician has checked it. Corrections are welcome in the issues.
