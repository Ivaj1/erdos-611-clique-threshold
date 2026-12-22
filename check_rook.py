"""From-scratch check (standard library only) of the finite statements used in PROOF.md.

For the graph H(n,t,L) of Section 2 (rook board with reservoirs) it enumerates ALL maximal
independent sets by a Bron-Kerbosch search, and
  * compares the family with the description by partial matchings used in the proof,
  * checks  min |I| >= n - 2 t sqrt(n)  in exact integer arithmetic, and
            min |I| >= n - t*ceil(2 sqrt n) + t^2 + t  (the sharper form of Section 2),
  * computes the transversal number exactly by exhausting all vertex sets of size <= t
    (none is a transversal) and exhibiting one of size t+1.
It also checks the case t = 1 against the Bollobas-Erdos threshold n + 3 - ceil(2 sqrt n).
"""
import itertools, math, sys, time


def ceil2sqrt(n):                       # ceil(2 sqrt n), exact
    r = math.isqrt(4 * n)
    return r if r * r == 4 * n else r + 1


def graph(n, t):
    L = math.isqrt(n)
    row = [v % L for v in range(n)]
    pos = [v // L for v in range(n)]
    adj = [0] * n
    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            cu, cv = pos[u] < t, pos[v] < t
            if (row[u] == row[v] and (cu or cv)) or (cu and cv and pos[u] == pos[v]):
                adj[u] |= 1 << v
    return L, row, pos, adj


def maximal_independent_sets(n, adj):
    """All maximal independent sets, as bit masks (Bron-Kerbosch on the complement)."""
    full = (1 << n) - 1
    non = [full & ~adj[v] & ~(1 << v) for v in range(n)]
    out = []

    def bk(R, P, X):
        if not P and not X:
            out.append(R)
            return
        best, piv, Q = -1, 0, P | X
        while Q:
            b = Q & -Q
            Q ^= b
            v = b.bit_length() - 1
            c = bin(P & non[v]).count("1")
            if c > best:
                best, piv = c, v
        C = P & ~non[piv]
        while C:
            b = C & -C
            C ^= b
            v = b.bit_length() - 1
            bk(R | b, P & non[v], X & non[v])
            P ^= b
            X |= b

    bk(0, full, 0)
    return out


def matching_family(n, t, L):
    """Partial matchings rows->columns, completed by the reservoirs of the unused rows."""
    res = [sum(1 << v for v in range(r, n, L) if v // L >= t) for r in range(L)]
    fam = []
    for h in range(min(t, L) + 1):
        for rows in itertools.combinations(range(L), h):
            rest = sum(res[r] for r in range(L) if r not in rows)
            for cols in itertools.permutations(range(t), h):
                fam.append(rest + sum(1 << (c * L + r) for r, c in zip(rows, cols)))
    return fam


def main():
    t0 = time.time()
    cases = [(1, n) for n in range(4, 41)] + [(2, n) for n in range(9, 37)] + \
            [(3, n) for n in range(16, 31)]
    for t, n in cases:
        L, row, pos, adj = graph(n, t)
        S = maximal_independent_sets(n, adj)
        fam = matching_family(n, t, L)
        assert len(S) == len(set(S)) and set(S) == set(fam) and len(fam) == len(set(fam)), (t, n)
        q = min(bin(s).count("1") for s in S)
        miss = n - q                    # largest number of missed vertices
        assert miss * miss <= 4 * t * t * n, (t, n, q)
        assert q >= n - t * ceil2sqrt(n) + t * t + t, (t, n, q)
        if t == 1:
            assert q == n + 2 - ceil2sqrt(n)
        for k in range(t + 1):
            for T in itertools.combinations(range(n), k):
                m = sum(1 << v for v in T)
                assert any(not (s & m) for s in S), ("small transversal", t, n, T)
        T = [t * L] + [c * L for c in range(t)]     # a reservoir vertex of row 0 and its core row
        m = sum(1 << v for v in T)
        assert len(T) == t + 1 and all(s & m for s in S)
        print(f"t={t} n={n:2d} rows={L} #MIS={len(S):6d} min|I|={q:2d} "
              f"n-t*ceil(2sqrt n)+t^2+t={n - t * ceil2sqrt(n) + t * t + t:2d} tau={t + 1}  ok")
    print(f"all {len(cases)} cases ok, {time.time() - t0:.1f} s")


if __name__ == "__main__":
    main()
