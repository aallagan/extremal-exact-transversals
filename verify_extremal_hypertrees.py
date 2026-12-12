#!/usr/bin/env python3
"""Computational supplement to "Extremal Exact-Transversal Polynomials of Uniform
Hypertrees and Bichromatic Partitions of 2-Trees" (J. Allagan and V. Voloshin).

Exhaustively enumerates r-uniform hypertrees (hypergraphs whose vertex-hyperedge
incidence graph is a tree) up to isomorphism and checks, in exact integer and
rational arithmetic (theorem names refer to the manuscript):

  T1  Universal moments: H(b) = r b^N and b H'(b) = mu H(b).
  T2  Two-sided extremal theorem: (H - L)/(z-b)^2 and (U - H)/(z-b)^2 lie in Z_{>=0}[z].
  T3  Characterization of the lower-extremal hypertrees: (a) H = L, (b) sizes of
      exact transversals in two consecutive values, the min/max recursion of the
      linear-time recognition theorem, (c), (d), (e), and W_b = s(r-s)/b agree.
  T4  Quantitative stability bound.
  T5  Attainability in every residue class (s-sun with k petals).
  T6  Integral lattice criterion and weighted min/max recursion on random
      nonuniform incidence forests (with isolated vertices), against brute force.
  T7  The double sun is the only 9-vertex extremal 2-tree class not obtained
      from K_3 by attaching petals.
  T8  Wasserstein stability: W_2(J, J_-)^2 <= Var J - theta(1 - theta).
  T9  Incidence matrices of forests have full row rank (uniqueness of beta), and
      the linear-time postorder elimination constructs the certificate beta.
  T10 Independent check of the branch recursion: H computed by brute-force
      enumeration of exact transversals agrees with the recursion (|V| <= 17).
  T11 Upper equality case of the Wiener bound (W_b = (N-1)^2 iff sunflower) and
      exact agreement of the min/max recursion with the support of H.

Usage:  python3 verify_extremal_hypertrees.py
Standard library only (Python >= 3.8).  The elapsed time is printed at the end.
"""
from fractions import Fraction
from collections import deque
import itertools

# ---------------------------------------------------------------- polynomials
def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]

def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r

def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return tuple(a)

def ev(H, z):
    return sum(Fraction(c) * Fraction(z) ** j for j, c in enumerate(H))

def der(H):
    return [j * c for j, c in enumerate(H)][1:] or [0]

def divide_by_square(F, b):
    """Return C with F = (z-b)^2 C, or None if the division is not exact."""
    F = [Fraction(x) for x in F]
    D = len(F) - 1
    if D < 2:
        return [] if all(x == 0 for x in F) else None
    C = [Fraction(0)] * (D - 1)
    for i in range(D - 2, -1, -1):          # top-down via expansion at infinity
        C[i] = sum((j - i - 1) * Fraction(b) ** (j - i - 2) * F[j] for j in range(i + 2, D + 1))
    prod = [Fraction(0)] * (D + 1)
    for i, c in enumerate(C):
        prod[i] += b * b * c; prod[i + 1] -= 2 * b * c; prod[i + 2] += c
    return C if prod == F else None

# ------------------------------------------------------------- hypertrees
# A hypertree is (adj, typ): adj = adjacency lists of the incidence tree,
# typ[x] in {'v','E'} (vertex node / hyperedge node).
def single(r):
    return ([[r] for _ in range(r)] + [list(range(r))], ['v'] * r + ['E'])

def attach(adj, typ, v, r):
    """Attach a new hyperedge at vertex v (with r-1 new vertices)."""
    adj = [a[:] for a in adj]; typ = typ[:]
    E = len(adj); new = list(range(E + 1, E + r))
    adj.append([v] + new); typ.append('E')
    for _ in new:
        adj.append([E]); typ.append('v')
    adj[v].append(E)
    return adj, typ

def canon(adj, typ):
    n = len(adj); deg = [len(a) for a in adj]
    leaves = [v for v in range(n) if deg[v] <= 1]; rem = n; gone = [False] * n
    while rem > 2:
        nxt = []
        for v in leaves:
            gone[v] = True; rem -= 1
            for w in adj[v]:
                if not gone[w]:
                    deg[w] -= 1
                    if deg[w] == 1:
                        nxt.append(w)
        leaves = nxt
    c = [v for v in range(n) if not gone[v]]
    def enc(v, p):
        return typ[v] + '(' + ''.join(sorted(enc(w, v) for w in adj[v] if w != p)) + ')'
    if len(c) == 1:
        return enc(c[0], -1)
    a, b = c
    return min(enc(a, b) + '|' + enc(b, a), enc(b, a) + '|' + enc(a, b))

def enumerate_hypertrees(r, Nmax):
    out = {1: [single(r)]}
    for N in range(2, Nmax + 1):
        seen = {}
        for adj, typ in out[N - 1]:
            for v in range(len(adj)):
                if typ[v] == 'v':
                    A = attach(adj, typ, v, r); c = canon(*A)
                    if c not in seen:
                        seen[c] = A
        out[N] = list(seen.values())
    return out

# ------------------------------------------------------------ branch calculus
def vertex_branch(adj, typ, v, parentE):
    """Pair (X, Y) of the vertex-rooted branch at v away from hyperedge parentE."""
    X, Y = [1], [1]
    for E in adj[v]:
        if E == parentE:
            continue
        XQ, YQ = edge_branch(adj, typ, E, v)
        X = pmul(X, XQ); Y = pmul(Y, YQ)
    return X, Y

def edge_branch(adj, typ, E, parentv):
    ch = [vertex_branch(adj, typ, w, E) for w in adj[E] if w != parentv]
    XQ = [0, 1]
    for _, Yc in ch:
        XQ = pmul(XQ, Yc)
    YQ = [0]
    for i in range(len(ch)):
        t = ch[i][0]
        for j in range(len(ch)):
            if j != i:
                t = pmul(t, ch[j][1])
        YQ = padd(YQ, t)
    return XQ, YQ

def H_of(adj, typ):
    v = next(x for x in range(len(adj)) if typ[x] == 'v')
    X, Y = vertex_branch(adj, typ, v, None)
    return trim(padd(X, [0] + Y))

def H_bruteforce(adj, typ):
    """H by direct enumeration of all vertex subsets (independent of the recursion)."""
    V = [x for x in range(len(adj)) if typ[x] == 'v']
    Es = [set(adj[x]) for x in range(len(adj)) if typ[x] == 'E']
    N = len(Es); coeff = {}
    for bits in range(1 << len(V)):
        M = {V[i] for i in range(len(V)) if bits >> i & 1}
        if all(len(M & E) == 1 for E in Es):
            e = N + 1 - len(M); coeff[e] = coeff.get(e, 0) + 1
    P = [0] * (max(coeff) + 1)
    for e, c in coeff.items():
        P[e] = c
    return trim(P)

def is_mono(P):
    return sum(1 for c in P if c) == 1

def deg(P):
    return max(j for j, c in enumerate(P) if c)

# --------------------------------------------- O(rN) min / max transversal size
def minmax_size(adj, typ):
    def vb(v, pE):          # returns ((min_in, max_in), (min_out, max_out))
        mi, ma, mo, Mo = 1, 1, 0, 0
        for E in adj[v]:
            if E == pE:
                continue
            ch = [vb(w, E) for w in adj[E] if w != v]
            s_out_min = sum(c[1][0] for c in ch); s_out_max = sum(c[1][1] for c in ch)
            mi += s_out_min; ma += s_out_max                              # v selected
            mo += s_out_min + min(c[0][0] - c[1][0] for c in ch)          # v not selected
            Mo += s_out_max + max(c[0][1] - c[1][1] for c in ch)
        return (mi, ma), (mo, Mo)
    v = next(x for x in range(len(adj)) if typ[x] == 'v')
    (mi, ma), (mo, Mo) = vb(v, None)
    return min(mi, mo), max(ma, Mo)

# ------------------------------------------------------ structural conditions
def condition_d_prime(adj, typ):
    """(d'): some hyperedge E0 has all outward branches rigid, gap spread <= 1."""
    for E0 in (x for x in range(len(adj)) if typ[x] == 'E'):
        gaps = []
        for x in adj[E0]:
            X, Y = vertex_branch(adj, typ, x, E0)
            if not (is_mono(X) and is_mono(Y)):
                break
            gaps.append(deg(X) - deg(Y))
        else:
            if max(gaps) - min(gaps) <= 1:
                return True
    return False

def condition_c_prime(adj, typ, sizes_by_choice):
    """(c'): some E0 with |M| = c + 1_F(vertex of M in E0)."""
    for E0, d in sizes_by_choice.items():
        if all(len(s) == 1 for s in d.values()):
            vals = {next(iter(s)) for s in d.values()}
            if max(vals) - min(vals) <= 1:
                return True
    return False

def sizes_by_hyperedge_choice(adj, typ):
    """For each hyperedge E0 and x in E0, the set of |M| over M containing x."""
    res = {}
    for E0 in (x for x in range(len(adj)) if typ[x] == 'E'):
        d = {}
        for x in adj[E0]:
            X, _ = vertex_branch(adj, typ, x, E0)
            Ys = [vertex_branch(adj, typ, y, E0)[1] for y in adj[E0] if y != x]
            poly = X
            for Yp in Ys:
                poly = pmul(poly, Yp)
            N = sum(1 for t in typ if t == 'E')
            # term z * poly; exponent e = N+1-|M|  =>  |M| = N+1-e
            d[x] = {N + 1 - (j + 1) for j, c in enumerate(poly) if c}
        res[E0] = d
    return res

def condition_e(adj, typ):
    """(e): exists E0, F0 subset of E0, |F0|<r, integer beta with
    sum_{E ni v} beta(E) = 1 - [v in F0] for all v.  Solved exactly by tree
    elimination from a root vertex."""
    V = [x for x in range(len(adj)) if typ[x] == 'v']
    root = V[0]
    order = []; par = {root: None}; dq = deque([root])
    while dq:
        u = dq.popleft(); order.append(u)
        for w in adj[u]:
            if w not in par:
                par[w] = u; dq.append(w)
    def solvable(rhs):
        beta = {}
        sigma_below = {u: Fraction(0) for u in V}   # contribution from child hyperedges
        for x in reversed(order):
            if typ[x] == 'E':
                vals = {rhs[w] - sigma_below[w] for w in adj[x] if w != par[x]}
                if len(vals) != 1:
                    return False
                beta[x] = vals.pop()
                sigma_below[par[x]] += beta[x]
        return sigma_below[root] == rhs[root]
    Es = [x for x in range(len(adj)) if typ[x] == 'E']
    r = len(adj[Es[0]])
    for E0 in Es:
        for k in range(r):
            for F0 in itertools.combinations(adj[E0], k):
                rhs = {u: Fraction(1) - (1 if u in F0 else 0) for u in V}
                if solvable(rhs):
                    return True
    return False

def W_b(adj, typ, b):
    V = [x for x in range(len(adj)) if typ[x] == 'v']; S = Fraction(0)
    for s in V:
        dist = {s: 0}; dq = deque([s])
        while dq:
            u = dq.popleft()
            for w in adj[u]:
                if w not in dist:
                    dist[w] = dist[u] + 1; dq.append(w)
        for t in V:
            S += Fraction(-1, b) ** (dist[t] // 2)
    return S

# --------------------------------------------------------- extremal polynomials
def L_poly(r, N):
    b = r - 1; k, s = divmod(N - 1, r)
    P = [0] * (k + 3)
    P[k + 1] += (r - s) * b ** (k * b + s)
    if s:
        P[k + 2] += s * b ** (k * b + s - 1)
    return trim(P)

def U_poly(r, N):
    b = r - 1; P = [0] * (N + 1); P[1] += b ** N; P[N] += 1
    return trim(P)

def sun_with_petals(r, N):
    k, s = divmod(N - 1, r)
    G = single(r)
    for i in range(s):
        G = attach(*G, i, r)
    for _ in range(k):
        G = attach(*G, 0, r); E = len(G[0]) - r
        for u in range(E + 1, E + r):
            G = attach(*G, u, r)
    return G

# ------------------------------- T6: nonuniform incidence forests (Section 7)
import random

def random_forest(rng, n_edges, max_size=4, n_isolated=1):
    """Random hypergraph whose incidence graph is a forest; hyperedge sizes >= 2."""
    edges = []; nv = 0; comps = []
    for _ in range(n_edges):
        size = rng.randint(2, max_size)
        if edges and rng.random() < 0.8:          # grow an existing component
            v = rng.randrange(nv)
            new = list(range(nv, nv + size - 1)); nv += size - 1
            edges.append([v] + new)
        else:                                     # start a new component
            new = list(range(nv, nv + size)); nv += size
            edges.append(new)
    nv += n_isolated
    return nv, edges

def exact_transversals(nv, edges):
    res = []
    for bits in range(1 << nv):
        M = {v for v in range(nv) if bits >> v & 1}
        if all(len(M & set(E)) == 1 for E in edges):
            res.append(M)
    return res

def solve_rational(edges, nv, w):
    """Solve B^T beta = w exactly; return beta (list of Fractions) or None."""
    m = len(edges)
    rows = [[Fraction(1 if v in edges[e] else 0) for e in range(m)] + [Fraction(w[v])] for v in range(nv)]
    piv_cols = []; r = 0
    for c in range(m):
        p = next((i for i in range(r, nv) if rows[i][c] != 0), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(nv):
            if i != r and rows[i][c] != 0:
                f = rows[i][c] / rows[r][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        piv_cols.append(c); r += 1
    if any(all(x == 0 for x in row[:m]) and row[m] != 0 for row in rows):
        return None
    beta = [Fraction(0)] * m
    for i, c in enumerate(piv_cols):
        beta[c] = rows[i][m] / rows[i][c]
    return beta

def row_rank(edges, nv):
    m = len(edges)
    rows = [[Fraction(1 if v in edges[e] else 0) for v in range(nv)] for e in range(m)]
    r = 0
    for c in range(nv):
        p = next((i for i in range(r, m) if rows[i][c] != 0), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(m):
            if i != r and rows[i][c] != 0:
                f = rows[i][c] / rows[r][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r

def certificate_postorder(nv, edges, w):
    """Linear-time construction of the unique integer beta with B^T beta = w
    (Proposition on linear-time certificates); returns None if inconsistent."""
    inc = {v: [] for v in range(nv)}
    for i, E in enumerate(edges):
        for v in E:
            inc[v].append(i)
    beta = [None] * len(edges); seen = set()
    def solve_vertex(v, pE):           # returns sum of beta over child hyperedges of v
        seen.add(v); tot = 0
        for e in inc[v]:
            if e == pE:
                continue
            vals = set()
            for u in edges[e]:
                if u != v:
                    vals.add(w[u] - solve_vertex(u, e))
            if len(vals) != 1:
                raise ValueError
            beta[e] = vals.pop(); tot += beta[e]
        return tot
    try:
        for v in range(nv):
            if v not in seen:
                if solve_vertex(v, None) != w[v]:
                    return None
    except ValueError:
        return None
    return beta

def w2_squared(p, q):
    """Squared 2-Wasserstein distance between two laws on the integers
    (dicts value -> probability), via the monotone quantile coupling."""
    a = sorted(p.items()); b = sorted(q.items())
    i = j = 0; ra = a[0][1]; rb = b[0][1]; tot = Fraction(0)
    while True:
        m = min(ra, rb); tot += m * (a[i][0] - b[j][0]) ** 2
        ra -= m; rb -= m
        if ra == 0:
            i += 1
            if i == len(a):
                break
            ra = a[i][1]
        if rb == 0:
            j += 1
            if j == len(b):
                break
            rb = b[j][1]
    return tot

def weighted_minmax(nv, edges, w):
    """Linear-time recursion of Corollary 7.2 on a nonuniform incidence forest."""
    inc = {v: [] for v in range(nv)}
    for i, E in enumerate(edges):
        for v in E:
            inc[v].append(i)
    seen_v = set(); total_min = total_max = 0
    def vb(v, pE):
        seen_v.add(v)
        mi = ma = w[v]; mo = Mo = 0
        for e in inc[v]:
            if e == pE:
                continue
            ch = [vb(u, e) for u in edges[e] if u != v]
            so_min = sum(c[1][0] for c in ch); so_max = sum(c[1][1] for c in ch)
            mi += so_min; ma += so_max
            mo += so_min + min(c[0][0] - c[1][0] for c in ch)
            Mo += so_max + max(c[0][1] - c[1][1] for c in ch)
        return (mi, ma), (mo, Mo)
    for v in range(nv):
        if v not in seen_v:
            (mi, ma), (mo, Mo) = vb(v, None)
            total_min += min(mi, mo); total_max += max(ma, Mo)
    return total_min, total_max

def run_forests(trials=400, seed=1):
    """Test exactly `trials` eligible random forests (at most 16 vertices)."""
    rng = random.Random(seed)
    tested = generated = vectors = 0
    while tested < trials:
        nv, edges = random_forest(rng, rng.randint(1, 5), max_size=4, n_isolated=rng.randint(0, 2))
        generated += 1
        if nv > 16:
            continue
        tested += 1
        Ms = exact_transversals(nv, edges)
        assert Ms, "exact transversals exist"
        assert row_rank(edges, nv) == len(edges), "T9 full row rank"
        for mode in range(3):
            if mode == 0:     # lattice vector: must give constant sums
                beta = [rng.randint(-3, 3) for _ in edges]
                w = [sum(beta[e] for e in range(len(edges)) if v in edges[e]) for v in range(nv)]
            else:             # random integer weights
                w = [rng.randint(-2, 2) for _ in range(nv)]
            vectors += 1
            sums = {sum(w[v] for v in M) for M in Ms}
            sol = solve_rational(edges, nv, w)
            cert = certificate_postorder(nv, edges, w)
            assert (cert is None) == (sol is None) and (cert is None or cert == sol), "T9 certificate"
            constant = (len(sums) == 1)
            assert constant == (sol is not None), "T6 lattice criterion (real)"
            if sol is not None:
                assert all(x.denominator == 1 for x in sol), "T6 integrality of beta"
                assert sums == {sum(sol)}, "T6 constant equals sum of beta"
            lo, hi = weighted_minmax(nv, edges, w)
            assert (lo, hi) == (min(sums), max(sums)), "T6 weighted min/max recursion"
    return tested, generated, vectors

# ---------------------------------------------------------------------- driver
n_brute = [0]

def run(r, Nmax, structural_upto):
    b = r - 1; HT = enumerate_hypertrees(r, Nmax); rows = []
    for N in range(1, Nmax + 1):
        A0 = r * b ** N; mu = Fraction(N + r - 1, r); a = int(mu); th = mu - a
        k, s = divmod(N - 1, r); L = L_poly(r, N); U = U_poly(r, N)
        n_min = 0
        for G in HT[N]:
            H = H_of(*G)
            assert ev(H, b) == A0 and b * ev(der(H), b) == mu * A0, "T1"
            if N >= 2:
                for F in ([x - y for x, y in itertools.zip_longest(H, L, fillvalue=0)],
                          [x - y for x, y in itertools.zip_longest(U, H, fillvalue=0)]):
                    C = divide_by_square(F, b)
                    assert C is not None and all(c >= 0 and c.denominator == 1 for c in C), "T2"
            if sum(1 for t in G[1] if t == 'v') <= 17:
                assert H_bruteforce(*G) == H, "T10 brute force"
                n_brute[0] += 1
            supp = [j for j, c in enumerate(H) if c]
            cond_a = (H == L); cond_b = (max(supp) - min(supp) <= 1)
            lo, hi = minmax_size(*G); cond_b2 = (hi - lo <= 1)
            assert (lo, hi) == (N + 1 - max(supp), N + 1 - min(supp)), "T11 exact min/max"
            assert cond_a == cond_b == cond_b2, "T3 (a)(b)(b')"
            n_min += cond_a
            if N <= structural_upto:
                sz = sizes_by_hyperedge_choice(*G)
                cond_c = condition_c_prime(*G, sz); cond_d = condition_d_prime(*G)
                cond_e = condition_e(*G); W = W_b(*G, b)
                cond_f = (W == Fraction(s * (r - s), b))
                assert cond_a == cond_c == cond_d == cond_e == cond_f, "T3 (c')-(f)"
                if N >= 2:
                    assert (W == (N - 1) ** 2) == (H == U), "T11 upper Wiener equality"
                var = sum(Fraction(c * b ** j, A0) * (j - mu) ** 2 for j, c in enumerate(H))
                assert var == b * W / r ** 2, "Var = b W_b / r^2"
                tail = sum(Fraction(c * b ** j, A0) for j, c in enumerate(H) if j not in (a, a + 1))
                assert tail <= Fraction(b, 2 * r * r) * (W - Fraction(s * (r - s), b)), "T4"
                law = {j: Fraction(c * b ** j, A0) for j, c in enumerate(H) if c}
                lo2 = {a: 1 - th}
                if th:
                    lo2[a + 1] = th
                assert w2_squared(law, lo2) <= var - th * (1 - th), "T8"
        assert H_of(*sun_with_petals(r, N)) == L, "T5"
        rows.append((N, len(HT[N]), n_min))
    return rows

if __name__ == "__main__":
    import time, platform
    t0 = time.perf_counter()
    for r, Nmax, upto in [(3, 13, 10), (4, 9, 8), (5, 8, 7)]:
        rows = run(r, Nmax, upto)
        print(f"r = {r}: all checks passed (structural conditions for N <= {upto})")
        print("   N  hypertrees  extremal")
        for N, cnt, m in rows:
            print(f"  {N:2d}  {cnt:10d}  {m:8d}")
    # T7: double sun versus petal constructions, r = 3, N = 7 (n = 9)
    HT7 = enumerate_hypertrees(3, 7)[7]
    ext = {canon(*G) for G in HT7 if H_of(*G) == L_poly(3, 7)}
    def petal(G, v):
        G = attach(*G, v, 3); E = len(G[0]) - 3
        for u in range(E + 1, E + 3):
            G = attach(*G, u, 3)
        return G
    sun = petal(single(3), 0)
    built = {canon(*petal(sun, v)) for v in range(len(sun[0])) if sun[1][v] == 'v'}
    D = single(3)
    for v in (0, 1, 2):
        D = attach(*D, v, 3); D = attach(*D, v, 3)
    assert len(ext) == 3 and built <= ext and len(built) == 2
    assert ext - built == {canon(*D)} and H_of(*D) == (0, 0, 0, 48), "T7"
    print("n = 9: three extremal classes; two petal-built, the third is the double sun")
    tested, generated, vectors = run_forests()
    print(f"Nonuniform incidence forests: {tested} eligible forests tested "
          f"({generated} generated, {generated - tested} skipped as too large), "
          f"{vectors} weight vectors; lattice criterion, certificate construction, "
          f"uniqueness and weighted min/max recursion all passed")
    print(f"Brute-force cross-check of the branch recursion: {n_brute[0]} hypertrees")
    print(f"Elapsed time: {time.perf_counter() - t0:.1f} s "
          f"(Python {platform.python_version()})")
