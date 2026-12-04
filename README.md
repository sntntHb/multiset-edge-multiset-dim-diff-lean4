# Realizing Every Integer as $\mathrm{mdim}(G) - \mathrm{medim}(G)$ (`FORM-20436`)

[![Verify Lean 4](https://github.com/sntntHb/multiset-edge-multiset-dim-diff-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/multiset-edge-multiset-dim-diff-lean4/actions/workflows/verify.yml)
[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

This repository resolves the Section 6.4 open problem from Mohammad Farhan, Sandi Klavžar, Dorota Kuziak, and Ismael G. Yero, *Multiset resolvability parameters in graphs: A survey with new results and open problems* ([arXiv:2607.10311](https://arxiv.org/abs/2607.10311), lines 1668–1670):

> **Problem:** Show that for any integer $k$, there is graph $G$ for which $\mathrm{mdim}(G) - \mathrm{medim}(G) = k$.

Here $\mathrm{mdim}(G)$ (denoted $\mathrm{dim}_m(G)$ in display) is the vertex multiset dimension and $\mathrm{medim}(G)$ is the edge multiset dimension.

---

## Construction Summary

1. **Zero difference ($k = 0$):** On $P_3$, every resolving set is nonempty and $\{0\}$ both vertex-resolves and edge-resolves $P_3$, giving $\mathrm{mdim}(P_3) = 1$, $\mathrm{medim}(P_3) = 1$, and difference $0$.
2. **Universal gadget-chain principle:** For any finite connected rooted gadget $(H, r)$ and $m = m_1 + 1 \ge 1$, the graph $\mathrm{ChainGraph}(H, r, m_1)$ attaches twin leaves $z_1, z_2$ to endpoint $p_0$ of a spine $p_0 \dots p_{20m_1 + 10}$ and identifies $m$ copies of $H \setminus \{r\}$ at $p_{10 + 20i}$. Twin leaves force at least one beacon in $\{z_1, z_2\}$, and every copy $i$ forces local rooted-collision-free beacons ($c_v$ for vertices, $c_e$ for edges), giving general lower bounds $1 + m \cdot c_v$ and $1 + m \cdot c_e$.
3. **Positive family ($k = m \ge 1$):** Using the 10-vertex, 11-edge gadget `HPos` (root $2$), we prove $c_v = 3$, $c_e = 2$, and exact resolving sets via `bPos = [0, 3, 8]` and `aPos = [0, 8]`, yielding $\mathrm{mdim}(G^+_m) = 3m+1$ and $\mathrm{medim}(G^+_m) = 2m+1$ (difference $+m$).
4. **Negative family ($k = -m \le -1$):** Using the 9-vertex, 11-edge gadget `HNeg` (root $5$), we prove $c_v = 2$, $c_e = 3$, and exact resolving sets via `bNeg = [4, 0]` and `aNeg = [0, 2, 7]`, yielding $\mathrm{mdim}(G^-_m) = 2m+1$ and $\mathrm{medim}(G^-_m) = 3m+1$ (difference $-m$).

---

## Repository Contents

| File | Purpose |
| :--- | :--- |
| [MultisetDiff.lean](MultisetDiff.lean) | Standalone pure Lean 4 (`v4.36.0`) formalization (5,073 lines, zero external imports) |
| [verify_all.py](verify_all.py) | Independent BFS distance, collision, family verification, and hygiene suite (Python stdlib only) |
| [paper/multiset_edge_multiset_diff.tex](paper/multiset_edge_multiset_diff.tex) | Self-contained mathematical writeup |
| [lean-toolchain](lean-toolchain) | Pins `leanprover/lean4:v4.36.0` |
| [CITATION.cff](CITATION.cff), [.zenodo.json](.zenodo.json), [LICENSE](LICENSE) | Citation, Zenodo metadata, and MIT license |

---

## Lean 4 Formalization (`MultisetDiff.lean`)

The theorem `MultisetDiff.main_mdim_sub_medim` proves the existence of $(V, G, hc, a, b)$ realizing every `k : Int` unconditionally in pure Lean 4 (`v4.36.0`, zero external imports, zero custom axioms):

```lean
theorem main_mdim_sub_medim (k : Int) :
    ∃ (V : Type) (G : SimpleGraph V) (hc : Connected G) (a b : Nat),
      HasMdim G hc a ∧ HasMedim G hc b ∧ (a : Int) - (b : Int) = k
```

Exact `#print axioms` output (exit code `0`):

```text
'MultisetDiff.main_mdim_sub_medim' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Reproducing the Checks

```bash
# 1. Verify the standalone Lean 4.36.0 formalization
elan run leanprover/lean4:v4.36.0 lean MultisetDiff.lean

# 2. Run the independent Python verification suite (stdlib only)
python verify_all.py
```
