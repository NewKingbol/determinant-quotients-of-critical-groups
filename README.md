# Determinant quotients of critical groups and moments on Cayley graphs

**New Kingbol**

[Read the preprint (PDF)](paper/determinant-quotients-of-critical-groups.pdf) · [LaTeX source](paper/determinant-quotients-of-critical-groups.tex) · [Lean proofs](lean/MomentMinor.lean) · [Citation metadata](CITATION.cff)

## The determinant quotient

Given a faithful complex representation $V$ of a finite group $G$ with trivial determinant, when does the determinant identify its critical group $K(V)$ with the group $B$ of linear characters of $G$? This is [Question 6.11 of Benkart, Klivans and Reiner](https://arxiv.org/pdf/1601.06849v2#page=26).

Theorem 1 gives a necessary condition with a quantitative bound. Let $\mathcal D$ be the kernel of the determinant and let $\epsilon=2$ if the Sylow $2$-subgroup of $B$ is $C_2\times C_2$, with $\epsilon=1$ otherwise. Then

$$
\frac{|B|}{\epsilon\exp B}\mid |\mathcal D|.
$$

An isomorphism forces the abelianization of $G$ to be cyclic or a product of $C_2\times C_2$ with a cyclic group of odd order. The natural representation of the quaternion group $Q_8$ realizes the exception. The classification for general $G$ with these abelianizations remains open in the paper.

The proof compares the action of linear characters on one determinant fibre with their action on irreducible characters. Lemma 3 extracts a quadratic coefficient on the free orbits. Proposition 10 gives another kernel bound using cyclic restrictions. For a group of prime exponent $p$ with abelianization of rank $r\ge1$, it gives

$$
p^{r(r+1)/2-1}\mid |\mathcal D|.
$$

## First moments on Cayley graphs

For a connected undirected Cayley multigraph on a finite abelian group $A$, let $C$ be the quotient of $A$ by the sum of the jumps, counted with multiplicities. Order the invariant factors of $C$ and the critical group by $d_{i+1}\mid d_i$ and $k_{i+1}\mid k_i$, respectively, padding with ones.

- Theorem 7 gives $d_i d_{i+1}\mid k_i$ for all $i$. It also gives a product divisibility for several translation-invariant relations.
- Theorem 9 bounds the dimension of the moment image of the $p$-torsion by the number of relations. A single relation permits a section only over a cyclic subgroup.
- The minimum number of balanced relations permitting a section over $A$ equals the least number of generators of $A$. The construction uses connected undirected Cayley multigraphs.

See also [Splitting the first moment map on critical groups of odd circulant graphs](https://github.com/NewKingbol/critical-groups-of-odd-circulants).

## Lean formalization

The Lean file proves the following steps.

- `orbit_coefficient` proves the weighted cancellation in Lemma 3 under its coefficient and dimension hypotheses.
- `minor_dvd`, `minor_zero`, `regular_C`, `regular_mod_C` and `period_minor_zero` prove the regularity and elimination statements in Section 11 over commutative rings.
- `mixed_orders` proves the determinant cancellation for two columns with different annihilators in Section 12.

The representation-theoretic inputs, the general exterior-product argument and the main theorems have written proofs in the preprint. The project pins Lean 4.37.1 and Mathlib. With [Elan](https://github.com/leanprover/elan) installed, run the following commands from the repository root.

```sh
lake exe cache get
lake env lean -DwarningAsError=true lean/MomentMinor.lean
```

The final `#print axioms` commands report dependencies for all seven lemmas.

## Build the paper

The source includes the figure and bibliography. With [Tectonic](https://tectonic-typesetting.github.io/) installed, run

```sh
mkdir -p build
tectonic --outdir build paper/determinant-quotients-of-critical-groups.tex
```

## Citation

New Kingbol. *Determinant quotients of critical groups and moments on Cayley graphs*. Preprint, 2026.

## AI assistance

OpenAI Codex (model `gpt-6.3-astra`) assisted with the proofs, the manuscript and the Lean formalization.
