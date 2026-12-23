/-
The Ohtsuki filtration of the free abelian group on the set of integral homology spheres, after
Habiro, A unified Witten–Reshetikhin–Turaev invariant for integral homology spheres, §1.1.

Main declaration: `Manifold3.ohtsukiFiltration`.
-/
import Canon.Manifold3.FiniteType

namespace Manifold3

/-- The Ohtsuki filtration: `ohtsukiFiltration k` is the subgroup `F_k` of the free abelian
group `ℤℳ` on the set `ℳ` of integral homology spheres that is spanned by the elements

`[M; L₁, …, L_k] = ∑_{L' ⊆ L} (-1) ^ |L'| M_{L'}`,

where `M` is an integral homology sphere, `L = L₁ ∪ … ∪ L_k` is a link with `k` components in `M`
which is algebraically split, its components having framings `1` or `-1`, the sum is over all
sublinks `L'` of `L`, the empty one included, `|L'|` is the number of components of `L'`, and
`M_{L'}` is the homology sphere obtained from `M` by surgery along `L'`.

The subgroups `F_0`, `F_1`, `F_2`, … are the terms of the filtration, and `F_0` is all of `ℤℳ`.
This is the filtration `Manifold3.asFiltration` by algebraically split links, taken with integer
coefficients.

See more: habiro-unified-wrt p.60
Convention: homology spheres are oriented and are taken up to orientation-preserving diffeomorphism; a framed link is a link with a tube, and the source's bracket of `M` and `L₁, …, L_k` is the relation `Manifold3.IsLinkBracket`, as surgery is a relation between oriented manifolds.
-/
noncomputable def ohtsukiFiltration (k : ℕ) : Submodule ℤ (HomologySphereClass →₀ ℤ) :=
  asFiltration ℤ k

end Manifold3
