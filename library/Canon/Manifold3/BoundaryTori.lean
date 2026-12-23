/-
Boundary tori of a 3-manifold with boundary, with a basis of the homology of each.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Boundary tori

A cusped hyperbolic 3-manifold is the interior of a compact 3-manifold with boundary whose
boundary is a union of tori `T₁, …, T_k`, one for each cusp, and Dehn filling along slopes
`p mᵢ + q lᵢ` needs a basis `(mᵢ, lᵢ)` of the first homology of each torus.

* `Manifold3.BoundaryTori M k`: the boundary of the 3-manifold with boundary `M` is the disjoint
  union of `k` tori, each given with a parametrisation by `S¹ × S¹`, whose two coordinate circles
  are its meridian and its longitude.
-/

open scoped Manifold

namespace Manifold3

/-- The boundary tori of a 3-manifold with boundary `M`, with a basis for each: the boundary of
`M` is the disjoint union of the `k` tori `T i = Set.range (torus i)`, for `i < k`, where
`torus i` is an embedding of `S¹ × S¹` into `M`. The circles `u ↦ torus i (u, 1)` and
`u ↦ torus i (1, u)` are the meridian `mᵢ` and the longitude `lᵢ` of `T i`, a basis of its first
homology, and the closed curve `u ↦ torus i (u ^ p, u ^ q)` represents the class `p mᵢ + q lᵢ`;
it is a simple closed curve when `p` and `q` are coprime.

See more: thurston-gt3m-notes p.114 ; purcell-hyperbolic-knot-theory p.203
Convention: a basis (m, l) of the first homology of a boundary torus is given by a parametrisation of the torus by S¹ × S¹, with m the first and l the second coordinate circle; every basis comes from a parametrisation, and the class p m + q l is that of the curve u ↦ (u ^ p, u ^ q). -/
structure BoundaryTori (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    (k : ℕ) where
  /-- The parametrisation of the `i`-th boundary torus by `S¹ × S¹`. -/
  torus : Fin k → Circle × Circle → M
  /-- Each parametrisation is an embedding of the torus `S¹ × S¹`. -/
  isEmbedding : ∀ i, Topology.IsEmbedding (torus i)
  /-- Different tori are disjoint. -/
  disjoint : Pairwise (Function.onFun Disjoint fun i => Set.range (torus i))
  /-- The tori fill the boundary of `M`. -/
  iUnion_range : ⋃ i, Set.range (torus i) = (𝓡∂ 3).boundary M

end Manifold3
