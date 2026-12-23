import Canon.Lemmas.EulerStructure.ToralBoundary
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.GeometricDecomposition.Proofs.Reduction

/-!
# Three-manifolds bounded by tori

The reduction of geometric decompositions to pieces asks that every component of the boundary be
homeomorphic to the torus, `HasToralBoundary`.  For smooth three-manifolds this is the official
`SmoothEulerStructure.HasTorusBoundary`, which asks for embeddings of the torus that are
continuously differentiable immersions.

## Main results

* `Published3.Links.hasToralBoundary_iff_hasTorusBoundary`.
-/

open scoped Manifold ContDiff

namespace Published3.Links

/-- **Three-manifolds bounded by tori.**  Every component of the boundary of a smooth three-manifold
is homeomorphic to the torus exactly when every component is the image of a continuously
differentiable embedding of the torus. -/
theorem hasToralBoundary_iff_hasTorusBoundary {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] :
    Manifold3.GeometricDecompositionReduction.HasToralBoundary M ↔
      SmoothEulerStructure.HasTorusBoundary (𝓡∂ 3) M := by
  rw [Manifold3.GeometricDecompositionReduction.HasToralBoundary,
    TopManifold.boundary_eq_modelBoundary, hasTorusBoundary_iff_forall_nonempty_homeomorph]

end Published3.Links
