/-
A criterion for a 3-manifold to be sufficiently large.
-/
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Manifold.Orientation
import Canon.Manifold3.Haken
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Sufficiently large 3-manifolds from boundary or first cohomology

A compact, connected, oriented, irreducible 3-manifold other than the 3-ball is sufficiently
large as soon as its boundary is nonempty or its first integral cohomology is nonzero, and the
first of these two conditions implies the second.

A 3-manifold, possibly with boundary, is a Hausdorff second countable space with a smooth
structure modelled on the closed half-space `EuclideanHalfSpace 3`; its boundary is
`(𝓡∂ 3).boundary M`.  The 3-ball is the closed unit ball of `ℝ³`.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- Let `M` be a compact, connected, oriented, irreducible 3-manifold, possibly with boundary,
which is not homeomorphic to the closed 3-ball, and let `H¹(M)` be its first singular cohomology
group with integer coefficients.

1. If the boundary of `M` is nonempty, then `H¹(M) ≠ 0`.
2. If the boundary of `M` is nonempty or `H¹(M) ≠ 0`, then `M` is sufficiently large.

Catalogue: qt-prop-criterion-for-being-sufficiently-large-via-boundary-or-cohom
Convention: a 3-manifold is a Hausdorff, second countable space with a smooth structure modelled on the closed half-space of `ℝ³`; `H¹(M) ≠ 0` is nontriviality of the group; `Manifold3.IsIncompressible` excludes 2-spheres, projective planes and discs parallel into the boundary.
First proved or stated (we believe): Standard. -/
theorem isSufficientlyLarge_of_boundary_nonempty_or_cohomology_ne_zero
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (hM : IsIrreducible M)
    (hball : ¬ Nonempty (M ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    (((𝓡∂ 3).boundary M).Nonempty →
        Nontrivial (AlgebraicTopology.singularCohomologyB ℤ M ℤ 1)) ∧
      (((𝓡∂ 3).boundary M).Nonempty ∨
          Nontrivial (AlgebraicTopology.singularCohomologyB ℤ M ℤ 1) →
        IsSufficientlyLarge M) := sorry

end Manifold3
