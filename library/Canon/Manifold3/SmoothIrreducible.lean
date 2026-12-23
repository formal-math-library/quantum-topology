/-
Smoothly embedded spheres and irreducibility in the smooth sense.
-/
import Canon.Manifold3.SmoothHandlebody
import Canon.Manifold3.WeakReducibility

/-!
# Smooth spheres and smooth irreducibility

In a smooth three-manifold irreducibility is usually asked of smoothly embedded spheres and
balls.  The topological notion, with bicollared spheres and embedded balls, is
`Manifold3.IsIrreducible`.

## Main definitions

* `Manifold3.IsSmoothlyEmbeddedSphere S`: `S` is a smoothly embedded 2-sphere.
* `Manifold3.IsSmoothlyIrreducible M`: every smoothly embedded 2-sphere of `M` is the boundary of
  a smoothly embedded closed 3-ball.
-/

open Metric
open scoped Manifold ContDiff

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The subset `S` of the smooth three-manifold `M` is a smoothly embedded 2-sphere: a smooth
surface in `M` homeomorphic to the unit sphere of `ℝ³`.

See more: standard textbooks
Convention: diffeomorphism with the round sphere is weakened to homeomorphism, which for surfaces is the same. -/
def IsSmoothlyEmbeddedSphere (S : Set M) : Prop :=
  IsSmoothSurface S ∧ Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The smooth three-manifold `M` without boundary is irreducible in the smooth sense: every
smoothly embedded 2-sphere in `M` is the boundary of a smoothly embedded closed 3-ball, the
latter being a smooth handlebody of genus `0` and its boundary the frontier.

See more: afw-3-manifold-groups p.7
Convention: smooth category, manifolds without boundary; neither connectedness nor compactness is asked. -/
def IsSmoothlyIrreducible (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] : Prop :=
  ∀ S : Set M, IsSmoothlyEmbeddedSphere S → ∃ B : Set M, IsSmoothHandlebody 0 B ∧ frontier B = S

end Manifold3
