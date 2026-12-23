/-
The product of the circle and a sphere, charted over a product of half-spaces.
-/
import Canon.Manifold.ModelChangeEuclidean
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Sphere
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The product of the circle and a sphere over a product of half-spaces

The product `S¹ × S^(m + 1)` is a compact oriented manifold without boundary of dimension
`m + 2`.  Here it is charted over `[0, ∞) × ([0, ∞) × ℝ^m)`, Mathlib's model
`(𝓡∂ 1).prod (𝓡∂ (m + 1))`, through `Manifold.OverHalfSpace`, so that it can stand beside
manifolds with corners over this model.

## Main definitions

* `Manifold.CircleTimesSphere m`: the product of the circle and the sphere of dimension `m + 1`.
* `Manifold.CircleTimesSphere.orientation m`: its product orientation.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The product of the circle and the sphere of dimension `m + 1`, both unit spheres of
Euclidean spaces: a compact manifold without boundary of dimension `m + 2`, charted over
`[0, ∞) × ([0, ∞) × ℝ^m)` through `Manifold.OverHalfSpace`. -/
abbrev CircleTimesSphere (m : ℕ) : Type :=
  OverHalfSpace (0 + 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1 + 1))) 1) ×
    OverHalfSpace (m + 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1)

namespace CircleTimesSphere

/-- The product of the circle and a sphere has a point. -/
instance instNonempty (m : ℕ) : Nonempty (CircleTimesSphere m) :=
  ⟨((⟨EuclideanSpace.single 0 1, by simp⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1 + 1))) 1),
    (⟨EuclideanSpace.single 0 1, by simp⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1))⟩

/-- The product of the standard orientations of the circle and of the sphere. -/
def orientation (m : ℕ) : Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (CircleTimesSphere m) :=
  (OverHalfSpace.orientation (0 + 1) (sphereOrientation (0 + 1))).prod
    (OverHalfSpace.orientation (m + 1) (sphereOrientation (m + 1)))

end CircleTimesSphere

end Manifold
