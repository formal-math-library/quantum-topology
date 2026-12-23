/-
The projection of the oriented frame bundle of the circle.
-/
import Canon.Lemmas.Manifold.CircleSpinCount
import Canon.Lemmas.Manifold.PuncturedTangentProduct

/-!
# The projection of the oriented frame bundle of the circle

The projection of the oriented frame bundle of the unit circle `S¹` of the plane onto the circle
is a homotopy equivalence, with the loop of positive unit tangent vectors as a homotopy inverse.
So it induces a bijection of fundamental groups.

## Main statements

* `Manifold.circleFrameProjHomotopyEquiv`: the projection as a homotopy equivalence.
* `Manifold.bijective_map_proj_circle`: the induced map of fundamental groups is bijective.
-/

open scoped Manifold

noncomputable section

namespace Manifold

/-- The projection of the oriented frame bundle of the circle onto the circle is a homotopy
equivalence: the loop of positive unit tangent vectors is a homotopy inverse. -/
def circleFrameProjHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (OrientedFrameBundle (sphereOrientation 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) where
  toFun := OrientedFrameBundle.proj
  invFun := circleTangentLoop.comp circleOfPoint
  left_inv := circleFrameHomotopyEquiv.left_inv
  right_inv := by
    have h : OrientedFrameBundle.proj.comp (circleTangentLoop.comp circleOfPoint) =
        ContinuousMap.id (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      ext1 x
      exact (circleTangentLoop_proj (circleOfPoint x)).trans (circlePoint_circleOfPoint x)
    rw [h]

/-- The projection of the oriented frame bundle of the circle induces a bijection of fundamental
groups. -/
theorem bijective_map_proj_circle (p₀ : OrientedFrameBundle (sphereOrientation 1)) :
    Function.Bijective (FundamentalGroup.map
      (OrientedFrameBundle.proj (o := sphereOrientation 1)) p₀) :=
  FundamentalGroup.map_bijective_of_homotopyEquiv circleFrameProjHomotopyEquiv p₀

end Manifold
