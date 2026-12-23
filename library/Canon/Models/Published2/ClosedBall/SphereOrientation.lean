/-
The standard orientation of the sphere is the one induced from the closed unit ball.
-/
import Canon.Manifold.Models.ClosedBallBoundary

/-!
# The standard orientation of the sphere is induced from the unit ball

The closed unit ball of `ℝⁿ⁺¹` carries the restriction of the standard orientation
`dx₁ ∧ ⋯ ∧ dxₙ₊₁`.  An orientation of the unit sphere is its boundary orientation, outward normal
first, exactly when it is `Manifold.sphereOrientation n`.  The `0`-sphere, the boundary of an
interval, is included.

## Main statement

* `Checks.SphereOrientation.isBoundary_sphereInclusion_iff`
-/

open scoped Manifold
open Module Manifold

namespace Checks.SphereOrientation

/-- The `0`-sphere with its standard orientation is the oriented boundary of the interval
`[-1, 1]`. -/
theorem isBoundary_sphereInclusion_zero :
    (sphereOrientation 0).IsBoundary (ClosedBall.sphereInclusion 0)
      (ClosedBall.orientation (0 + 1)) := by
  refine ⟨(ClosedBall.contMDiff_sphereInclusion 0).of_le (by simp),
    ClosedBall.isEmbedding_sphereInclusion 0, ClosedBall.range_sphereInclusion 0,
    fun x v w _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v w, by simp,
    fun x b c hc _ => ?_⟩
  have hx : ‖(ClosedBall.sphereInclusion 0 x).val‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  rw [ClosedBall.isOutwardPointing_iff_inner_pos hx, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_one] at hc
  rw [basis_orientation_eq_sphereOrientation_iff, ClosedBall.orientation_eq_iff_det_pos,
    Basis.det_apply, Basis.det_apply, Matrix.det_fin_one, Matrix.det_fin_one]
  exact pos_iff_pos_of_mul_pos hc

/-- The orientation induced on the unit sphere `Sⁿ` from the closed unit ball of `ℝⁿ⁺¹`, oriented
by the standard orientation of `ℝⁿ⁺¹`, is `Manifold.sphereOrientation n`: this is the only
orientation with which the sphere is the oriented boundary of the ball. -/
theorem isBoundary_sphereInclusion_iff (n : ℕ)
    (o : Manifold.Orientation (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    o.IsBoundary (ClosedBall.sphereInclusion n) (ClosedBall.orientation (n + 1)) ↔
      o = sphereOrientation n := by
  have h : (sphereOrientation n).IsBoundary (ClosedBall.sphereInclusion n)
      (ClosedBall.orientation (n + 1)) := by
    rcases n with _ | n
    · exact isBoundary_sphereInclusion_zero
    · exact ClosedBall.isBoundary_sphereInclusion (n + 1)
  refine ⟨fun ho => ?_, fun ho => ho ▸ h⟩
  have key := fun x => Manifold.Orientation.IsBoundary.toFun_eq ho h x
  cases o
  simp only [sphereOrientation] at key ⊢
  congr
  exact funext key

end Checks.SphereOrientation
