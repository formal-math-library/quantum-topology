/-
The two trefoils in the ball of twist spinning.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.Curve
import Canon.SurfaceKnot.TwistSpin

/-!
# The knotted trefoil arcs in the ball

The long trefoil moved to the ball about `twistCentre`, and its reflection in the plane `y = 0`.

## Main definitions

* `SurfaceKnot.TwistSpun.ballArc`: the arc for a sign, `1` or `-1`.
-/

noncomputable section

open Real Set

namespace SurfaceKnot.TwistSpun

/-- The trefoil arc in the ball about `twistCentre`, with the second coordinate times `σ`. -/
def ballArc (σ v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  twistCentre + !₂[trefoilArc v 0, σ * trefoilArc v 1, trefoilArc v 2]

theorem ballArc_one (v : ℝ) : ballArc 1 v = twistCentre + trefoilArc v := by
  rw [ballArc]
  congr 1
  ext i
  fin_cases i <;> simp

theorem ballArc_mem_ball {σ v : ℝ} (hσ : σ ^ 2 = 1) (hv : |v| < 1) :
    ballArc σ v ∈ Metric.ball twistCentre 1 := by
  rw [Metric.mem_ball, dist_eq_norm, ballArc, add_sub_cancel_left]
  refine lt_of_eq_of_lt ?_ (norm_trefoilArc_lt hv)
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, mul_pow, hσ]

end SurfaceKnot.TwistSpun
