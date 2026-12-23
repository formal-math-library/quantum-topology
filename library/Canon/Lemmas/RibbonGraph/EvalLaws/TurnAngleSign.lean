/-
The sign of the turning angle of the framing of a twisted strand.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.TwistClass

/-!
# The sign of the turning angle

The angle `RibbonGraphB.Diagram.turnAngle d` belongs to the vertical strand of the letter `d` of a
tangle, which runs downwards for `d = true` and upwards for `d = false`.

## Main results

* `RibbonGraphB.Diagram.turnAngle_one_pos_iff`: the full turn is positive exactly when the strand
  is directed downwards.
-/

namespace RibbonGraphB.Diagram

/-- The full turn of the framing of the vertical strand of the letter `d` is positive exactly when
this strand is directed downwards. -/
theorem turnAngle_one_pos_iff (d : Bool) (t : ℝ) :
    0 < turnAngle d 1 ↔ (deriv ((TangleB.strands [d]).arc 0) t).2.2 < 0 := by
  have hd : deriv ((TangleB.strands [d]).arc 0) t = (0, 0, if [d].get 0 then -1 else 1) :=
    TangleB.Curve.deriv_strand _ _ _ t
  rw [turnAngle_one, hd]
  cases d
  · simp [Real.two_pi_pos.not_gt, one_pos.not_gt]
  · simp [Real.pi_pos]

end RibbonGraphB.Diagram
