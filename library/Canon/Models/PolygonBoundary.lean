import Canon.Lemmas.Surface.PolygonAngle

/-!
# Points of the boundary circle of the unit disc by their fraction of a full turn

Polygon models of closed surfaces glue the closed unit disc along its boundary circle.  Their
boundary points are written here as `turnPoint t`, the point `exp (2 π i t)` at the fraction `t`
of a full turn, with the rules that evaluate its norm and its principal argument.
-/

namespace PolygonBoundary

open Real

/-- The point of the unit circle at the fraction `t` of a full turn, counted from `1` in the
positive sense, as a point of the closed unit disc: `exp (2 π i t)`. -/
noncomputable def turnPoint (t : ℝ) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨Circle.exp (2 * π * t), Surface.circleExp_mem_closedBall _⟩

/-- The complex number under `turnPoint t` is `exp (2 π i t)`. -/
theorem coe_turnPoint (t : ℝ) : (turnPoint t : ℂ) = Circle.exp (2 * π * t) := rfl

/-- The point `turnPoint t` lies on the unit circle. -/
@[simp]
theorem norm_turnPoint (t : ℝ) : ‖(turnPoint t : ℂ)‖ = 1 := Circle.norm_coe _

/-- The principal argument of `turnPoint t` through the fractional part. -/
theorem arg_turnPoint (t : ℝ) :
    Complex.arg (turnPoint t : ℂ) = 2 * (1 / 2 - Int.fract (1 / 2 - t)) * π :=
  Surface.arg_circleExp_two_pi_mul t

/-- The principal argument of `turnPoint t` as a multiple of `π`, divided by a multiple of `π`:
the factor `π` cancels. -/
@[simp]
theorem arg_turnPoint_div_mul_pi (t b : ℝ) :
    Complex.arg (turnPoint t : ℂ) / (b * π) = 2 * (1 / 2 - Int.fract (1 / 2 - t)) / b := by
  rw [arg_turnPoint, mul_div_mul_right _ _ Real.pi_ne_zero]

/-- Two fractions of a full turn give the same point of the circle iff they differ by a whole
number of turns. -/
@[simp]
theorem coe_turnPoint_eq_iff (s t : ℝ) :
    (turnPoint s : ℂ) = turnPoint t ↔ Int.fract s = Int.fract t := by
  have hpi := Real.pi_pos
  rw [coe_turnPoint, coe_turnPoint, Circle.coe_inj, Circle.exp_eq_exp, Int.fract_eq_fract]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h : 2 * π * (s - t - m) = 0 := by linarith
    rcases mul_eq_zero.1 h with h0 | h0
    · exact absurd h0 (by positivity)
    · linarith
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [show s = t + m by linarith]; ring⟩

end PolygonBoundary
