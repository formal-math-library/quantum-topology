/-
The turn of a point of the circle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The turn of a point of the circle

The turn of a point `z` of the circle is the number `x` with `-1/2 < x ≤ 1/2` of which `z` is
`exp (2πi x)`.

## Main definitions

* `ComparisonTheorems.Walker.turn z`: the turn of the point `z`.
-/

open Real

noncomputable section

namespace ComparisonTheorems.Walker

/-- The turn of a point `z` of the circle: the number `x` in `(-1/2, 1/2]` with
`z = exp (2πi x)`. -/
def turn (z : Circle) : ℝ :=
  Complex.arg z / (2 * π)

/-- A turn exceeds `-1 / 2`. -/
theorem neg_half_lt_turn (z : Circle) : -(1 / 2) < turn z := by
  rw [turn, lt_div_iff₀ two_pi_pos]
  linarith [Complex.neg_pi_lt_arg z]

/-- A turn is at most `1 / 2`. -/
theorem turn_le_half (z : Circle) : turn z ≤ 1 / 2 := by
  rw [turn, div_le_iff₀ two_pi_pos]
  linarith [Complex.arg_le_pi z]

/-- A point is recovered from its turn. -/
@[simp]
theorem exp_turn (z : Circle) : Circle.exp (2 * π * turn z) = z := by
  rw [turn, mul_div_cancel₀ _ two_pi_pos.ne', Circle.exp_arg]

/-- The turn of a point given by a number in the right interval is that number. -/
theorem turn_exp {x : ℝ} (h₁ : -(1 / 2) < x) (h₂ : x ≤ 1 / 2) :
    turn (Circle.exp (2 * π * x)) = x := by
  rw [turn, Circle.arg_exp (by nlinarith [pi_pos]) (by nlinarith [pi_pos]),
    mul_div_cancel_left₀ _ two_pi_pos.ne']

/-- Points with the same turn are equal. -/
theorem turn_injective : Function.Injective turn := fun z w h => by
  rw [← exp_turn z, h, exp_turn]

/-- Half a turn leads to the point opposite to `1`. -/
theorem exp_pi : Circle.exp π = -1 := by
  ext
  simp [Circle.coe_exp]

/-- The point opposite to `1` has turn `1 / 2`. -/
@[simp]
theorem turn_neg_one : turn (-1) = 1 / 2 := by
  rw [← exp_pi, show π = 2 * π * (1 / 2) by ring, turn_exp (by norm_num) le_rfl]

/-- The turn of the inverse is the opposite one, except at `-1`. -/
theorem turn_inv {z : Circle} (hz : z ≠ -1) : turn z⁻¹ = -turn z := by
  have h : turn z ≠ 1 / 2 := fun h => hz (turn_injective (h.trans turn_neg_one.symm))
  conv_lhs => rw [← exp_turn z, ← Circle.exp_neg, ← mul_neg]
  exact turn_exp (by linarith [(turn_le_half z).lt_of_ne h]) (by linarith [neg_half_lt_turn z])

/-- Inverse points have turns with the same square. -/
theorem turn_inv_sq (z : Circle) : turn z⁻¹ ^ 2 = turn z ^ 2 := by
  rcases eq_or_ne z (-1) with rfl | h
  · rw [inv_neg, inv_one]
  · rw [turn_inv h, neg_sq]

/-- The turns of opposite points differ by one half. -/
theorem turn_neg (z : Circle) :
    turn (-z) = if 0 < turn z then turn z - 1 / 2 else turn z + 1 / 2 := by
  have h1 := neg_half_lt_turn z
  have h2 := turn_le_half z
  have h3 : -z = Circle.exp (2 * π * (turn z + 1 / 2)) := by
    rw [mul_add, Circle.exp_add, exp_turn, mul_one_div, mul_div_cancel_left₀ _ two_ne_zero, exp_pi,
      mul_neg_one]
  split_ifs with h
  · rw [h3, ← Circle.exp_sub_two_pi, ← turn_exp (x := turn z - 1 / 2) (by linarith) (by linarith)]
    congr 2
    ring
  · rw [h3, turn_exp (by linarith) (by linarith)]

end ComparisonTheorems.Walker

end
