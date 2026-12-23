import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Parameters of the circle with a given sine

For `0 < a < 1` the four parameters in a period at which the sine is `±a` lie one in each quarter.
-/

noncomputable section

open Real Set

namespace Canon.DoubledCircle

/-- The parameter in the first quarter with the given sine. -/
def timeOfSin (a : ℝ) : ℝ := arcsin a / (2 * π)

lemma timeOfSin_mem {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : timeOfSin a ∈ Ioo (0 : ℝ) (1 / 4) := by
  have h2 : arcsin a < π / 2 := arcsin_lt_pi_div_two.2 h1
  refine ⟨div_pos (arcsin_pos.2 h0) (by positivity), ?_⟩
  rw [timeOfSin, div_lt_iff₀ (by positivity)]
  linarith

lemma timeOfSin_lt {a b : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    timeOfSin a < timeOfSin b :=
  div_lt_div_of_pos_right
    (strictMonoOn_arcsin ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ hab) (by positivity)

lemma trig_timeOfSin {a : ℝ} (h0 : -1 ≤ a) (h1 : a ≤ 1) :
    (sin (2 * π * timeOfSin a) = a ∧ cos (2 * π * timeOfSin a) = √(1 - a ^ 2)) ∧
      (sin (2 * π * (1 / 2 - timeOfSin a)) = a ∧
        cos (2 * π * (1 / 2 - timeOfSin a)) = -√(1 - a ^ 2)) ∧
      (sin (2 * π * (1 / 2 + timeOfSin a)) = -a ∧
        cos (2 * π * (1 / 2 + timeOfSin a)) = -√(1 - a ^ 2)) ∧
      (sin (2 * π * (1 - timeOfSin a)) = -a ∧
        cos (2 * π * (1 - timeOfSin a)) = √(1 - a ^ 2)) := by
  have h : 2 * π * timeOfSin a = arcsin a := by rw [timeOfSin]; field_simp
  simp only [mul_sub, mul_add, h, show 2 * π * (1 / 2) = π by ring, mul_one, sin_pi_sub,
    cos_pi_sub, add_comm π, sin_add_pi, cos_add_pi, sin_two_pi_sub, cos_two_pi_sub,
    sin_arcsin h0 h1, cos_arcsin, and_self]

end Canon.DoubledCircle
