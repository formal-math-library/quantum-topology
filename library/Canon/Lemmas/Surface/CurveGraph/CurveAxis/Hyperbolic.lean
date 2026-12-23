/-
Commuting hyperbolic matrices of the modular group and the crossing of their axes.
-/
import Canon.Lemmas.Surface.CurveGraph.AxisForm

/-!
# Hyperbolic matrices with one axis

A matrix `l` commuting with a hyperbolic matrix `k` of `SL(2, ℤ)` is `1`, `-1` or hyperbolic; the
two then have one axis, which does not cross itself.

* `Surface.hyperbolic_of_commute`.
* `Surface.not_axesCross_of_commute`.
-/

open scoped MatrixGroups

namespace Surface

variable {k l m γ δ : SL(2, ℤ)}

/-- The determinant of a matrix in the special linear group, in entries. -/
theorem det_entries (k : SL(2, ℤ)) : k 0 0 * k 1 1 - k 0 1 * k 1 0 = 1 := by
  rw [← Matrix.det_fin_two]
  exact k.det_coe

/-- The forms of commuting matrices are proportional. -/
theorem entries_of_commute (h : Commute k l) :
    k 0 1 * l 1 0 = l 0 1 * k 1 0 ∧
      k 1 0 * (l 0 0 - l 1 1) = l 1 0 * (k 0 0 - k 1 1) := by
  have e₁ := axisForm_of_commute h (0, 1)
  have e₂ := axisForm_of_commute h (1, 1)
  simp only [axisForm_eq] at e₁ e₂
  constructor <;> linarith

/-- A matrix that commutes with a hyperbolic one is `1`, `-1` or hyperbolic. -/
theorem hyperbolic_of_commute (hk : 2 < |k 0 0 + k 1 1|) (h : Commute k l)
    (hl : l ≠ 1 ∧ l ≠ -1) : 2 < |l 0 0 + l 1 1| := by
  obtain ⟨e1, e2⟩ := entries_of_commute h
  have hc := (offDiag_ne_zero hk).1
  have hl0 : l 1 0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, eq_comm, mul_eq_zero, or_iff_left hc] at e1
    rw [h0, zero_mul, mul_eq_zero, or_iff_right hc, sub_eq_zero] at e2
    have hdet := det_entries l
    rw [h0, mul_zero, sub_zero, ← e2] at hdet
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with a | a
    · refine hl.1 ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [e1, h0, ← e2, a]
    · refine hl.2 ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [e1, h0, ← e2, a]
  have key : k 1 0 ^ 2 * ((l 0 0 + l 1 1) ^ 2 - 4) =
      l 1 0 ^ 2 * ((k 0 0 + k 1 1) ^ 2 - 4) := by
    linear_combination (k 1 0 * (l 0 0 - l 1 1) + l 1 0 * (k 0 0 - k 1 1)) * e2 -
      4 * (k 1 0 * l 1 0) * e1 + 4 * k 1 0 ^ 2 * det_entries l - 4 * l 1 0 ^ 2 * det_entries k
  have hk2 : 0 < (k 0 0 + k 1 1) ^ 2 - 4 := by
    nlinarith [abs_mul_abs_self (k 0 0 + k 1 1)]
  have hpos : 0 < (l 0 0 + l 1 1) ^ 2 - 4 := by
    nlinarith [mul_pos (sq_pos_of_ne_zero hl0) hk2, sq_pos_of_ne_zero hc]
  nlinarith [abs_mul_abs_self (l 0 0 + l 1 1), abs_nonneg (l 0 0 + l 1 1)]

/-- One axis does not cross itself. -/
theorem not_axesCross_of_commute (hk : 2 < |k 0 0 + k 1 1|) (h : Commute k l) :
    ¬ AxesCross k l := by
  intro hx
  have h0 : axisResultant k k = 0 := by
    unfold axisResultant
    ring
  by_cases hl : l ≠ 1 ∧ l ≠ -1
  · have := (axesCross_congr_left (hyperbolic_of_commute hk h hl) hk h.symm k).1 hx.symm
    rw [AxesCross, h0] at this
    exact lt_irrefl _ this
  · rw [not_and_or, not_not, not_not] at hl
    rcases hl with rfl | rfl <;> simp [AxesCross, axisResultant] at hx

end Surface
