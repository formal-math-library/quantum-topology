/-
The real ends of an axis and the coordinate of the boundary circle in which they are 0 and ∞.
-/
import Canon.Lemmas.Surface.CurveGraph.AxisForm
import Mathlib.Analysis.Real.Sqrt

/-!
# The coordinate of an axis

The ends of the axis of a hyperbolic matrix `γ` are the irrational roots `axisHi γ` and
`axisLo γ` of its form. The quotient of the two linear factors of the form is a coordinate on the
cusps which preserves their cyclic order and is multiplied by a constant under `γ`. In this
coordinate the side of the axis is the sign, and the axis of `δ` crosses the axis of `γ` exactly
when the form of `δ` takes values of different signs at the two ends.

* `Surface.axisCoord`, `axisCoord_smul`, `sbtw_iff_axisCoord`, `sameSide_iff_axisCoord`.
* `Surface.axisForm_eq_coord`, `axesCross_iff_axisValue`, `commute_of_axisValue_eq_zero`.
-/

open scoped MatrixGroups
open FareySet FareySet.Modular

namespace Surface

variable {γ δ : SL(2, ℤ)}

/-- The dehomogenised form of a matrix. -/
def axisValue (δ : SL(2, ℤ)) (r : ℝ) : ℝ :=
  δ 1 0 * r ^ 2 + ((δ 1 1 : ℝ) - δ 0 0) * r - δ 0 1

/-- The larger end of the axis. -/
noncomputable def axisHi (γ : SL(2, ℤ)) : ℝ :=
  ((γ 0 0 : ℝ) - γ 1 1) / (2 * γ 1 0) +
    √(((γ 0 0 : ℝ) + γ 1 1) ^ 2 - 4) / (2 * |(γ 1 0 : ℝ)|)

/-- The smaller end of the axis. -/
noncomputable def axisLo (γ : SL(2, ℤ)) : ℝ :=
  ((γ 0 0 : ℝ) - γ 1 1) / (2 * γ 1 0) -
    √(((γ 0 0 : ℝ) + γ 1 1) ^ 2 - 4) / (2 * |(γ 1 0 : ℝ)|)

/-- The coordinate of a cusp with respect to the axis. -/
noncomputable def axisCoord (γ : SL(2, ℤ)) (x : Cusp) : ℝ :=
  ((vec x).1 - axisHi γ * (vec x).2) / ((vec x).1 - axisLo γ * (vec x).2)

/-- The factor by which the matrix multiplies its coordinate. -/
noncomputable def axisFactor (γ : SL(2, ℤ)) : ℝ := (γ 0 0 - γ 1 0 * axisHi γ) ^ 2

variable (hγ : 2 < |γ 0 0 + γ 1 1|)
include hγ

/-- The discriminant of a hyperbolic matrix is positive. -/
theorem disc_pos : 0 < ((γ 0 0 : ℝ) + γ 1 1) ^ 2 - 4 := by
  have : (2 : ℝ) < |(γ 0 0 : ℝ) + γ 1 1| := by exact_mod_cast hγ
  nlinarith [sq_abs ((γ 0 0 : ℝ) + γ 1 1)]

/-- The lower left entry of a hyperbolic matrix is non-zero as a real number. -/
theorem offDiag_cast_ne_zero : (γ 1 0 : ℝ) ≠ 0 := by
  exact_mod_cast (offDiag_ne_zero hγ).1

/-- The two ends of an axis are in their order. -/
theorem axisLo_lt_axisHi : axisLo γ < axisHi γ := by
  have h := div_pos (Real.sqrt_pos.2 (disc_pos hγ))
    (mul_pos two_pos (abs_pos.2 (offDiag_cast_ne_zero hγ)))
  rw [axisLo, axisHi]
  linarith

/-- The sum of the ends times the lower left entry is the difference of the diagonal entries. -/
theorem axisHi_add_axisLo : γ 1 0 * (axisHi γ + axisLo γ) = (γ 0 0 : ℝ) - γ 1 1 := by
  have := offDiag_cast_ne_zero hγ
  simp only [axisHi, axisLo]
  field_simp
  ring

/-- The product of the ends times the lower left entry is minus the upper right entry. -/
theorem axisHi_mul_axisLo : γ 1 0 * (axisHi γ * axisLo γ) = -(γ 0 1 : ℝ) := by
  have hc := offDiag_cast_ne_zero hγ
  have hd : (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  have hs := Real.sq_sqrt (disc_pos hγ).le
  simp only [axisHi, axisLo]
  rw [add_mul, mul_sub, mul_sub, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
    div_mul_div_comm]
  have ha := sq_abs (γ 1 0 : ℝ)
  field_simp
  linear_combination
    (|(γ 1 0 : ℝ)| ^ 2) * (-4 * hd) - (γ 1 0 : ℝ) ^ 2 * hs +
      (((γ 0 0 : ℝ) + γ 1 1) ^ 2 - 4) * ha

/-- The value of the form at a real number factors through the two ends. -/
theorem axisValue_self (r : ℝ) :
    axisValue γ r = γ 1 0 * (r - axisHi γ) * (r - axisLo γ) := by
  rw [axisValue]
  linear_combination r * axisHi_add_axisLo hγ - axisHi_mul_axisLo hγ

/-- The form vanishes at the upper end. -/
theorem axisValue_axisHi : axisValue γ (axisHi γ) = 0 := by simp [axisValue_self hγ]

/-- The form vanishes at the lower end. -/
theorem axisValue_axisLo : axisValue γ (axisLo γ) = 0 := by simp [axisValue_self hγ]

/-- The form of an axis is the product of its two linear factors. -/
theorem axisForm_eq_factors (v : ℤ × ℤ) : (axisForm γ v : ℝ) =
    γ 1 0 * (v.1 - axisHi γ * v.2) * (v.1 - axisLo γ * v.2) := by
  rw [axisForm_eq]
  push_cast
  linear_combination (v.1 : ℝ) * v.2 * axisHi_add_axisLo hγ -
    (v.2 : ℝ) ^ 2 * axisHi_mul_axisLo hγ

/-- Neither linear factor vanishes at a cusp. -/
theorem factors_ne_zero (x : Cusp) : (vec x).1 - axisHi γ * (vec x).2 ≠ 0 ∧
    (vec x).1 - axisLo γ * (vec x).2 ≠ 0 := by
  have h : (axisForm γ (vec x) : ℝ) ≠ 0 := by exact_mod_cast axisForm_vec_ne_zero hγ x
  rw [axisForm_eq_factors hγ] at h
  exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

/-- The coordinate of a cusp is non-zero. -/
theorem axisCoord_ne_zero (x : Cusp) : axisCoord γ x ≠ 0 :=
  div_ne_zero (factors_ne_zero hγ x).1 (factors_ne_zero hγ x).2

/-- Two cusps are on one side exactly when their coordinates have one sign. -/
theorem sameSide_iff_axisCoord (x y : Cusp) :
    SameSide γ x y ↔ 0 < axisCoord γ x * axisCoord γ y := by
  have hx := (factors_ne_zero hγ x).2
  have hy := (factors_ne_zero hγ y).2
  have e : ((axisForm γ (vec x) * axisForm γ (vec y) : ℤ) : ℝ) =
      ((γ 1 0 : ℝ) * ((vec x).1 - axisLo γ * (vec x).2) * ((vec y).1 - axisLo γ * (vec y).2)) ^ 2 *
        (axisCoord γ x * axisCoord γ y) := by
    rw [Int.cast_mul, axisForm_eq_factors hγ, axisForm_eq_factors hγ, axisCoord, axisCoord]
    field_simp
  have hp : (0 : ℝ) < ((γ 1 0 : ℝ) * ((vec x).1 - axisLo γ * (vec x).2) *
      ((vec y).1 - axisLo γ * (vec y).2)) ^ 2 := by
    have := offDiag_cast_ne_zero hγ
    positivity
  rw [SameSide, ← Int.cast_pos (R := ℝ), e, mul_pos_iff_of_pos_left hp]

/-- The difference of the coordinates of two cusps is a multiple of their determinant. -/
theorem axisCoord_sub (x y : Cusp) : axisCoord γ x - axisCoord γ y =
    (axisHi γ - axisLo γ) * Modular.det (vec x) (vec y) /
      (((vec x).1 - axisLo γ * (vec x).2) * ((vec y).1 - axisLo γ * (vec y).2)) := by
  rw [axisCoord, axisCoord, div_sub_div _ _ (factors_ne_zero hγ x).2 (factors_ne_zero hγ y).2,
    Modular.det]
  push_cast
  ring

/-- The coordinate separates the cusps. -/
theorem axisCoord_injective : Function.Injective (axisCoord γ) := by
  intro x y h
  rw [← sub_eq_zero, axisCoord_sub hγ, div_eq_zero_iff, mul_eq_zero, mul_eq_zero] at h
  rcases h with (h | h) | h | h
  · linarith [axisLo_lt_axisHi hγ]
  · rw [← ofVec_vec x, ← ofVec_vec y, ofVec_eq_ofVec_iff (vec_ne_zero x) (vec_ne_zero y)]
    exact_mod_cast h
  · exact ((factors_ne_zero hγ x).2 h).elim
  · exact ((factors_ne_zero hγ y).2 h).elim

/-- The coordinate preserves the cyclic order. -/
theorem sbtw_iff_axisCoord (x y z : Cusp) : sbtw x y z ↔
    axisCoord γ x < axisCoord γ y ∧ axisCoord γ y < axisCoord γ z ∨
    axisCoord γ y < axisCoord γ z ∧ axisCoord γ z < axisCoord γ x ∨
    axisCoord γ z < axisCoord γ x ∧ axisCoord γ x < axisCoord γ y := by
  have hx := (factors_ne_zero hγ x).2
  have hy := (factors_ne_zero hγ y).2
  have hz := (factors_ne_zero hγ z).2
  have hd := sub_pos.2 (axisLo_lt_axisHi hγ)
  have hp : 0 < (axisHi γ - axisLo γ) ^ 3 /
      (((vec x).1 - axisLo γ * (vec x).2) * ((vec y).1 - axisLo γ * (vec y).2) *
        ((vec z).1 - axisLo γ * (vec z).2)) ^ 2 := by positivity
  have e : (axisCoord γ x - axisCoord γ y) * (axisCoord γ y - axisCoord γ z) *
      (axisCoord γ z - axisCoord γ x) =
      ((axisHi γ - axisLo γ) ^ 3 /
        (((vec x).1 - axisLo γ * (vec x).2) * ((vec y).1 - axisLo γ * (vec y).2) *
          ((vec z).1 - axisLo γ * (vec z).2)) ^ 2) *
        ((Modular.det (vec x) (vec y) * Modular.det (vec y) (vec z) *
          Modular.det (vec z) (vec x) : ℤ) : ℝ) := by
    rw [axisCoord_sub hγ, axisCoord_sub hγ, axisCoord_sub hγ]
    push_cast
    field_simp
  conv_lhs => rw [← ofVec_vec x, ← ofVec_vec y, ← ofVec_vec z]
  rw [sbtw_ofVec_iff (vec_ne_zero x) (vec_ne_zero y) (vec_ne_zero z), ← Int.cast_pos (R := ℝ),
    ← mul_pos_iff_of_pos_left hp, ← e]
  simp only [mul_pos_iff, mul_neg_iff, sub_pos, sub_neg]
  constructor <;> intro h <;> grind

/-- The factor of the axis is positive. -/
theorem axisFactor_pos : 0 < axisFactor γ := by
  refine pow_two_pos_of_ne_zero fun h => ?_
  have hc := axisHi_mul_axisLo hγ
  have hs := axisHi_add_axisLo hγ
  have hd : (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  have : ((γ 0 0 : ℝ) - γ 1 0 * axisHi γ) * (γ 0 0 - γ 1 0 * axisLo γ) = 1 := by
    linear_combination (γ 1 0 : ℝ) * hc - (γ 0 0 : ℝ) * hs + hd
  simp [h] at this

/-- The matrix multiplies its coordinate by the factor. -/
theorem axisCoord_smul (x : Cusp) : axisCoord γ (γ • x) = axisFactor γ * axisCoord γ x := by
  obtain ⟨hx1, hx2⟩ := factors_ne_zero hγ x
  have hc := axisHi_mul_axisLo hγ
  have hs := axisHi_add_axisLo hγ
  have hd : (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  have hprod : ((γ 0 0 : ℝ) - γ 1 0 * axisHi γ) * (γ 0 0 - γ 1 0 * axisLo γ) = 1 := by
    linear_combination (γ 1 0 : ℝ) * hc - (γ 0 0 : ℝ) * hs + hd
  have key : ∀ r, axisValue γ r = 0 → ((act γ (vec x)).1 : ℝ) - r * (act γ (vec x)).2 =
      (γ 0 0 - γ 1 0 * r) * ((vec x).1 - r * (vec x).2) := fun r hr => by
    rw [axisValue] at hr
    simp only [act]
    push_cast
    linear_combination -((vec x).2 : ℝ) * hr
  have e : axisCoord γ (γ • x) = (((act γ (vec x)).1 : ℝ) - axisHi γ * (act γ (vec x)).2) /
      (((act γ (vec x)).1 : ℝ) - axisLo γ * (act γ (vec x)).2) := by
    rcases isCoprime_vec_smul γ x with e | e <;> rw [axisCoord, e]
    rw [← neg_div_neg_eq]
    simp only [Prod.fst_neg, Prod.snd_neg]
    push_cast
    ring
  rw [e, key _ (axisValue_axisHi hγ), key _ (axisValue_axisLo hγ), axisFactor, axisCoord,
    eq_one_div_of_mul_eq_one_right hprod]
  field_simp

/-- The factor of the axis is not one. -/
theorem axisFactor_ne_one : axisFactor γ ≠ 1 := by
  intro h
  have hd : (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  have hprod : ((γ 0 0 : ℝ) - γ 1 0 * axisHi γ) * (γ 0 0 - γ 1 0 * axisLo γ) = 1 := by
    linear_combination (γ 1 0 : ℝ) * axisHi_mul_axisLo hγ -
      (γ 0 0 : ℝ) * axisHi_add_axisLo hγ + hd
  have : (γ 1 0 : ℝ) * (axisHi γ - axisLo γ) = 0 := by
    rw [axisFactor] at h
    linear_combination (γ 0 0 - (γ 1 0 : ℝ) * axisHi γ) * (hprod.trans h.symm) -
      ((γ 1 0 : ℝ) * (axisHi γ - axisLo γ)) * h
  exact mul_ne_zero (offDiag_cast_ne_zero hγ) (sub_ne_zero.2 (axisLo_lt_axisHi hγ).ne') this

/-- The form of a second matrix in the coordinate of the axis. -/
theorem axisForm_eq_coord (δ : SL(2, ℤ)) : ∃ B : ℝ, ∀ y : Cusp,
    (axisHi γ - axisLo γ) ^ 2 * axisForm δ (vec y) =
      ((vec y).1 - axisLo γ * (vec y).2) ^ 2 * (axisValue δ (axisLo γ) * axisCoord γ y ^ 2 +
        B * axisCoord γ y + axisValue δ (axisHi γ)) := by
  refine ⟨-(2 * δ 1 0 * (axisHi γ * axisLo γ) + ((δ 1 1 : ℝ) - δ 0 0) * (axisHi γ + axisLo γ)
    - 2 * δ 0 1), fun y => ?_⟩
  have hy := (factors_ne_zero hγ y).2
  rw [axisForm_eq, axisCoord, axisValue, axisValue]
  push_cast
  field_simp
  ring

/-- Two axes cross exactly when the form of one takes values of opposite sign at the ends of the
other. -/
theorem axesCross_iff_axisValue (δ : SL(2, ℤ)) :
    AxesCross γ δ ↔ axisValue δ (axisHi γ) * axisValue δ (axisLo γ) < 0 := by
  have hc := offDiag_cast_ne_zero hγ
  have hB : ((γ 1 1 : ℝ) - γ 0 0) = -(γ 1 0 * (axisHi γ + axisLo γ)) := by
    rw [axisHi_add_axisLo hγ]; ring
  have hC : -(γ 0 1 : ℝ) = γ 1 0 * (axisHi γ * axisLo γ) := (axisHi_mul_axisLo hγ).symm
  have e : (axisResultant γ δ : ℝ) =
      (γ 1 0 : ℝ) ^ 2 * (axisValue δ (axisHi γ) * axisValue δ (axisLo γ)) := by
    rw [axisResultant]
    push_cast
    rw [hB, hC, axisValue, axisValue]
    ring
  rw [AxesCross, ← Int.cast_lt_zero (R := ℝ), e]
  constructor <;> intro h <;> nlinarith [sq_pos_of_ne_zero hc]

/-- Two hyperbolic matrices with a common end of their axes commute. -/
theorem commute_of_axisValue_eq_zero {r : ℝ} (hr : axisValue γ r = 0)
    (h : axisValue δ r = 0) : Commute γ δ := by
  set A : ℤ := γ 1 0 * (δ 1 1 - δ 0 0) - δ 1 0 * (γ 1 1 - γ 0 0)
  set B : ℤ := -(γ 1 0 * δ 0 1) + δ 1 0 * γ 0 1
  have e : (A : ℝ) * r + B = 0 := by
    simp only [axisValue] at hr h
    simp only [A, B]
    push_cast
    linear_combination (γ 1 0 : ℝ) * h - (δ 1 0 : ℝ) * hr
  by_cases hA : A = 0
  · have hB : B = 0 := by exact_mod_cast (by simpa [hA] using e : (B : ℝ) = 0)
    refine commute_of_axisForm (offDiag_ne_zero hγ).1 (n := δ 1 0) fun v => ?_
    simp only [axisForm_eq, A, B] at hA hB ⊢
    linear_combination (v.1 * v.2) * hA + v.2 ^ 2 * hB
  · exfalso
    apply axisForm_ne_zero hγ (v := (-B, A)) (by simp [hA])
    rw [← Int.cast_eq_zero (α := ℝ), axisForm_eq]
    simp only [axisValue] at hr
    push_cast
    rw [show (-B : ℝ) = A * r by linarith]
    linear_combination (A : ℝ) ^ 2 * hr

end Surface
