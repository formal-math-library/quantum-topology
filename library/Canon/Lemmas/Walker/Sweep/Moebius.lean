/-
Moebius transformations of the real line in the angle of an element of SU(2).
-/
import Canon.Lemmas.SU2Rep.Ergodicity.HandleTransitive

/-!
# Sliding along the one-parameter groups of `SU(2)`

For a real number `t` with `|t| < 1` the map `A ↦ (t + A) (1 + t A)⁻¹` is a bijection of `SU(2)`.
It moves `A` within its one-parameter group, towards `1` for positive `t`: if `A` is conjugate to
`diag (exp (iθ), exp (-iθ))`, its image has the angle `θ'` with
`tan (θ' / 2) = (1 - t) / (1 + t) · tan (θ / 2)`.  For `t = 1` the image is `1`, for `t = -1` it is
`-1`.

## Main definitions

* `ComparisonTheorems.Walker.Sweep.negOne`: the element `-1` of `SU(2)`.
* `ComparisonTheorems.Walker.Sweep.slide t A`: the element `(t + A) (1 + t A)⁻¹`.

## Main results

* `ComparisonTheorems.Walker.Sweep.slide_conj`: sliding commutes with conjugation.
* `ComparisonTheorems.Walker.Sweep.slide_neg_slide`: the inverse bijection.
-/

open Matrix SU2Rep
open scoped ComplexConjugate

noncomputable section

namespace ComparisonTheorems.Walker.Sweep

variable {s t : ℝ} {A B : specialUnitaryGroup (Fin 2) ℂ}

/-! ### Half the trace -/

/-- Half the trace is at most one. -/
theorem halfTrace_le_one (A : specialUnitaryGroup (Fin 2) ℂ) : halfTrace A ≤ 1 :=
  (abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (re_sq_le_one A))).2

/-- Half the trace is at least minus one. -/
theorem neg_one_le_halfTrace (A : specialUnitaryGroup (Fin 2) ℂ) : -1 ≤ halfTrace A :=
  (abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (re_sq_le_one A))).1

/-! ### The element `-1` -/

/-- The element `-1` of `SU(2)`. -/
def negOne : specialUnitaryGroup (Fin 2) ℂ :=
  su2Mk (-1) 0 (by simp)

/-- The matrix of `negOne`. -/
theorem coe_negOne : negOne.1 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [negOne, su2Mk]

/-- The element `-1` commutes with all others. -/
theorem commute_negOne (A : specialUnitaryGroup (Fin 2) ℂ) : Commute negOne A := by
  refine Subtype.ext ?_
  show negOne.1 * A.1 = A.1 * negOne.1
  rw [coe_negOne, neg_one_mul, mul_neg_one]

/-! ### Sliding -/

/-- The determinant of `1 + t A`. -/
def slideDet (t : ℝ) (A : specialUnitaryGroup (Fin 2) ℂ) : ℝ :=
  1 + 2 * t * halfTrace A + t ^ 2

/-- The determinant of `1 + t A` is positive for `|t| < 1`. -/
theorem slideDet_pos (ht : |t| < 1) (A : specialUnitaryGroup (Fin 2) ℂ) : 0 < slideDet t A := by
  have h : halfTrace A ^ 2 ≤ 1 := re_sq_le_one A
  have ht' : t ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one t).2 ht
  unfold slideDet
  nlinarith [sq_nonneg (t + halfTrace A), sq_nonneg (t * halfTrace A + 1)]

/-- The first row of `slide t A` has norm one. -/
theorem slide_norm (h : slideDet t A ≠ 0) :
    (Complex.normSq ((2 * t * (1 + t * halfTrace A) + (1 - t ^ 2) * A.1 0 0) / slideDet t A) : ℂ) +
      Complex.normSq ((1 - t ^ 2) * A.1 0 1 / slideDet t A) = 1 := by
  obtain ⟨-, -, hn⟩ := (mem_specialUnitaryGroup_fin_two_iff A.1).1 A.2
  have hn' : Complex.normSq (A.1 0 0) + Complex.normSq (A.1 0 1) = 1 := by exact_mod_cast hn
  rw [Complex.normSq_apply, Complex.normSq_apply] at hn'
  have key : Complex.normSq
        ((2 * t * (1 + t * halfTrace A) + (1 - t ^ 2) * A.1 0 0) / slideDet t A) +
      Complex.normSq ((1 - t ^ 2) * A.1 0 1 / slideDet t A) = 1 := by
    rw [Complex.normSq_div, Complex.normSq_div, ← add_div, Complex.normSq_ofReal,
      div_eq_one_iff_eq (by positivity)]
    have e1 : (2 * (t : ℂ) * (1 + t * halfTrace A) + (1 - (t : ℂ) ^ 2) * A.1 0 0) =
        ⟨2 * t * (1 + t * halfTrace A) + (1 - t ^ 2) * (A.1 0 0).re,
          (1 - t ^ 2) * (A.1 0 0).im⟩ := by
      apply Complex.ext <;> simp [← Complex.ofReal_pow]
    have e2 : ((1 - (t : ℂ) ^ 2) * A.1 0 1) =
        ⟨(1 - t ^ 2) * (A.1 0 1).re, (1 - t ^ 2) * (A.1 0 1).im⟩ := by
      apply Complex.ext <;> simp [← Complex.ofReal_pow]
    rw [e1, e2, Complex.normSq_mk, Complex.normSq_mk]
    unfold slideDet halfTrace
    linear_combination (1 - t ^ 2) ^ 2 * hn'
  exact_mod_cast key

/-- The element `(t + A) (1 + t A)⁻¹` of `SU(2)`, for `A` in `SU(2)` and a real number `t`.  If
`1 + t A` is not invertible, then `t = 1` or `t = -1`, and the value is `t` as for the other `A`. -/
def slide (t : ℝ) (A : specialUnitaryGroup (Fin 2) ℂ) : specialUnitaryGroup (Fin 2) ℂ :=
  if h : slideDet t A = 0 then if 0 < t then 1 else negOne else su2Mk _ _ (slide_norm h)

/-- The upper left entry of `slide t A`. -/
theorem slide_apply_zero_zero (h : slideDet t A ≠ 0) : (slide t A).1 0 0 =
    (2 * t * (1 + t * halfTrace A) + (1 - t ^ 2) * A.1 0 0) / slideDet t A := by
  rw [slide, dif_neg h]
  rfl

/-- The upper right entry of `slide t A`. -/
theorem slide_apply_zero_one (h : slideDet t A ≠ 0) :
    (slide t A).1 0 1 = (1 - t ^ 2) * A.1 0 1 / slideDet t A := by
  rw [slide, dif_neg h]
  rfl

/-- The matrix of `slide t A` is a combination of `1` and `A`. -/
theorem coe_slide (h : slideDet t A ≠ 0) :
    (slide t A).1 = ((2 * t * (1 + t * halfTrace A) / slideDet t A : ℝ) : ℂ) • 1 +
      (((1 - t ^ 2) / slideDet t A : ℝ) : ℂ) • A.1 := by
  obtain ⟨h11, h10, -⟩ := (mem_specialUnitaryGroup_fin_two_iff A.1).1 A.2
  rw [slide, dif_neg h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Mk, h11, h10, map_ofNat] <;> ring

/-- Half the trace of `slide t A`. -/
theorem halfTrace_slide (h : slideDet t A ≠ 0) :
    halfTrace (slide t A) = (2 * t + (1 + t ^ 2) * halfTrace A) / slideDet t A := by
  rw [halfTrace, slide_apply_zero_zero h, Complex.div_ofReal_re]
  congr 1
  simp [← Complex.ofReal_pow]
  unfold halfTrace
  ring

/-- Sliding by `0` does nothing. -/
@[simp] theorem slide_zero (A : specialUnitaryGroup (Fin 2) ℂ) : slide 0 A = A := by
  have h : slideDet 0 A = 1 := by simp [slideDet]
  refine Subtype.ext ?_
  rw [coe_slide (by rw [h]; exact one_ne_zero), h]
  simp

/-- Sliding by `1` gives `1`. -/
@[simp] theorem slide_one (A : specialUnitaryGroup (Fin 2) ℂ) : slide 1 A = 1 := by
  by_cases h : slideDet 1 A = 0
  · rw [slide, dif_pos h, if_pos one_pos]
  · refine Subtype.ext ?_
    have e : 2 * 1 * (1 + 1 * halfTrace A) / slideDet 1 A = 1 := by
      rw [div_eq_one_iff_eq h, slideDet]
      ring
    rw [coe_slide h, e]
    simp

/-- Sliding by `-1` gives `-1`. -/
@[simp] theorem slide_neg_one (A : specialUnitaryGroup (Fin 2) ℂ) : slide (-1) A = negOne := by
  by_cases h : slideDet (-1) A = 0
  · rw [slide, dif_pos h, if_neg (by norm_num)]
  · refine Subtype.ext ?_
    have e : 2 * (-1) * (1 + (-1) * halfTrace A) / slideDet (-1) A = -1 := by
      rw [div_eq_iff h, slideDet]
      ring
    rw [coe_slide h, e, coe_negOne]
    simp

/-- If the determinant vanishes, `t` is `1` or `-1`. -/
theorem eq_one_or_of_slideDet_eq_zero (h : slideDet t A = 0) : t = 1 ∨ t = -1 := by
  have hA : halfTrace A ^ 2 ≤ 1 := re_sq_le_one A
  unfold slideDet at h
  have h1 : t + halfTrace A = 0 := by nlinarith [sq_nonneg (t + halfTrace A)]
  have h2 : halfTrace A = -t := by linarith
  rw [h2] at h
  exact mul_self_eq_one_iff.1 (by linarith)

/-- **Sliding commutes with conjugation.** -/
theorem slide_conj (t : ℝ) (B A : specialUnitaryGroup (Fin 2) ℂ) :
    slide t (B * A * B⁻¹) = B * slide t A * B⁻¹ := by
  have hd : slideDet t (B * A * B⁻¹) = slideDet t A := by rw [slideDet, halfTrace_conj, slideDet]
  by_cases h : slideDet t A = 0
  · rcases eq_one_or_of_slideDet_eq_zero h with rfl | rfl
    · simp
    · rw [slide_neg_one, slide_neg_one, ← (commute_negOne B).eq, mul_inv_cancel_right]
  · refine Subtype.ext ?_
    have hB : B.1 * (B⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel B)
    have e : (B * slide t A * B⁻¹).1 = B.1 * (slide t A).1 * (B⁻¹).1 := rfl
    rw [e, coe_slide h, coe_slide (hd ▸ h), hd, halfTrace_conj, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hB]
    rfl

/-- What commutes with `A` commutes with `slide t A`. -/
theorem commute_slide (h : Commute B A) (t : ℝ) : Commute B (slide t A) := by
  have e : B * A * B⁻¹ = A := by rw [h.eq, mul_inv_cancel_right]
  have := slide_conj t B A
  rw [e] at this
  exact mul_inv_eq_iff_eq_mul.1 this.symm

/-- **The inverse of sliding by `t` is sliding by `-t`.** -/
theorem slide_neg_slide (ht : |t| < 1) (A : specialUnitaryGroup (Fin 2) ℂ) :
    slide (-t) (slide t A) = A := by
  have h := (slideDet_pos ht A).ne'
  have ht' : (1 - t ^ 2) ≠ 0 := by
    have := (sq_lt_one_iff_abs_lt_one t).2 ht
    linarith
  have hd : slideDet (-t) (slide t A) = (1 - t ^ 2) ^ 2 / slideDet t A := by
    rw [slideDet, halfTrace_slide h, eq_div_iff h, add_mul, add_mul, mul_assoc (2 * -t),
      div_mul_cancel₀ _ h, slideDet]
    ring
  have h' : slideDet (-t) (slide t A) ≠ 0 := (slideDet_pos (by rwa [abs_neg]) _).ne'
  refine Subtype.ext ?_
  rw [coe_slide h', coe_slide h, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, hd,
    halfTrace_slide h, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  have e1 : (1 - (-t) ^ 2) / ((1 - t ^ 2) ^ 2 / slideDet t A) *
      ((1 - t ^ 2) / slideDet t A) = 1 := by
    field_simp
  have e2 : 2 * -t * (1 + -t * ((2 * t + (1 + t ^ 2) * halfTrace A) / slideDet t A)) /
      ((1 - t ^ 2) ^ 2 / slideDet t A) + (1 - (-t) ^ 2) / ((1 - t ^ 2) ^ 2 / slideDet t A) *
        (2 * t * (1 + t * halfTrace A) / slideDet t A) = 0 := by
    field_simp
    unfold slideDet
    ring
  rw [e1, e2]
  simp

/-- For `|t| < 1` what commutes with `slide t A` commutes with `A`. -/
theorem commute_of_commute_slide (ht : |t| < 1) (h : Commute B (slide t A)) : Commute B A := by
  simpa only [slide_neg_slide ht] using commute_slide h (-t)

end ComparisonTheorems.Walker.Sweep
