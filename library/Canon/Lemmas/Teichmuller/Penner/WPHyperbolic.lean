/-
The axis of a hyperbolic matrix read through a quadratic form.
-/
import Canon.Lemmas.Teichmuller.Penner.WPAxis
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sides of the axis of a hyperbolic matrix

A unimodular matrix `M` with `|tr M| > 2` has the generator `axisMat M` of its translations,
the same for `M` and `-M`.  The side of a vector `u` is the sign of the form `det (u, A u)`:
it is positive to the left of the axis directed to the attracting end.  Everything about sides is
algebra with this form: two vectors on the left and two on the right are not linked, a vector on
the left and one on the right move forward under `M`, and the infinitesimal translation changes
their determinant at most at the rate one half.

## Main definitions and statements

* `Teichmuller.Penner.axisMat`, `axisForm`.
* `Teichmuller.Penner.not_linked`, `det3_mulVec_neg_left`, `det3_mulVec_neg_right`,
  `abs_det_mulVec_lt`.
-/

namespace Teichmuller.Penner

open Matrix Real

/-- The generator of the translations along the axis of a hyperbolic matrix, towards its
attracting end. -/
noncomputable def axisMat (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((M 0 0 + M 1 1) / |M 0 0 + M 1 1| / √((M 0 0 + M 1 1) ^ 2 - 4)) •
    (M - ((M 0 0 + M 1 1) / 2) • 1)

/-- The form whose sign is the side of a vector: positive to the left of the axis of `A`. -/
def axisForm {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) (u : Fin 2 → K) : K :=
  det (of ![u, A *ᵥ u])

/-- The generator does not see the sign of the matrix. -/
theorem axisMat_neg (M : Matrix (Fin 2) (Fin 2) ℝ) : axisMat (-M) = axisMat M := by
  have h : (-M) 0 0 + (-M) 1 1 = -(M 0 0 + M 1 1) := by simp only [Matrix.neg_apply]; ring
  rw [axisMat, axisMat, h, abs_neg, neg_sq, neg_div, neg_div, neg_smul, ← smul_neg, neg_sub,
    sub_neg_eq_add, neg_div, neg_smul, neg_add_eq_sub]

/-- The trace does not change under conjugation. -/
theorem conj_trace {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.det = 1)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (P * M * P.adjugate) 0 0 + (P * M * P.adjugate) 1 1 = M 0 0 + M 1 1 := by
  rw [← Matrix.trace_fin_two, ← Matrix.trace_fin_two, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.adjugate_mul, hP, one_smul, Matrix.one_mul]

/-- The generator moves with the matrix. -/
theorem axisMat_conj {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.det = 1)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    axisMat (P * M * P.adjugate) = P * axisMat M * P.adjugate := by
  rw [axisMat, axisMat, conj_trace hP, mul_smul_comm, smul_mul_assoc, Matrix.mul_sub,
    Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, Matrix.mul_adjugate, hP,
    one_smul]

/-- The generator has trace zero. -/
theorem axisMat_trace (M : Matrix (Fin 2) (Fin 2) ℝ) :
    axisMat M 0 0 + axisMat M 1 1 = 0 := by
  simp only [axisMat, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, smul_eq_mul]
  ring

/-- For positive trace the generator is that of `Teichmuller.Penner.axisGen`. -/
theorem axisMat_eq_axisGen {M : Matrix (Fin 2) (Fin 2) ℝ} {L : ℝ} (hL : 0 < L)
    (htr : M 0 0 + M 1 1 = 2 * cosh (L / 2)) : axisMat M = axisGen M L := by
  have hs : 0 < sinh (L / 2) := sinh_pos_iff.2 (by linarith)
  have hc : 0 < cosh (L / 2) := cosh_pos _
  have h4 : (2 * cosh (L / 2)) ^ 2 - 4 = (2 * sinh (L / 2)) ^ 2 := by
    linear_combination 4 * cosh_sq_sub_sinh_sq (L / 2)
  rw [axisMat, axisGen, htr, h4, sqrt_sq (by positivity), abs_of_pos (by positivity),
    div_self (by positivity), mul_div_cancel_left₀ _ two_ne_zero, one_div]

/-- A hyperbolic matrix is, up to its sign, a combination of `1` and the generator with
`cosh > sinh > 0`. -/
theorem exists_hyperbolic_decomp {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det = 1)
    (h : 2 < |M 0 0 + M 1 1|) :
    ∃ ε c s : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < s ∧ s < c ∧ c ^ 2 - s ^ 2 = 1 ∧
      4 * (axisMat M).det = -1 ∧ ε • M = c • 1 + (2 * s) • axisMat M := by
  obtain ⟨ε, hε, htr⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ε * (M 0 0 + M 1 1) = |M 0 0 + M 1 1| := by
    rcases le_total 0 (M 0 0 + M 1 1) with h0 | h0
    · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h0]⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, abs_of_nonpos h0]⟩
  set L := 2 * arcosh (|M 0 0 + M 1 1| / 2)
  have hL : 0 < L := mul_pos two_pos (arcosh_pos (by linarith))
  have htr' : (ε • M) 0 0 + (ε • M) 1 1 = 2 * cosh (L / 2) := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, cosh_arcosh (by linarith)]
    simp only [Matrix.smul_apply, smul_eq_mul]
    linear_combination htr
  have hA : axisMat M = axisGen (ε • M) L := by
    rw [← axisMat_eq_axisGen hL htr']
    rcases hε with rfl | rfl
    · rw [one_smul]
    · rw [neg_one_smul, axisMat_neg]
  have hdet : (ε • M).det = 1 := by
    rcases hε with rfl | rfl <;> simp [Matrix.det_neg, hM]
  refine ⟨ε, cosh (L / 2), sinh (L / 2), hε, sinh_pos_iff.2 (by linarith), sinh_lt_cosh _,
    cosh_sq_sub_sinh_sq _, ?_, ?_⟩
  · rw [hA]
    exact axisGen_det hL.ne' hdet (by rw [Matrix.trace_fin_two]; exact htr')
  · rw [hA, cosh_smul_add_sinh_smul_axisGen hL.ne']

variable {K : Type*} [Field K]

/-- The form does not change when the axis and the vector move together. -/
theorem axisForm_conj {P : Matrix (Fin 2) (Fin 2) K} (hP : P.det = 1)
    (A : Matrix (Fin 2) (Fin 2) K) (u : Fin 2 → K) {s : K} (hs : s * s = 1) :
    axisForm (P * A * P.adjugate) (s • (P *ᵥ u)) = axisForm A u := by
  have e : (P * A * P.adjugate) *ᵥ (s • (P *ᵥ u)) = s • (P *ᵥ (A *ᵥ u)) := by
    rw [mulVec_smul, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.adjugate_mul, hP,
      one_smul, Matrix.mul_one]
  rw [axisForm, e, axisForm]
  have sm : det (of ![s • (P *ᵥ u), s • (P *ᵥ (A *ᵥ u))]) =
      s * s * det (of ![P *ᵥ u, P *ᵥ (A *ᵥ u)]) := by
    simp only [det_pair, Pi.smul_apply, smul_eq_mul]
    ring
  rw [sm, hs, one_mul, det_mulVec_pair, hP, one_mul]

/-- The form is even. -/
theorem axisForm_smul (A : Matrix (Fin 2) (Fin 2) K) (u : Fin 2 → K) {s : K} (hs : s * s = 1) :
    axisForm A (s • u) = axisForm A u := by
  simp only [axisForm, mulVec_smul, det_pair, Pi.smul_apply, smul_eq_mul]
  linear_combination (u 0 * (A *ᵥ u) 1 - u 1 * (A *ᵥ u) 0) * hs

/-- The generator against the form of two vectors. -/
theorem sq_det_mulVec_sub {A : Matrix (Fin 2) (Fin 2) K} (hA : A 0 0 + A 1 1 = 0)
    (hA2 : 4 * A.det = -1) (l r : Fin 2 → K) :
    4 * det (of ![A *ᵥ l, r]) ^ 2 - det (of ![l, r]) ^ 2 = 4 * (axisForm A l * axisForm A r) := by
  have hA' : A 1 1 = -A 0 0 := by linear_combination hA
  rw [Matrix.det_fin_two, hA'] at hA2
  simp only [axisForm, det_pair, mulVec_pair, hA']
  linear_combination (l 0 * r 1 - l 1 * r 0) ^ 2 * (-1 : K) * hA2

variable {A : Matrix (Fin 2) (Fin 2) ℝ}

/-- The infinitesimal translation changes the determinant of two vectors on opposite sides at
most at the rate one half. -/
theorem abs_det_mulVec_lt (hA : A 0 0 + A 1 1 = 0) (hA2 : 4 * A.det = -1) {l r : Fin 2 → ℝ}
    (hl : 0 < axisForm A l) (hr : axisForm A r < 0) :
    2 * |det (of ![A *ᵥ l, r])| < |det (of ![l, r])| := by
  have h := sq_det_mulVec_sub hA hA2 l r
  have hneg := mul_neg_of_pos_of_neg hl hr
  have h2 : (2 * det (of ![A *ᵥ l, r])) ^ 2 < det (of ![l, r]) ^ 2 := by nlinarith
  simpa [abs_mul] using sq_lt_sq.1 h2

/-- Two vectors on the left and two on the right of an axis are not linked. -/
theorem not_linked (hA : A 0 0 + A 1 1 = 0) {a b x y : Fin 2 → ℝ} (ha : 0 < axisForm A a)
    (hb : 0 < axisForm A b) (hx : axisForm A x < 0) (hy : axisForm A y < 0) :
    0 ≤ det (of ![x, b]) * det (of ![a, x]) * (det (of ![y, b]) * det (of ![a, y])) := by
  by_contra hlt
  have hA' : A 1 1 = -A 0 0 := by linear_combination hA
  set B := det (of ![a, A *ᵥ b]) with hB
  set d := det (of ![a, b])
  have key : ∀ z, axisForm A z * d ^ 2 = det (of ![z, b]) ^ 2 * axisForm A a +
      det (of ![a, z]) ^ 2 * axisForm A b + 2 * (det (of ![z, b]) * det (of ![a, z])) * B := by
    intro z
    simp only [axisForm, hB, d, det_pair, mulVec_pair, hA']
    ring
  have hd : 0 ≤ d ^ 2 := sq_nonneg d
  have hpos : ∀ z, axisForm A z < 0 → det (of ![z, b]) * det (of ![a, z]) ≠ 0 →
      det (of ![z, b]) * det (of ![a, z]) * B < 0 := fun z hz hne => by
    have h1 := key z
    have h2 : det (of ![z, b]) ≠ 0 := left_ne_zero_of_mul hne
    nlinarith [mul_pos (sq_pos_of_ne_zero h2) ha, mul_nonneg (sq_nonneg (det (of ![a, z]))) hb.le,
      mul_nonpos_of_nonpos_of_nonneg hz.le hd]
  have hne : det (of ![x, b]) * det (of ![a, x]) ≠ 0 ∧
      det (of ![y, b]) * det (of ![a, y]) ≠ 0 :=
    ⟨fun h => hlt (by rw [h, zero_mul]), fun h => hlt (by rw [h, mul_zero])⟩
  have p := hpos x hx hne.1
  have q := hpos y hy hne.2
  rw [not_le] at hlt
  nlinarith [mul_pos_of_neg_of_neg p q, sq_nonneg B]

/-- A hyperbolic matrix moves a vector on the left forward from any crossing pair. -/
theorem det3_mulVec_neg_left (hA : A 0 0 + A 1 1 = 0) (hA2 : 4 * A.det = -1) {c s : ℝ}
    (hs : 0 < s) (hsc : s < c) {l r : Fin 2 → ℝ} (hl : 0 < axisForm A l)
    (hr : axisForm A r < 0) :
    det (of ![l, (c • 1 + (2 * s) • A) *ᵥ l]) * det (of ![(c • 1 + (2 * s) • A) *ᵥ l, r]) *
      det (of ![r, l]) < 0 := by
  have hlt := abs_det_mulVec_lt hA hA2 hl hr
  have e1 : det (of ![l, (c • 1 + (2 * s) • A) *ᵥ l]) = 2 * s * axisForm A l := by
    simp only [axisForm, add_mulVec, smul_mulVec, one_mulVec, det_pair, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : det (of ![(c • 1 + (2 * s) • A) *ᵥ l, r]) =
      c * det (of ![l, r]) + 2 * s * det (of ![A *ᵥ l, r]) := by
    simp only [add_mulVec, smul_mulVec, one_mulVec, det_pair, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have e3 : det (of ![r, l]) = -det (of ![l, r]) := by simp only [det_pair]; ring
  rw [e1, e2, e3]
  have hlr : det (of ![l, r]) ≠ 0 := fun h => by
    rw [h, abs_zero] at hlt
    linarith [abs_nonneg (det (of ![A *ᵥ l, r]))]
  have hk : 0 < (c * det (of ![l, r]) + 2 * s * det (of ![A *ᵥ l, r])) * det (of ![l, r]) := by
    rcases lt_or_gt_of_ne hlr with h | h
    · rw [abs_of_neg h] at hlt
      exact mul_pos_of_neg_of_neg (by nlinarith [le_abs_self (det (of ![A *ᵥ l, r]))]) h
    · rw [abs_of_pos h] at hlt
      exact mul_pos (by nlinarith [neg_abs_le (det (of ![A *ᵥ l, r]))]) h
  nlinarith [mul_pos (mul_pos hs hl) hk]

/-- A hyperbolic matrix moves a vector on the right forward from any crossing pair. -/
theorem det3_mulVec_neg_right (hA : A 0 0 + A 1 1 = 0) (hA2 : 4 * A.det = -1) {c s : ℝ}
    (hs : 0 < s) (hsc : s < c) {l r : Fin 2 → ℝ} (hl : 0 < axisForm A l)
    (hr : axisForm A r < 0) :
    det (of ![l, (c • 1 + (2 * s) • A) *ᵥ r]) * det (of ![(c • 1 + (2 * s) • A) *ᵥ r, r]) *
      det (of ![r, l]) < 0 := by
  have hlt := abs_det_mulVec_lt hA hA2 hl hr
  have e1 : det (of ![(c • 1 + (2 * s) • A) *ᵥ r, r]) = -(2 * s * axisForm A r) := by
    simp only [axisForm, add_mulVec, smul_mulVec, one_mulVec, det_pair, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : det (of ![l, (c • 1 + (2 * s) • A) *ᵥ r]) =
      c * det (of ![l, r]) - 2 * s * det (of ![A *ᵥ l, r]) := by
    have h := det_mulVec_add_det_mulVec hA l r
    simp only [add_mulVec, smul_mulVec, one_mulVec, det_pair, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at h ⊢
    linear_combination (2 * s) * h
  have e3 : det (of ![r, l]) = -det (of ![l, r]) := by simp only [det_pair]; ring
  rw [e1, e2, e3]
  have hlr : det (of ![l, r]) ≠ 0 := fun h => by
    rw [h, abs_zero] at hlt
    linarith [abs_nonneg (det (of ![A *ᵥ l, r]))]
  have hk : 0 < (c * det (of ![l, r]) - 2 * s * det (of ![A *ᵥ l, r])) * det (of ![l, r]) := by
    rcases lt_or_gt_of_ne hlr with h | h
    · rw [abs_of_neg h] at hlt
      exact mul_pos_of_neg_of_neg (by nlinarith [neg_abs_le (det (of ![A *ᵥ l, r]))]) h
    · rw [abs_of_pos h] at hlt
      exact mul_pos (by nlinarith [le_abs_self (det (of ![A *ᵥ l, r]))]) h
  nlinarith [mul_pos (mul_pos hs (neg_pos.2 hr)) hk]

end Teichmuller.Penner
