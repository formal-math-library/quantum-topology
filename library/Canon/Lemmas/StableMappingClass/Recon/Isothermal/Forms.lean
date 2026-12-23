/-
The dilatation of a positive quadratic form on the plane.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Positive forms on the plane and their dilatations

A positive symmetric form on the plane is a positive multiple of `|v + μ v̄|²` for exactly one `μ`
of length less than one, its dilatation, and `μ` depends smoothly on the form.

## Main definitions

* `StableMappingClass.Recon.formDilatation`: the dilatation of a form.

## Main results

* `StableMappingClass.Recon.form_eq_scale_mul`: the form from its dilatation.
* `StableMappingClass.Recon.formDilatation_eq_of_form_eq`: uniqueness.
* `StableMappingClass.Recon.exists_eq_mul_shear`: the positive linear maps inducing a form.
-/

noncomputable section

open Complex
open StableMappingClass.Moduli (wirtinger wirtingerBar det_fderiv fderiv_apply_eq)
open scoped ComplexConjugate ContDiff

namespace StableMappingClass.Recon

variable (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)

/-- The square root of the determinant of a form. -/
def formRootDet : ℝ :=
  √(B 1 1 * B I I - B 1 I ^ 2)

/-- The denominator `E + G + 2√(EG - F²)` of the dilatation. -/
def formTotal : ℝ :=
  B 1 1 + B I I + 2 * formRootDet B

/-- The dilatation `(E - G + 2iF) / (E + G + 2√(EG - F²))` of a form. -/
def formDilatation : ℂ :=
  (formTotal B)⁻¹ • ((B 1 1 - B I I : ℝ) + (2 * B 1 I : ℝ) * I)

variable {B}

/-- The determinant of a positive form is positive. -/
theorem form_det_pos (hs : ∀ u v, B u v = B v u) (hp : ∀ v, v ≠ 0 → 0 < B v v) :
    0 < B 1 1 ∧ 0 < B I I ∧ 0 < B 1 1 * B I I - B 1 I ^ 2 := by
  have hE := hp 1 one_ne_zero
  refine ⟨hE, hp I I_ne_zero, ?_⟩
  have hne : B 1 I • (1 : ℂ) - B 1 1 • I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have h := hp _ hne
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hs I 1] at h
  by_contra h'
  nlinarith

/-- The parts of the dilatation. -/
theorem formDilatation_re_im : (formDilatation B).re = (formTotal B)⁻¹ * (B 1 1 - B I I) ∧
    (formDilatation B).im = (formTotal B)⁻¹ * (2 * B 1 I) := by
  simp [formDilatation]

/-- The dilatation of a positive form has length less than one. -/
theorem norm_formDilatation_lt_one (hs : ∀ u v, B u v = B v u) (hp : ∀ v, v ≠ 0 → 0 < B v v) :
    ‖formDilatation B‖ < 1 := by
  obtain ⟨hE, hG, hD⟩ := form_det_pos hs hp
  have hr : formRootDet B * formRootDet B = B 1 1 * B I I - B 1 I ^ 2 := Real.mul_self_sqrt hD.le
  have hr0 : 0 < formRootDet B := Real.sqrt_pos.2 hD
  have hT : 0 < formTotal B := by unfold formTotal; linarith
  have h2 : normSq (formDilatation B) < 1 := by
    rw [normSq_apply, formDilatation_re_im.1, formDilatation_re_im.2]
    have : (formTotal B)⁻¹ ^ 2 * ((B 1 1 - B I I) ^ 2 + (2 * B 1 I) ^ 2) < 1 := by
      rw [inv_pow, inv_mul_lt_iff₀ (by positivity), mul_one]
      unfold formTotal
      nlinarith [mul_pos hE hr0, mul_pos hG hr0, hr]
    linarith
  rw [normSq_eq_norm_sq] at h2
  nlinarith [norm_nonneg (formDilatation B)]

/-- A form on the plane is determined by three values. -/
theorem form_eq_of_values (hs : ∀ u v, B u v = B v u) (u v : ℂ) :
    B u v = u.re * v.re * B 1 1 + (u.re * v.im + u.im * v.re) * B 1 I + u.im * v.im * B I I := by
  conv_lhs => rw [← re_add_im u, ← re_add_im v, ← real_smul, ← real_smul,
    show ((u.re : ℂ)) = u.re • (1 : ℂ) by simp, show ((v.re : ℂ)) = v.re • (1 : ℂ) by simp]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hs I 1]
  ring

/-- **A positive form is a multiple of the pullback of the square by `v ↦ v + μ v̄`.** -/
theorem form_eq_scale_mul (hs : ∀ u v, B u v = B v u) (hp : ∀ v, v ≠ 0 → 0 < B v v) :
    0 < formTotal B ∧ ∀ u v, B u v = formTotal B / 4 *
      (conj (u + formDilatation B * conj u) * (v + formDilatation B * conj v)).re := by
  obtain ⟨hE, hG, hD⟩ := form_det_pos hs hp
  have hr : formRootDet B * formRootDet B = B 1 1 * B I I - B 1 I ^ 2 := Real.mul_self_sqrt hD.le
  have hT : 0 < formTotal B := by
    unfold formTotal
    linarith [Real.sqrt_nonneg (B 1 1 * B I I - B 1 I ^ 2),
      show formRootDet B = √(B 1 1 * B I I - B 1 I ^ 2) from rfl]
  refine ⟨hT, fun u v => ?_⟩
  rw [form_eq_of_values hs u v]
  simp only [map_add, map_mul, conj_conj, mul_re, mul_im, add_re, add_im, conj_re, conj_im,
    formDilatation_re_im.1, formDilatation_re_im.2]
  field_simp
  unfold formTotal
  linear_combination (norm := ring_nf) -4 * (u.re * v.re + u.im * v.im) * hr

/-- **The dilatation is determined by the form.** -/
theorem formDilatation_eq_of_form_eq {c : ℝ} {μ : ℂ} (hc : 0 < c) (hμ : ‖μ‖ < 1)
    (h : ∀ u v, B u v = c * (conj (u + μ * conj u) * (v + μ * conj v)).re) :
    formDilatation B = μ := by
  have hm : 0 < 1 - (μ.re * μ.re + μ.im * μ.im) := by
    have : normSq μ < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg μ]
    rw [normSq_apply] at this
    linarith
  have e11 : B 1 1 = c * ((1 + μ.re) ^ 2 + μ.im ^ 2) := by
    rw [h]; congr 1; simp; ring
  have eII : B I I = c * ((1 - μ.re) ^ 2 + μ.im ^ 2) := by
    rw [h]; congr 1; simp; ring
  have e1I : B 1 I = c * (2 * μ.im) := by
    rw [h]; congr 1; simp; ring
  have hr : formRootDet B = c * (1 - (μ.re * μ.re + μ.im * μ.im)) := by
    rw [formRootDet, e11, eII, e1I, show c * ((1 + μ.re) ^ 2 + μ.im ^ 2) *
      (c * ((1 - μ.re) ^ 2 + μ.im ^ 2)) - (c * (2 * μ.im)) ^ 2 =
        (c * (1 - (μ.re * μ.re + μ.im * μ.im))) ^ 2 by ring, Real.sqrt_sq (mul_pos hc hm).le]
  have hT : formTotal B = 4 * c := by rw [formTotal, hr, e11, eII]; ring
  refine Complex.ext ?_ ?_
  · rw [formDilatation_re_im.1, hT, e11, eII]; field_simp; ring
  · rw [formDilatation_re_im.2, hT, e1I]; field_simp; ring

/-- **The dilatation depends smoothly on the form.** -/
theorem contDiffAt_formDilatation (hs : ∀ u v, B u v = B v u) (hp : ∀ v, v ≠ 0 → 0 < B v v) :
    ContDiffAt ℝ ∞ formDilatation B := by
  obtain ⟨hE, hG, hD⟩ := form_det_pos hs hp
  have hv : ∀ u v : ℂ, ContDiffAt ℝ ∞ (fun B' : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => B' u v) B := fun u v =>
    ((contDiffAt_id.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  have hT : ContDiffAt ℝ ∞ formTotal B :=
    ((hv 1 1).add (hv I I)).add (contDiffAt_const.mul
      ((((hv 1 1).mul (hv I I)).sub ((hv 1 I).pow 2)).sqrt hD.ne'))
  have hnum : ContDiffAt ℝ ∞ (fun B' : ℂ →L[ℝ] ℂ →L[ℝ] ℝ =>
      ((B' 1 1 - B' I I : ℝ) : ℂ) + (2 * B' 1 I : ℝ) * I) B :=
    (ofRealCLM.contDiff.contDiffAt.comp B ((hv 1 1).sub (hv I I))).add
      ((ofRealCLM.contDiff.contDiffAt.comp B (contDiffAt_const.mul (hv 1 I))).mul contDiffAt_const)
  exact (hT.inv (form_eq_scale_mul hs hp).1.ne').smul hnum

/-- **A positive linear map inducing a multiple of a form** is a complex multiple of `v ↦ v + μ v̄`
for the dilatation `μ` of the form. -/
theorem exists_eq_mul_shear {A : ℂ →L[ℝ] ℂ} (hA : 0 < A.det) {c : ℝ} (hc : 0 < c)
    (h : ∀ u v, B u v = c * (conj (A u) * A v).re) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ v, A v = a * (v + formDilatation B * conj v) := by
  have hval : ∀ v, A v = wirtinger A 0 * v + wirtingerBar A 0 * conj v := fun v => by
    rw [← fderiv_apply_eq, A.fderiv]
  have hdet : normSq (wirtingerBar A 0) < normSq (wirtinger A 0) := by
    rw [← A.fderiv (x := (0 : ℂ)), det_fderiv] at hA
    linarith
  set a := wirtinger A 0
  set b := wirtingerBar A 0
  have ha : a ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hdet
    exact hdet.not_ge (normSq_nonneg _)
  have hA' : ∀ v, A v = a * (v + b / a * conj v) := fun v => by
    rw [hval, mul_add, ← mul_assoc, mul_div_cancel₀ _ ha]
  refine ⟨a, ha, fun v => ?_⟩
  have hμ : ‖b / a‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 ha)]
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at hdet
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hdet
  rw [hA', formDilatation_eq_of_form_eq (mul_pos hc (normSq_pos.2 ha)) hμ fun u v => ?_]
  rw [h, hA', hA', map_mul, mul_mul_mul_comm, ← normSq_eq_conj_mul_self, re_ofReal_mul, mul_assoc]

end StableMappingClass.Recon
