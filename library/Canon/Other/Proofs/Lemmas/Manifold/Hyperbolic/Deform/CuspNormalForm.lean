import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.BentCusp
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The normal form of a deformed cusp

Two commuting matrices near the translations by `1` and `τ`, the first of trace
`2 cosh (c / 2)`, are conjugate by one matrix to the holonomies of `1` and of a number near `τ`
in the bent cusp with parameter `c`. The conjugator and the number depend analytically on the two
matrices and on `c`, and the number does not change when `c` changes sign.

## Main results

* `Canon.CuspNormalForm.exists_conjugator_shape`
* `Canon.CuspNormalForm.eventually_normalForm`
* `Canon.CuspNormalForm.cuspShape_neg`
-/

noncomputable section

open Complex Filter Topology
open scoped MatrixGroups

namespace Canon.CuspNormalForm

open UpperHalfSpace3 LatticeCusp

/-- The function `(exp (x / 2) - exp (-x / 2)) / x`, completed at `0`. -/
def halfSinhSlope (x : ℂ) : ℂ := expSlope x * exp (-(x / 2))

/-- `x` times the half-sinh slope is `exp (x / 2) - exp (-x / 2)`. -/
theorem mul_halfSinhSlope (x : ℂ) :
    x * halfSinhSlope x = exp (x / 2) - exp (-(x / 2)) := by
  rw [halfSinhSlope, ← mul_assoc, mul_expSlope, sub_mul, one_mul, ← exp_add]
  ring_nf

/-- The half-sinh slope is one at `0`. -/
theorem halfSinhSlope_zero : halfSinhSlope 0 = 1 := by
  simp [halfSinhSlope, expSlope]

/-- The half-sinh slope is even. -/
theorem halfSinhSlope_neg (x : ℂ) : halfSinhSlope (-x) = halfSinhSlope x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [neg_zero]
  · refine mul_left_cancel₀ hx ?_
    have h := mul_halfSinhSlope (-x)
    rw [neg_div, neg_neg, neg_mul] at h
    linear_combination -h - mul_halfSinhSlope x

/-- The half-sinh slope is entire. -/
theorem analyticAt_halfSinhSlope (x : ℂ) : AnalyticAt ℂ halfSinhSlope x := by
  have hd : Differentiable ℂ expSlope := differentiableOn_univ.1
    ((Complex.differentiableOn_dslope univ_mem).2 differentiable_exp.differentiableOn)
  exact (hd.fun_mul (differentiable_exp.comp (differentiable_id.div_const 2).fun_neg)).analyticAt x

/-- The matrix of the holonomy of the translation by `n` in the bent cusp with parameter `c`. -/
def bendMatrix (c n : ℂ) : SL(2, ℂ) :=
  translationMatrix (bendBase c n) * dilationMatrix (Units.mk0 (exp (c * n / 2)) (exp_ne_zero _))

/-- The bending matrix acts as the holonomy of the bent cusp. -/
theorem bendMatrix_smul (c n : ℂ) (p : UpperHalfSpace3) :
    bendMatrix c n • p = bendIso c n p := rfl

/-- The entries of the bending matrix. -/
theorem coe_bendMatrix (c n : ℂ) : (bendMatrix c n).1 =
    !![exp (c * n / 2), n * halfSinhSlope (c * n); 0, exp (-(c * n / 2))] := by
  rw [bendMatrix, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [translationMatrix, dilationMatrix, halfSinhSlope, bendBase, exp_neg, mul_assoc]

/-- The lower triangular conjugator of a cusp matrix `M` of parameter `c`. -/
def cuspConjugator (M : SL(2, ℂ)) (c : ℂ) : SL(2, ℂ) :=
  ⟨!![1, 0; (exp (c / 2) - M.1 0 0) / M.1 0 1, 1], by simp [Matrix.det_fin_two]⟩ *
    dilationMatrix (Units.mk0 (exp (log (M.1 0 1 / halfSinhSlope c) / 2)) (exp_ne_zero _))

/-- The entries of the conjugator. -/
theorem coe_cuspConjugator (M : SL(2, ℂ)) (c : ℂ) : (cuspConjugator M c).1 =
    !![exp (log (M.1 0 1 / halfSinhSlope c) / 2), 0;
      (exp (c / 2) - M.1 0 0) / M.1 0 1 * exp (log (M.1 0 1 / halfSinhSlope c) / 2),
      exp (-(log (M.1 0 1 / halfSinhSlope c) / 2))] := by
  show !![(1 : ℂ), 0; (exp (c / 2) - M.1 0 0) / M.1 0 1, 1] * (dilationMatrix _).1 = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dilationMatrix, exp_neg]

/-- The logarithm of the longitude matrix in the frame of the conjugator, times two. -/
def cuspLength (M L : SL(2, ℂ)) (c : ℂ) : ℂ :=
  2 * log (((cuspConjugator M c)⁻¹ * L * cuspConjugator M c).1 0 0)

/-- The shape of the cusp with meridian matrix `M` of parameter `c` and longitude matrix `L`. -/
def cuspShape (M L : SL(2, ℂ)) (c : ℂ) : ℂ :=
  ((cuspConjugator M c)⁻¹ * L * cuspConjugator M c).1 0 1 / halfSinhSlope (cuspLength M L c)

variable {M L : SL(2, ℂ)} {c : ℂ}

/-- The conjugator puts the meridian into the form of the bent cusp. -/
theorem mul_cuspConjugator (hM : M.1 0 1 ≠ 0) (hS : halfSinhSlope c ≠ 0)
    (htr : M.1 0 0 + M.1 1 1 = exp (c / 2) + exp (-(c / 2))) :
    M * cuspConjugator M c = cuspConjugator M c * bendMatrix c 1 := by
  set w := log (M.1 0 1 / halfSinhSlope c) / 2 with hw
  have hE : exp w * exp w * halfSinhSlope c = M.1 0 1 := by
    rw [← exp_add, hw, add_halves, exp_log (div_ne_zero hM hS), div_mul_cancel₀ _ hS]
  have hd : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact M.2
  have hi : exp w * exp (-w) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hl : exp (c / 2) * exp (-(c / 2)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_cuspConjugator, coe_bendMatrix, mul_one,
    one_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [← hw]
  · field_simp
    ring
  · linear_combination (exp (-w)) * hE.symm + (halfSinhSlope c * exp w) * hi
  · field_simp
    linear_combination exp (c / 2) * htr - hd + hl
  · field_simp
    linear_combination (exp (-w) * M.1 0 1) * htr
      + (exp (-w) * (exp (c / 2) - M.1 0 0)) * hE.symm
      + (exp w * halfSinhSlope c * (exp (c / 2) - M.1 0 0)) * hi

/-- The conjugator puts the longitude into the form of the bent cusp. -/
theorem mul_cuspConjugator_longitude (hM : M.1 0 1 ≠ 0) (hS : halfSinhSlope c ≠ 0)
    (htr : M.1 0 0 + M.1 1 1 = exp (c / 2) + exp (-(c / 2))) (hcomm : M * L = L * M)
    (hS' : halfSinhSlope (cuspLength M L c) ≠ 0) :
    L * cuspConjugator M c = cuspConjugator M c * bendMatrix c (cuspShape M L c) ∧
      cuspLength M L c = c * cuspShape M L c := by
  set k := cuspConjugator M c with hk
  have hkM : M * k = k * bendMatrix c 1 := mul_cuspConjugator hM hS htr
  set L' := k⁻¹ * L * k with hL'
  have hB : bendMatrix c 1 * L' = L' * bendMatrix c 1 := by
    have e : bendMatrix c 1 = k⁻¹ * M * k := by rw [mul_assoc, hkM, inv_mul_cancel_left]
    rw [e, hL', show k⁻¹ * M * k * (k⁻¹ * L * k) = k⁻¹ * (M * L) * k by group, hcomm]
    group
  have h00 := congrArg (fun A : SL(2, ℂ) => A.1 0 0) hB
  have h01 := congrArg (fun A : SL(2, ℂ) => A.1 0 1) hB
  simp [Matrix.mul_apply, Fin.sum_univ_two, coe_bendMatrix] at h00 h01
  have hr : L'.1 1 0 = 0 :=
    (mul_eq_zero.1 (show halfSinhSlope c * L'.1 1 0 = 0 by linear_combination h00)).resolve_left hS
  have hq : L'.1 0 0 - L'.1 1 1 = c * L'.1 0 1 := by
    refine mul_left_cancel₀ hS ?_
    linear_combination -h01 - L'.1 0 1 * mul_halfSinhSlope c
  have hd : L'.1 0 0 * L'.1 1 1 = 1 := by
    have : L'.1 0 0 * L'.1 1 1 - L'.1 0 1 * L'.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact L'.2
    simpa [hr] using this
  have hp : L'.1 0 0 ≠ 0 := left_ne_zero_of_mul (hd.trans_ne one_ne_zero)
  set v := cuspLength M L c with hv
  have hev : exp (v / 2) = L'.1 0 0 := by
    rw [hv, cuspLength, mul_div_cancel_left₀ _ two_ne_zero, exp_log hp]
  have hev' : exp (-(v / 2)) = L'.1 1 1 := by
    rw [exp_neg, hev]; exact inv_eq_of_mul_eq_one_right hd
  have hτ : cuspShape M L c * halfSinhSlope v = L'.1 0 1 := div_mul_cancel₀ _ hS'
  have hcv : v = c * cuspShape M L c := by
    refine mul_right_cancel₀ hS' ?_
    rw [mul_halfSinhSlope, hev, hev', mul_assoc, hτ, hq]
  refine ⟨?_, hcv⟩
  have e : L' = bendMatrix c (cuspShape M L c) := by
    refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
    rw [coe_bendMatrix, ← hcv]
    fin_cases i <;> fin_cases j <;> simp [hev, hev', hτ, hr]
  rw [← e, hL']
  group

/-- Conjugating a bending matrix gives the complex lengths of the bent cusp. -/
theorem hasComplexLengths_conj (k : SL(2, ℂ)) (c n : ℂ) {f h : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3}
    (hf : ∀ p : UpperHalfSpace3, f (k • p) = k • bendMatrix c 1 • p)
    (hh : ∀ p : UpperHalfSpace3, h (k • p) = k • bendMatrix c n • p) :
    HasComplexLengths f h c (c * n) := by
  rcases eq_or_ne c 0 with rfl | hc
  · refine Or.inr ⟨rfl, zero_mul n, k, 1, n, fun p => ⟨?_, ?_⟩⟩
    · rw [hf, bendMatrix_smul, bendIso_zero]
    · rw [hh, bendMatrix_smul, bendIso_zero]
  · refine Or.inl ⟨k * translationMatrix (-c⁻¹), fun r w => ?_, fun r w => ?_⟩
    · rw [mul_smul, mul_smul, hf, bendMatrix_smul, bendIso_eq_along hc 1 r w, mul_one]
    · rw [mul_smul, mul_smul, hh, bendMatrix_smul, bendIso_eq_along hc n r w]

/-- The upper right entries of the two matrices have the ratio of the bent cusp. -/
theorem cuspShape_ratio (hM : M.1 0 1 ≠ 0) (hS : halfSinhSlope c ≠ 0)
    (htr : M.1 0 0 + M.1 1 1 = exp (c / 2) + exp (-(c / 2))) (hcomm : M * L = L * M)
    (hS' : halfSinhSlope (cuspLength M L c) ≠ 0) :
    cuspShape M L c * halfSinhSlope (c * cuspShape M L c) * M.1 0 1 =
      L.1 0 1 * halfSinhSlope c := by
  set k := cuspConjugator M c with hk
  set t := cuspShape M L c with ht
  have h1 : (M * k).1 0 1 = (k * bendMatrix c 1).1 0 1 := by
    rw [hk, mul_cuspConjugator hM hS htr]
  have h2 : (L * k).1 0 1 = (k * bendMatrix c t).1 0 1 := by
    rw [hk, ht, (mul_cuspConjugator_longitude hM hS htr hcomm hS').1]
  have k01 : k.1 0 1 = 0 := by simp [hk, coe_cuspConjugator]
  have k11 : k.1 1 1 ≠ 0 := by simp [hk, coe_cuspConjugator]
  have b1 : (bendMatrix c 1).1 0 1 = halfSinhSlope c := by simp [coe_bendMatrix]
  have bt : (bendMatrix c t).1 0 1 = t * halfSinhSlope (c * t) := by simp [coe_bendMatrix]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, k01, b1, bt,
    mul_zero, zero_mul, zero_add, add_zero] at h1 h2
  refine mul_left_cancel₀ k11 ?_
  linear_combination t * halfSinhSlope (c * t) * h1 - halfSinhSlope c * h2

/-- Numbers with imaginary parts less than `π` in absolute value and equal hyperbolic sines of
their halves are equal. -/
theorem eq_of_exp_half_sub_eq {x y : ℂ} (hx : |x.im| < Real.pi) (hy : |y.im| < Real.pi)
    (h : exp (y / 2) - exp (-(y / 2)) = exp (x / 2) - exp (-(x / 2))) : y = x := by
  rw [abs_lt] at hx hy
  have hfac : (exp (y / 2) - exp (x / 2)) * (1 + exp (-(y / 2) - x / 2)) = 0 := by
    rw [sub_mul, mul_add, mul_add, mul_one, mul_one, ← exp_add, ← exp_add,
      show y / 2 + (-(y / 2) - x / 2) = -(x / 2) by ring,
      show x / 2 + (-(y / 2) - x / 2) = -(y / 2) by ring]
    linear_combination h
  have hne : 1 + exp (-(y / 2) - x / 2) ≠ 0 := fun h0 => by
    have h' : exp (-(y / 2) - x / 2) = exp (Real.pi * I) := by
      rw [exp_pi_mul_I]; linear_combination h0
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h'
    have him := congrArg Complex.im hn
    simp at him
    have hn1 : (n : ℝ) < 0 := by nlinarith [Real.pi_pos]
    have hn2 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos]
    norm_cast at hn1 hn2
    omega
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1
    (sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_right hne))
  have him := congrArg Complex.im hn
  simp at him
  have hn1 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hn2 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos]
  norm_cast at hn1 hn2
  obtain rfl : n = 0 := by omega
  simpa using hn

/-- The shape is determined by the two matrices and the parameter up to sign. -/
theorem cuspShape_neg (hM : M.1 0 1 ≠ 0) (hS : halfSinhSlope c ≠ 0)
    (htr : M.1 0 0 + M.1 1 1 = exp (c / 2) + exp (-(c / 2))) (hcomm : M * L = L * M)
    (hS₁ : halfSinhSlope (cuspLength M L c) ≠ 0)
    (hS₂ : halfSinhSlope (cuspLength M L (-c)) ≠ 0)
    (h₁ : |(cuspLength M L c).im| < Real.pi) (h₂ : |(cuspLength M L (-c)).im| < Real.pi) :
    cuspShape M L (-c) = cuspShape M L c := by
  have htr' : M.1 0 0 + M.1 1 1 = exp (-c / 2) + exp (-(-c / 2)) := by
    rw [neg_div, neg_neg, htr]; ring
  have hS' : halfSinhSlope (-c) ≠ 0 := by rwa [halfSinhSlope_neg]
  have e₁ := cuspShape_ratio hM hS htr hcomm hS₁
  have e₂ := cuspShape_ratio hM hS' htr' hcomm hS₂
  rw [neg_mul, halfSinhSlope_neg, halfSinhSlope_neg c, ← e₁] at e₂
  have e := mul_right_cancel₀ hM e₂
  rcases eq_or_ne c 0 with rfl | hc
  · rw [neg_zero]
  rw [(mul_cuspConjugator_longitude hM hS htr hcomm hS₁).2] at h₁
  rw [(mul_cuspConjugator_longitude hM hS' htr' hcomm hS₂).2, neg_mul, neg_im, abs_neg] at h₂
  refine mul_left_cancel₀ hc (eq_of_exp_half_sub_eq h₁ h₂ ?_)
  rw [← mul_halfSinhSlope, ← mul_halfSinhSlope, mul_assoc, mul_assoc, e]

section Family

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {Mf Lf : E → SL(2, ℂ)} {cf : E → ℂ}
  {τ : ℂ}

/-- An entire function of an analytic family is analytic. -/
theorem analyticAt_comp_of_complex {F : ℂ → ℂ} {f : E → ℂ} {u : E} (hF : AnalyticAt ℂ F (f u))
    (hf : AnalyticAt 𝕜 f u) : AnalyticAt 𝕜 (fun x => F (f x)) u :=
  (hF.restrictScalars (𝕜 := 𝕜)).comp hf

/-- The conjugator of an analytic family of cusps is analytic where it starts. -/
theorem analyticAt_cuspConjugator (hM : ∀ a b, AnalyticAt 𝕜 (fun u => (Mf u).1 a b) 0)
    (hc : AnalyticAt 𝕜 cf 0) (hM0 : Mf 0 = translationMatrix 1) (hc0 : cf 0 = 0) (a b : Fin 2) :
    AnalyticAt 𝕜 (fun u => (cuspConjugator (Mf u) (cf u)).1 a b) 0 := by
  have hS : AnalyticAt 𝕜 (fun u => halfSinhSlope (cf u)) 0 :=
    analyticAt_comp_of_complex (analyticAt_halfSinhSlope _) hc
  have hq : AnalyticAt 𝕜 (fun u => (Mf u).1 0 1 / halfSinhSlope (cf u)) 0 :=
    (hM 0 1).fun_div hS (by simp [hc0, halfSinhSlope_zero])
  have hw : AnalyticAt 𝕜 (fun u => log ((Mf u).1 0 1 / halfSinhSlope (cf u)) / 2) 0 :=
    (analyticAt_comp_of_complex (analyticAt_clog
      (by simp [hM0, hc0, halfSinhSlope_zero, translationMatrix])) hq).fun_div analyticAt_const
      two_ne_zero
  have hx := analyticAt_comp_of_complex analyticAt_cexp hw
  have hy : AnalyticAt 𝕜 (fun u => (exp (cf u / 2) - (Mf u).1 0 0) / (Mf u).1 0 1) 0 :=
    ((analyticAt_comp_of_complex analyticAt_cexp
      (hc.fun_div analyticAt_const two_ne_zero)).fun_sub (hM 0 0)).fun_div (hM 0 1)
      (by simp [hM0, translationMatrix])
  simp only [coe_cuspConjugator]
  fin_cases a <;> fin_cases b
  exacts [hx, analyticAt_const, hy.fun_mul hx,
    analyticAt_comp_of_complex analyticAt_cexp hw.fun_neg]

/-- At the complete structure the conjugator is one. -/
theorem cuspConjugator_translation : cuspConjugator (translationMatrix 1) 0 = 1 := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [coe_cuspConjugator]
  fin_cases i <;> fin_cases j <;> simp [translationMatrix, halfSinhSlope_zero]

/-- At the complete structure the length is zero and the shape is the translation. -/
theorem cuspShape_translation (τ : ℂ) :
    cuspLength (translationMatrix 1) (translationMatrix τ) 0 = 0 ∧
      cuspShape (translationMatrix 1) (translationMatrix τ) 0 = τ := by
  have h : cuspLength (translationMatrix 1) (translationMatrix τ) 0 = 0 := by
    rw [cuspLength, cuspConjugator_translation, inv_one, one_mul, mul_one]
    simp [translationMatrix]
  refine ⟨h, ?_⟩
  rw [cuspShape, h, halfSinhSlope_zero, cuspConjugator_translation, inv_one, one_mul, mul_one]
  simp [translationMatrix]

/-- The length of an analytic family of cusps is analytic where it starts. -/
theorem analyticAt_cuspLength (hM : ∀ a b, AnalyticAt 𝕜 (fun u => (Mf u).1 a b) 0)
    (hL : ∀ a b, AnalyticAt 𝕜 (fun u => (Lf u).1 a b) 0) (hc : AnalyticAt 𝕜 cf 0)
    (hM0 : Mf 0 = translationMatrix 1) (hL0 : Lf 0 = translationMatrix τ) (hc0 : cf 0 = 0) :
    AnalyticAt 𝕜 (fun u => cuspLength (Mf u) (Lf u) (cf u)) 0 ∧
      AnalyticAt 𝕜 (fun u => cuspShape (Mf u) (Lf u) (cf u)) 0 := by
  have hk := analyticAt_cuspConjugator hM hc hM0 hc0
  have hki : ∀ a b, AnalyticAt 𝕜 (fun u => ((cuspConjugator (Mf u) (cf u))⁻¹).1 a b) 0 := by
    intro a b
    simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b
    exacts [hk 1 1, (hk 0 1).fun_neg, (hk 1 0).fun_neg, hk 0 0]
  have hP : ∀ a b, AnalyticAt 𝕜
      (fun u => ((cuspConjugator (Mf u) (cf u))⁻¹ * Lf u * cuspConjugator (Mf u) (cf u)).1 a b)
      0 := by
    intro a b
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact (((hki a 0).fun_mul (hL 0 0)).fun_add ((hki a 1).fun_mul (hL 1 0))).fun_mul (hk 0 b)
      |>.fun_add ((((hki a 0).fun_mul (hL 0 1)).fun_add ((hki a 1).fun_mul (hL 1 1))).fun_mul
        (hk 1 b))
  have hv : AnalyticAt 𝕜 (fun u => cuspLength (Mf u) (Lf u) (cf u)) 0 :=
    analyticAt_const.fun_mul (analyticAt_comp_of_complex (f := fun u =>
      ((cuspConjugator (Mf u) (cf u))⁻¹ * Lf u * cuspConjugator (Mf u) (cf u)).1 0 0)
      (analyticAt_clog (by
        show _ ∈ Complex.slitPlane
        rw [hM0, hL0, hc0, cuspConjugator_translation, inv_one, one_mul, mul_one]
        simp [translationMatrix])) (hP 0 0))
  exact ⟨hv, (hP 0 1).fun_div (analyticAt_comp_of_complex (analyticAt_halfSinhSlope _) hv)
    (by simp [hM0, hL0, hc0, cuspShape_translation, halfSinhSlope_zero])⟩

/-- Near the complete structure an analytic family of cusps has the normal form of the bent cusp,
with complex lengths `c` and `c` times the shape. -/
theorem eventually_normalForm (hM : ∀ a b, AnalyticAt 𝕜 (fun u => (Mf u).1 a b) 0)
    (hL : ∀ a b, AnalyticAt 𝕜 (fun u => (Lf u).1 a b) 0) (hc : AnalyticAt 𝕜 cf 0)
    (hM0 : Mf 0 = translationMatrix 1) (hL0 : Lf 0 = translationMatrix τ) (hc0 : cf 0 = 0)
    (htr : ∀ᶠ u in 𝓝 0, (Mf u).1 0 0 + (Mf u).1 1 1 = exp (cf u / 2) + exp (-(cf u / 2)))
    (hcomm : ∀ᶠ u in 𝓝 0, Mf u * Lf u = Lf u * Mf u) :
    ∀ᶠ u in 𝓝 0,
      (∀ p : UpperHalfSpace3, Mf u • cuspConjugator (Mf u) (cf u) • p =
        cuspConjugator (Mf u) (cf u) • bendMatrix (cf u) 1 • p) ∧
      (∀ p : UpperHalfSpace3, Lf u • cuspConjugator (Mf u) (cf u) • p =
        cuspConjugator (Mf u) (cf u) • bendMatrix (cf u) (cuspShape (Mf u) (Lf u) (cf u)) • p) ∧
      HasComplexLengths (IsometryEquiv.constSMul (Mf u)) (IsometryEquiv.constSMul (Lf u)) (cf u)
        (cf u * cuspShape (Mf u) (Lf u) (cf u)) := by
  obtain ⟨hv, -⟩ := analyticAt_cuspLength hM hL hc hM0 hL0 hc0
  have e1 : ∀ᶠ u in 𝓝 0, (Mf u).1 0 1 ≠ 0 :=
    (hM 0 1).continuousAt.eventually_ne (by simp [hM0, translationMatrix])
  have e2 : ∀ᶠ u in 𝓝 0, halfSinhSlope (cf u) ≠ 0 :=
    (analyticAt_comp_of_complex (analyticAt_halfSinhSlope _) hc).continuousAt.eventually_ne
      (by simp [hc0, halfSinhSlope_zero])
  have e3 : ∀ᶠ u in 𝓝 0, halfSinhSlope (cuspLength (Mf u) (Lf u) (cf u)) ≠ 0 :=
    (analyticAt_comp_of_complex (analyticAt_halfSinhSlope _) hv).continuousAt.eventually_ne
      (by simp [hM0, hL0, hc0, cuspShape_translation, halfSinhSlope_zero])
  filter_upwards [e1, e2, e3, htr, hcomm] with u h1 h2 h3 ht hcm
  have f1 : ∀ p : UpperHalfSpace3, Mf u • cuspConjugator (Mf u) (cf u) • p =
      cuspConjugator (Mf u) (cf u) • bendMatrix (cf u) 1 • p := fun p => by
    rw [← mul_smul, ← mul_smul, mul_cuspConjugator h1 h2 ht]
  have f2 : ∀ p : UpperHalfSpace3, Lf u • cuspConjugator (Mf u) (cf u) • p =
      cuspConjugator (Mf u) (cf u) • bendMatrix (cf u) (cuspShape (Mf u) (Lf u) (cf u)) • p :=
    fun p => by rw [← mul_smul, ← mul_smul, (mul_cuspConjugator_longitude h1 h2 ht hcm h3).1]
  exact ⟨f1, f2, hasComplexLengths_conj _ _ _ f1 f2⟩

/-- Near the complete structure the shape of a family is unchanged when the parameter is replaced
by its negative. -/
theorem eventually_cuspShape_neg (hM : ∀ a b, AnalyticAt 𝕜 (fun u => (Mf u).1 a b) 0)
    (hL : ∀ a b, AnalyticAt 𝕜 (fun u => (Lf u).1 a b) 0) (hc : AnalyticAt 𝕜 cf 0)
    (hM0 : Mf 0 = translationMatrix 1) (hL0 : Lf 0 = translationMatrix τ) (hc0 : cf 0 = 0)
    (htr : ∀ᶠ u in 𝓝 0, (Mf u).1 0 0 + (Mf u).1 1 1 = exp (cf u / 2) + exp (-(cf u / 2)))
    (hcomm : ∀ᶠ u in 𝓝 0, Mf u * Lf u = Lf u * Mf u) :
    ∀ᶠ u in 𝓝 0, cuspShape (Mf u) (Lf u) (-cf u) = cuspShape (Mf u) (Lf u) (cf u) := by
  obtain ⟨hv, -⟩ := analyticAt_cuspLength hM hL hc hM0 hL0 hc0
  obtain ⟨hv', -⟩ := analyticAt_cuspLength (cf := fun u => -cf u) hM hL hc.fun_neg hM0 hL0
    (by simp [hc0])
  have he : ∀ {f : E → ℂ}, ContinuousAt f 0 → f 0 = 0 →
      ∀ᶠ u in 𝓝 0, halfSinhSlope (f u) ≠ 0 ∧ |(f u).im| < Real.pi := fun {f} hf h0 => by
    refine (((analyticAt_halfSinhSlope _).continuousAt.comp hf).eventually_ne
      (by simp [h0, halfSinhSlope_zero])).and ?_
    exact ((continuous_abs.comp continuous_im).continuousAt.comp hf).eventually
      (eventually_lt_nhds (by simp [h0, Real.pi_pos]))
  filter_upwards [(hM 0 1).continuousAt.eventually_ne (show (Mf 0).1 0 1 ≠ 0 by
      simp [hM0, translationMatrix]), he hc.continuousAt hc0,
    he hv.continuousAt (by simp [hM0, hL0, hc0, cuspShape_translation]),
    he hv'.continuousAt (by simp [hM0, hL0, hc0, cuspShape_translation]), htr, hcomm]
    with u h1 h2 h3 h4 ht hcm
  exact cuspShape_neg h1 h2.1 ht hcm h3.1 h4.1 h3.2 h4.2

/-- A family of commuting matrices near the conjugates by `g` of the translations by `1` and `τ`
has near the complete structure an analytic conjugator and an analytic shape with the equations
of the bent cusp; the shape depends on the matrices and on the parameter up to sign only. -/
theorem exists_conjugator_shape (g : SL(2, ℂ))
    (hM : ∀ a b, AnalyticAt 𝕜 (fun u => (Mf u).1 a b) 0)
    (hL : ∀ a b, AnalyticAt 𝕜 (fun u => (Lf u).1 a b) 0) (hc : AnalyticAt 𝕜 cf 0)
    (hM0 : Mf 0 = g * translationMatrix 1 * g⁻¹) (hL0 : Lf 0 = g * translationMatrix τ * g⁻¹)
    (hc0 : cf 0 = 0)
    (htr : ∀ᶠ u in 𝓝 0, (Mf u).1 0 0 + (Mf u).1 1 1 = exp (cf u / 2) + exp (-(cf u / 2)))
    (hcomm : ∀ᶠ u in 𝓝 0, Mf u * Lf u = Lf u * Mf u) :
    ∃ (k : E → SL(2, ℂ)) (T : E → ℂ), (∀ a b, AnalyticAt 𝕜 (fun u => (k u).1 a b) 0) ∧
      AnalyticAt 𝕜 T 0 ∧ k 0 = g ∧ T 0 = τ ∧
      ∀ᶠ u in 𝓝 0,
        (∀ p : UpperHalfSpace3, Mf u • k u • p = k u • bendIso (cf u) 1 p) ∧
        (∀ p : UpperHalfSpace3, Lf u • k u • p = k u • bendIso (cf u) (T u) p) ∧
        HasComplexLengths (IsometryEquiv.constSMul (Mf u)) (IsometryEquiv.constSMul (Lf u)) (cf u)
          (cf u * T u) ∧
        ∀ u', Mf u' = Mf u → Lf u' = Lf u → (cf u' = cf u ∨ cf u' = -cf u) → T u' = T u := by
  set M' : E → SL(2, ℂ) := fun u => g⁻¹ * Mf u * g with hM'def
  set L' : E → SL(2, ℂ) := fun u => g⁻¹ * Lf u * g with hL'def
  have hconj : ∀ {F : E → SL(2, ℂ)}, (∀ a b, AnalyticAt 𝕜 (fun u => (F u).1 a b) 0) →
      ∀ a b, AnalyticAt 𝕜 (fun u => (g⁻¹ * F u * g).1 a b) 0 := fun hF a b => by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact (((analyticAt_const.fun_mul (hF 0 0)).fun_add (analyticAt_const.fun_mul (hF 1 0))).fun_mul
      analyticAt_const).fun_add (((analyticAt_const.fun_mul (hF 0 1)).fun_add
        (analyticAt_const.fun_mul (hF 1 1))).fun_mul analyticAt_const)
  have h0 : M' 0 = translationMatrix 1 ∧ L' 0 = translationMatrix τ := by
    simp only [hM'def, hL'def, hM0, hL0]
    constructor <;> group
  have htr' : ∀ᶠ u in 𝓝 0,
      (M' u).1 0 0 + (M' u).1 1 1 = exp (cf u / 2) + exp (-(cf u / 2)) := htr.mono fun u hu => by
    rw [← hu, ← Matrix.trace_fin_two, ← Matrix.trace_fin_two]
    simp only [hM'def, Matrix.SpecialLinearGroup.coe_mul]
    rw [Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul]
  have hcomm' : ∀ᶠ u in 𝓝 0, M' u * L' u = L' u * M' u := hcomm.mono fun u hu => by
    simp only [hM'def, hL'def]
    rw [show g⁻¹ * Mf u * g * (g⁻¹ * Lf u * g) = g⁻¹ * (Mf u * Lf u) * g by group, hu]
    group
  have hk := analyticAt_cuspConjugator (hconj hM) hc h0.1 hc0
  refine ⟨fun u => g * cuspConjugator (M' u) (cf u), fun u => cuspShape (M' u) (L' u) (cf u),
    fun a b => ?_, (analyticAt_cuspLength (hconj hM) (hconj hL) hc h0.1 h0.2 hc0).2, ?_, ?_, ?_⟩
  · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact (analyticAt_const.fun_mul (hk 0 b)).fun_add (analyticAt_const.fun_mul (hk 1 b))
  · simp only [h0.1, hc0, cuspConjugator_translation, mul_one]
  · simp only [h0.1, h0.2, hc0, (cuspShape_translation τ).2]
  filter_upwards [eventually_normalForm (hconj hM) (hconj hL) hc h0.1 h0.2 hc0 htr' hcomm',
    eventually_cuspShape_neg (hconj hM) (hconj hL) hc h0.1 h0.2 hc0 htr' hcomm'] with u hu hneg
  have f1 : ∀ p : UpperHalfSpace3, Mf u • (g * cuspConjugator (M' u) (cf u)) • p =
      (g * cuspConjugator (M' u) (cf u)) • bendMatrix (cf u) 1 • p := fun p => by
    rw [← mul_smul, show Mf u * (g * cuspConjugator (M' u) (cf u)) =
      g * (M' u * cuspConjugator (M' u) (cf u)) by simp only [hM'def]; group,
      mul_smul, mul_smul, hu.1, ← mul_smul]
  have f2 : ∀ p : UpperHalfSpace3, Lf u • (g * cuspConjugator (M' u) (cf u)) • p =
      (g * cuspConjugator (M' u) (cf u)) • bendMatrix (cf u) (cuspShape (M' u) (L' u) (cf u)) • p :=
    fun p => by
      rw [← mul_smul, show Lf u * (g * cuspConjugator (M' u) (cf u)) =
        g * (L' u * cuspConjugator (M' u) (cf u)) by simp only [hM'def, hL'def]; group,
        mul_smul, mul_smul, hu.2.1, ← mul_smul]
  refine ⟨f1, f2, hasComplexLengths_conj _ _ _ f1 f2, fun u' e1 e2 e3 => ?_⟩
  rcases e3 with e3 | e3 <;> simp only [hM'def, hL'def, e1, e2, e3]
  exact hneg

end Family

end Canon.CuspNormalForm

end
