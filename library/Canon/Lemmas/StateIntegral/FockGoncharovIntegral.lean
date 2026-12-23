/-
The quantum dilogarithm of Fock and Goncharov is the exponential of their contour integral.
-/
import Canon.Lemmas.Published5.SchwartzAction.Dilogarithm

/-!
# The contour integral of the quantum dilogarithm

## Main results

* `FurtherTheory.fockGoncharovPhi_eq_contourIntegral`: the integral formula in the strip.
* `Complex.fockGoncharovPhiLine_eq_contourIntegral`: the integral formula on the real line.
-/

open Complex MeasureTheory StateIntegral
open scoped Real

variable {ħ h : ℝ}

/-- **The integral formula of Fock and Goncharov**: in the strip `|Im z| < π (1 + ħ)` the function
`Φ^ħ(z)` is `exp (-1/4 ∫ e^(-ipz) / (sinh (πp) sinh (πħp)) dp/p)`, along every parallel to the real
axis that passes above the origin and below the other poles. -/
theorem FurtherTheory.fockGoncharovPhi_eq_contourIntegral (hħ : 0 < ħ) (h₀ : 0 < h) (h₁ : h < 1)
    (h₂ : ħ * h < 1) {z : ℂ} (hz : |z.im| < π * (1 + ħ)) :
    fockGoncharovPhi ħ z = exp (-(1 / 4) * ∫ t : ℝ, exp (-I * (t + h * I) * z) /
      (sinh (π * (t + h * I)) * sinh (π * ħ * (t + h * I)) * (t + h * I))) := by
  have hb := Real.sqrt_pos.2 hħ
  have hs := Real.mul_self_sqrt hħ.le
  have ha : 0 < π * √ħ := by positivity
  have hH : IsPhiHeight √ħ (π * √ħ * h) := by
    refine ⟨by positivity, ?_, ?_⟩ <;> rw [abs_of_pos (by positivity)]
    · linear_combination π * h₂ + π * h * hs
    · rw [mul_right_comm, mul_div_cancel_right₀ _ hb.ne']
      exact mul_lt_of_lt_one_right Real.pi_pos h₁
  have hw : |(z / (2 * π * √ħ)).im| < (√ħ + (√ħ)⁻¹) / 2 := by
    rw [Published5.SchwartzAction.abs_im_div hħ, div_lt_iff₀ (by positivity)]
    refine hz.trans_eq ?_
    field_simp
    linear_combination -hs
  have key := Measure.integral_comp_mul_left
    (fun u : ℝ => phiKernel √ħ (z / (2 * π * √ħ)) (u + (π * √ħ * h : ℝ) * I)) (π * √ħ)
  rw [abs_of_pos (inv_pos.2 ha), eq_inv_smul_iff₀ ha.ne'] at key
  rw [fockGoncharovPhi, faddeevPhi_eq_of_height hb hH (by positivity) hw, ← exp_neg, ← key,
    neg_mul, ← integral_smul, ← integral_const_mul]
  congr 3 with t
  have hb₀ : (√ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have e : ((π * √ħ * t : ℝ) : ℂ) + (π * √ħ * h : ℝ) * I = √ħ * (π * (t + h * I)) := by
    push_cast
    ring
  have e' : (√ħ : ℂ) * (√ħ * (π * (t + h * I))) = π * ħ * (t + h * I) := by
    rw [← mul_assoc, ← ofReal_mul, hs]
    ring
  have e'' : -2 * I * (z / (2 * π * √ħ)) * (√ħ * (π * (t + h * I))) = -I * (t + h * I) * z := by
    field_simp
  rw [e, phiKernel, e', e'', mul_div_cancel_left₀ _ hb₀, real_smul, ofReal_mul]
  field_simp

/-- On the real line the integral formula holds for every `z`. -/
theorem Complex.fockGoncharovPhiLine_eq_contourIntegral (hħ : 0 < ħ) (h₀ : 0 < h) (h₁ : h < 1)
    (h₂ : ħ * h < 1) (x : ℝ) :
    fockGoncharovPhiLine ħ x = exp (-(1 / 4) * ∫ t : ℝ, exp (-I * (t + h * I) * x) /
      (sinh (π * (t + h * I)) * sinh (π * ħ * (t + h * I)) * (t + h * I))) := by
  rw [← Published5.SchwartzAction.fockGoncharovPhi_ofReal hħ]
  exact FurtherTheory.fockGoncharovPhi_eq_contourIntegral hħ h₀ h₁ h₂ (by simp; positivity)
