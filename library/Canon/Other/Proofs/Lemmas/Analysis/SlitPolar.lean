/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Other.Proofs.Lemmas.Analysis.SlitEnds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Reparametrised polar coordinates at the ends of the plane with two slits

Polar coordinates at an end, with the angle and the depth reparametrised by maps of the line with
non-vanishing derivative, are an immersion of the plane.

## Main results

* `contDiff_slitEnd_comp`, `injective_fderiv_slitEnd_comp`
-/

open Set Function
open scoped Real ContDiff

noncomputable section

namespace Complex

private theorem slitEnd_eq_exp (l : Fin 3) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    slitEnd l r t = (![-1, 1, 0] l : ℂ) + (![1, -1, 1] l : ℂ) *
      exp (((![1, 1, -1] l : ℝ) * Real.log r : ℝ) +
        ((2 * π * (t + ![0, 0, 1 / 4] l) : ℝ) : ℂ) * I) := by
  have e : exp ((Real.log r : ℝ) : ℂ) = r := by rw [← ofReal_exp, Real.exp_log hr]
  have e' : exp ((-Real.log r : ℝ) : ℂ) = (r⁻¹ : ℝ) := by
    rw [← ofReal_exp, Real.exp_neg, Real.exp_log hr]
  fin_cases l <;> simp only [slitEnd] <;> rw [exp_add]
  · simp [-ofReal_mul, -ofReal_neg, e]
  · simp [-ofReal_mul, -ofReal_neg, e, sub_eq_add_neg]
  · simp [-ofReal_mul, -ofReal_neg, e']

variable {f g : ℝ → ℝ}

private theorem hasFDerivAt_exponent (a b : ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ y, 0 < g y) (z : ℝ × ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ => ((a * Real.log (g z.2) : ℝ) : ℂ) +
        ((2 * π * (f z.1 + b) : ℝ) : ℂ) * I)
      ((a * (deriv g z.2 / g z.2) : ℝ) • (ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) +
        (2 * π * deriv f z.1 : ℝ) • (I • (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)))) z := by
  have h1 := ((((hg.differentiable (by simp) z.2).hasDerivAt.log (hg0 z.2).ne').const_mul a
    ).comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)))
  have h2 := ((((hf.differentiable (by simp) z.1).hasDerivAt.add_const b).const_mul (2 * π)
    ).comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)))
  have h := (ofRealCLM.hasFDerivAt.comp z h1).add ((ofRealCLM.hasFDerivAt.comp z h2).mul_const I)
  refine h.congr_fderiv ?_
  ext <;> simp [mul_comm]

/-- Reparametrised polar coordinates at an end are smooth. -/
theorem contDiff_slitEnd_comp (l : Fin 3) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ y, 0 < g y) : ContDiff ℝ ∞ fun z : ℝ × ℝ => slitEnd l (g z.2) (f z.1) := by
  rw [funext fun z : ℝ × ℝ => slitEnd_eq_exp l (hg0 z.2) (f z.1)]
  exact contDiff_const.add (contDiff_const.mul (((ofRealCLM.contDiff.comp
    (contDiff_const.mul ((hg.comp contDiff_snd).log fun z => (hg0 z.2).ne'))).add
      ((ofRealCLM.contDiff.comp (contDiff_const.mul
        ((hf.comp contDiff_fst).add contDiff_const))).mul contDiff_const)).cexp))

/-- Reparametrised polar coordinates at an end are an immersion. -/
theorem injective_fderiv_slitEnd_comp (l : Fin 3) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ y, 0 < g y) (hf' : ∀ x, deriv f x ≠ 0) (hg' : ∀ y, deriv g y ≠ 0) (z : ℝ × ℝ) :
    Injective (fderiv ℝ (fun z : ℝ × ℝ => slitEnd l (g z.2) (f z.1)) z) := by
  rw [funext fun z : ℝ × ℝ => slitEnd_eq_exp l (hg0 z.2) (f z.1),
    ((((hasFDerivAt_exponent (![1, 1, -1] l) (![0, 0, 1 / 4] l) hf hg hg0 z).cexp).const_mul
      (![1, -1, 1] l : ℂ)).const_add (![-1, 1, 0] l : ℂ)).fderiv]
  rw [injective_iff_map_eq_zero]
  intro v hv
  simp only [_root_.smul_apply, smul_eq_mul] at hv
  have hc : (![1, -1, 1] l : ℂ) ≠ 0 := by fin_cases l <;> simp
  have hv' := (mul_eq_zero.1 ((mul_eq_zero.1 hv).resolve_left hc)).resolve_left (exp_ne_zero _)
  have ha : (![1, 1, -1] l : ℝ) * (deriv g z.2 / g z.2) ≠ 0 :=
    mul_ne_zero (by fin_cases l <;> simp) (div_ne_zero (hg' _) (hg0 _).ne')
  have hb : 2 * π * deriv f z.1 ≠ 0 := mul_ne_zero (by positivity) (hf' _)
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ofRealCLM_apply, smul_eq_mul, real_smul] at hv'
  generalize (![1, 1, -1] l : ℝ) * (deriv g z.2 / g z.2) = p at ha hv'
  generalize 2 * π * deriv f z.1 = q at hb hv'
  obtain ⟨h1, h2⟩ := Complex.ext_iff.1 hv'
  simp at h1 h2
  exact Prod.ext (h2.resolve_left hb) (h1.resolve_left ha)

end Complex
