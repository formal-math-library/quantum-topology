/-
The growth of Faddeev's quantum dilogarithm everywhere below its poles.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.FaddeevInversion
import Canon.Lemmas.FurtherTheorems.StateIntegral.SectorBound
import Canon.Lemmas.FurtherNotions.Agreement.FaddeevEquations

/-!
# The growth of the quantum dilogarithm below its poles

Between the real line and a line with turned up ends below the poles, the absolute value of
Faddeev's quantum dilogarithm is known up to bounded factors.  Below the real line it has zeros, but
the upper bound holds there as well.

## Main results

* `Supplements.StateIntegral.exists_norm_faddeevPhiC_le_exp`
-/

noncomputable section

open Complex

open scoped Real

namespace Supplements.StateIntegral

variable {b : ℂ} {ε δ : ℝ}

/-- **The upper bound below the poles**: between a horizontal line and a line with turned up ends
that passes below the poles the quantum dilogarithm is at most a multiple of
`exp (-2 π max (Re x, 0) Im x)`. -/
theorem exists_norm_faddeevPhiC_le_exp (hb : 0 < b.re) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (h : δ * |b.im| < b.re) (h' : ε + δ * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) (M : ℝ) :
    ∃ C : ℝ, ∀ x : ℂ, -M ≤ x.im → x.im ≤ ε + δ * |x.re| →
      ‖faddeevPhiC b x‖ ≤ Real.exp (C - 2 * π * max x.re 0 * x.im) := by
  obtain ⟨C₁, hC₁⟩ := exists_abs_log_norm_faddeevPhiC_le hb hδ.le h h'
  replace hC₁ := hC₁.self_of_nhds
  set c₀ := π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12 with hc₀
  -- the rest of the region is compact
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, ∀ x ∈ Set.Icc (-(M / δ)) (M / δ) ×ℂ Set.Icc (-M) 0,
      ‖faddeevPhiC b x‖ ≤ C₂ :=
    (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn fun x hx =>
      (FurtherNotions.differentiableAt_faddeevPhiC_right hb
        (ne_pole hb hδ.le h h' (hx.2.2.trans (by positivity)))).continuousAt.continuousWithinAt
  refine ⟨max C₁ (max (C₁ + c₀.re) C₂), fun x hx hx' => ?_⟩
  rcases le_or_gt 0 x.im with h0 | h0
  · have h1 := norm_pos_iff.2 (faddeevPhiC_ne_zero hb hδ.le h h' h0 hx')
    rw [← Real.exp_log h1]
    refine Real.exp_le_exp.2 ?_
    linarith [(abs_le.1 (hC₁ x h0 hx')).2, le_max_left C₁ (max (C₁ + c₀.re) C₂)]
  rcases le_or_gt M (δ * |x.re|) with hM | hM
  · -- the inversion formula
    have h1 : 0 ≤ (-x).im := by simpa using h0.le
    have h2 : (-x).im ≤ ε + δ * |(-x).re| := by
      rw [neg_im, neg_re, abs_neg]
      linarith
    have h3 := norm_pos_iff.2 (faddeevPhiC_ne_zero hb hδ.le h h' h1 h2)
    have h4 : faddeevPhiC b x = (faddeevPhiC b (-x))⁻¹ * exp (c₀ + π * I * x ^ 2) := by
      rw [FurtherTheorems.StateIntegral.inv_faddeevPhiC hb, neg_neg, neg_sq, exp_add, mul_assoc,
        inv_mul_cancel₀ (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)), mul_one]
    have h5 : (π * I * x ^ 2).re = -(2 * π * x.re * x.im) := by
      simp [sq]
      ring
    have h6 : max (-x.re) 0 + x.re = max x.re 0 := by
      rw [← max_add_add_right, neg_add_cancel, zero_add, max_comm]
    have h7 := (abs_le.1 (hC₁ (-x) h1 h2)).1
    rw [neg_re, neg_im] at h7
    rw [h4, norm_mul, norm_inv, norm_exp, ← Real.exp_log h3, ← Real.exp_neg, ← Real.exp_add, add_re,
      h5, ← h6]
    refine Real.exp_le_exp.2 ?_
    linarith [(le_max_left (C₁ + c₀.re) C₂).trans (le_max_right C₁ _)]
  · have h1 : |x.re| ≤ M / δ := by
      rw [le_div_iff₀' hδ]
      exact hM.le
    have h2 : 0 ≤ 2 * π * max x.re 0 * -x.im :=
      mul_nonneg (mul_nonneg Real.two_pi_pos.le (le_max_right _ _)) (by linarith)
    calc ‖faddeevPhiC b x‖ ≤ C₂ := hC₂ x ⟨abs_le.1 h1, hx, h0.le⟩
      _ ≤ Real.exp C₂ := by linarith [Real.add_one_le_exp C₂]
      _ ≤ _ := Real.exp_le_exp.2 (by
        linarith [(le_max_right (C₁ + c₀.re) C₂).trans (le_max_right C₁ _)])

end Supplements.StateIntegral

end
