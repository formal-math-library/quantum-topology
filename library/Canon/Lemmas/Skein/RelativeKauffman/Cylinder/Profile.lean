/-
The relative Kauffman skein module of the cylinder: slow cut-off profiles.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Defs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Slow cut-off profiles exist

A profile `Skein.RelKauffmanCylinder.IsProfile δ X χ` is a smooth nonincreasing cut-off, equal to
`1` up to `1` and to `0` from `X` on, such that `x χ(x)` never decreases faster than at the rate
`δ`.  This file shows that profiles of every positive rate exist.

## Main results

* `Skein.RelKauffmanCylinder.IsProfile.mono_rate`,
  `Skein.RelKauffmanCylinder.IsProfile.mono_bound`: a profile stays one for a larger rate and for
  a larger bound.
* `Skein.RelKauffmanCylinder.exists_isProfile`: for every positive rate there is a profile.
-/

open scoped ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-- A profile of the rate `δ` is a profile of every larger rate. -/
theorem IsProfile.mono_rate {δ δ' X : ℝ} {χ : ℝ → ℝ} (h : IsProfile δ X χ) (hδ : δ ≤ δ') :
    IsProfile δ' X χ :=
  ⟨h.contDiff, h.one, h.zero, h.mem, h.anti, fun x => (neg_le_neg hδ).trans (h.slow x)⟩

/-- A profile which vanishes from `X` on vanishes from every larger bound on. -/
theorem IsProfile.mono_bound {δ X X' : ℝ} {χ : ℝ → ℝ} (h : IsProfile δ X χ) (hX : X ≤ X') :
    IsProfile δ X' χ :=
  ⟨h.contDiff, h.one, fun x hx => h.zero x (hX.trans hx), h.mem, h.anti, h.slow⟩

/-- The derivative of the smooth transition function is bounded. -/
theorem exists_forall_abs_deriv_smoothTransition_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C := by
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hcont : Continuous (deriv Real.smoothTransition) := hsm.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨C, hC0, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · simpa [Real.norm_eq_abs] using hC t ht
  · have h0 : deriv Real.smoothTransition t = 0 := by
      rcases lt_or_ge t 0 with h | h
      · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds h] with y hy
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
        rw [he.deriv_eq, deriv_const]
      · have h1 : 1 < t := by
          by_contra h'
          exact ht ⟨h, not_lt.1 h'⟩
        have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds h1] with y hy
          exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
        rw [he.deriv_eq, deriv_const]
    rw [h0, abs_zero]
    exact hC0

/-- **Slow profiles exist.**  For every rate `δ > 0` there is a smooth cut-off `χ`, equal
to `1` on `x ≤ 1` and to `0` on `x ≥ X`, nonincreasing with values in `[0, 1]`, such that the
derivative of `x χ(x)` is at least `-δ` everywhere: `χ x = 1 - θ (d log x)` for a smooth step `θ`
and a small `d`. -/
theorem exists_isProfile {δ : ℝ} (hδ : 0 < δ) : ∃ (X : ℝ) (χ : ℝ → ℝ), 1 < X ∧ IsProfile δ X χ := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_abs_deriv_smoothTransition_le
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  set d : ℝ := δ / (C + 1) with hd
  have hC1 : 0 < C + 1 := by linarith
  have hd0 : 0 < d := div_pos hδ hC1
  have hdC : d * C ≤ δ := by
    rw [hd, div_mul_eq_mul_div, div_le_iff₀ hC1]
    nlinarith
  -- the profile away from the origin
  set g : ℝ → ℝ := fun x => 1 - Real.smoothTransition (d * Real.log x) with hg
  set χ : ℝ → ℝ := fun x => if x ≤ 1 / 2 then 1 else g x with hχ
  have hone : ∀ x, x ≤ 1 → χ x = 1 := by
    intro x hx
    simp only [hχ]
    split_ifs with h
    · rfl
    · have hx0 : 0 < x := by linarith [not_le.1 h]
      have hlog : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx
      have : d * Real.log x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd0.le hlog
      simp [hg, Real.smoothTransition.zero_of_nonpos this]
  have hnear1 : ∀ x, x < 1 → χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    intro x hx
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact hone y (le_of_lt hy)
  have hnearg : ∀ x, 1 / 2 < x → χ =ᶠ[𝓝 x] g := by
    intro x hx
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp only [hχ]
    rw [if_neg (not_le.2 hy)]
  have hgderiv : ∀ x, 0 < x → HasDerivAt g
      (-(deriv Real.smoothTransition (d * Real.log x) * (d * x⁻¹))) x := by
    intro x hx
    have h1 : HasDerivAt (fun y => d * Real.log y) (d * x⁻¹) x :=
      (Real.hasDerivAt_log hx.ne').const_mul d
    have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (d * Real.log x))
        (d * Real.log x) :=
      (hsm.differentiable (by simp) _).hasDerivAt
    have h3 := (h2.comp x h1).const_sub 1
    exact h3
  have hmem : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := by
    intro x
    simp only [hχ]
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨by simp only [hg]; linarith [Real.smoothTransition.le_one (d * Real.log x)],
        by simp only [hg]; linarith [Real.smoothTransition.nonneg (d * Real.log x)]⟩
  refine ⟨Real.exp (1 / d), χ, ?_, ⟨?_, hone, ?_, hmem, ?_, ?_⟩⟩
  · rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by positivity)
  · -- smoothness
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge x 1 with hx | hx
    · exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq (hnear1 x hx)
    · have hx0 : x ≠ 0 := by linarith
      have hgc : ContDiffAt ℝ ∞ g x :=
        contDiffAt_const.sub (hsm.contDiffAt.comp x
          (contDiffAt_const.mul (Real.contDiffAt_log.2 hx0)))
      exact hgc.congr_of_eventuallyEq (hnearg x (by linarith))
  · -- the profile vanishes from `X` on
    intro x hx
    have hX : (1 : ℝ) < Real.exp (1 / d) := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.2 (by positivity)
    have hx1 : ¬ x ≤ 1 / 2 := by linarith
    have hx0 : 0 < x := by linarith
    have hlog : 1 / d ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx
    have h1 : 1 ≤ d * Real.log x := by
      have := mul_le_mul_of_nonneg_left hlog hd0.le
      rwa [mul_one_div_cancel hd0.ne'] at this
    simp only [hχ]
    rw [if_neg hx1]
    simp [hg, Real.smoothTransition.one_of_one_le h1]
  · -- the profile is nonincreasing
    intro x y hxy
    rcases le_or_gt x (1 / 2) with hx | hx
    · have : χ x = 1 := hone x (by linarith)
      rw [this]
      exact (hmem y).2
    · have hy : 1 / 2 < y := lt_of_lt_of_le hx hxy
      have hx' : χ x = g x := by
        simp only [hχ]
        rw [if_neg (not_le.2 hx)]
      have hy' : χ y = g y := by
        simp only [hχ]
        rw [if_neg (not_le.2 hy)]
      rw [hx', hy']
      have hlog : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
      have hmono := Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left hlog hd0.le)
      simp only [hg]
      linarith
  · -- the slow decay
    intro x
    rcases lt_or_ge x 1 with hx | hx
    · have he : (fun y => y * χ y) =ᶠ[𝓝 x] fun y => y := by
        filter_upwards [hnear1 x hx] with y hy
        rw [hy, mul_one]
      rw [he.deriv_eq]
      have : deriv (fun y : ℝ => y) x = 1 := deriv_id x
      rw [this]
      linarith
    · have hx0 : 0 < x := by linarith
      have he : (fun y => y * χ y) =ᶠ[𝓝 x] fun y => y * g y := by
        filter_upwards [hnearg x (by linarith)] with y hy
        rw [hy]
      have hprod : HasDerivAt (fun y => y * g y)
          (1 * g x + x * -(deriv Real.smoothTransition (d * Real.log x) * (d * x⁻¹))) x :=
        (hasDerivAt_id' x).mul (hgderiv x hx0)
      rw [he.deriv_eq, hprod.deriv]
      have hgx : 0 ≤ g x := by
        simp only [hg]
        linarith [Real.smoothTransition.le_one (d * Real.log x)]
      have hb := abs_le.1 (hC (d * Real.log x))
      have hcalc : (1 : ℝ) * g x +
          x * -(deriv Real.smoothTransition (d * Real.log x) * (d * x⁻¹)) =
          g x - d * deriv Real.smoothTransition (d * Real.log x) := by
        field_simp
        ring
      rw [hcalc]
      nlinarith [hb.1, hb.2]

end RelKauffmanCylinder

end Skein
