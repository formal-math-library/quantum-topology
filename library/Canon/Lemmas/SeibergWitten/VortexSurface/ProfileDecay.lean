/-
The decay of a radial vortex of degree one.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Decay
import Canon.Lemmas.SeibergWitten.VortexSurface.RadialVortex

/-!
# The decay of a radial vortex

The section and the connection of a radial vortex of degree one tend exponentially to those of the
unit section.

## Main result

* `SeibergWitten.VortexLine.IsProfile.exists_decay`
-/

open Complex SeibergWitten.PlaneVortex

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ : ℝ} {g : ℂ → ℝ}

/-- **The decay of a radial vortex** of degree one, in terms of the radius. -/
theorem IsProfile.exists_decay (hg : IsProfile κ g) (hκ : 0 < κ) : ∃ c > 0, ∃ C > 0, ∀ r : ℝ,
    0 ≤ r → 0 ≤ 1 - (r * Real.exp (g r)) ^ 2 ∧
      1 - (r * Real.exp (g r)) ^ 2 ≤ C * Real.exp (-(c * r)) ∧
      |1 + r ^ 2 * VortexSurface.slope g r| ≤ C * Real.exp (-(c * r)) ∧
      Real.exp (-g r) ≤ C * (1 + r) := by
  obtain ⟨c, hc, ⟨C₁, h1⟩, h2⟩ := hg.isVortex.exists_decay hκ
  obtain ⟨C₂, h2⟩ := h2 0
  have ha {r : ℝ} (hr : 0 ≤ r) : ‖profileSection g r‖ = r * Real.exp (g r) := by
    simp [profileSection, abs_of_nonneg hr]
  have h3 {r : ℝ} (hr : 0 ≤ r) : 1 - (r * Real.exp (g r)) ^ 2 ≤ C₂ * Real.exp (-(c * r)) := by
    have h4 := h2 r
    rw [norm_iteratedFDeriv_zero, ha hr, norm_real, Real.norm_of_nonneg hr, neg_mul] at h4
    exact (le_abs_self _).trans h4
  have h4 {r : ℝ} (hr : 0 ≤ r) :
      Real.exp (g r) * |1 + r ^ 2 * VortexSurface.slope g r| ≤ C₁ * Real.exp (-(c * r)) := by
    have h5 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => ‖x 1‖) (hg.translationMode_eq r)
    have h6 := h1 r
    simp only [translationMode, norm_real, Real.norm_of_nonneg hr, PiLp.toLp_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_div, norm_ofNat, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _), neg_mul] at h5 h6
    rw [← h5]
    linarith [norm_nonneg (del (realConnection g) (profileSection g) r)]
  have hC₁ : 0 ≤ C₁ := by simpa using (norm_nonneg _).trans (h1 0)
  -- the size of the section
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ r, R ≤ r → C₂ * Real.exp (-(c * r)) < 3 / 4 := by
    have h5 : Filter.Tendsto (fun r => C₂ * Real.exp (-(c * r))) Filter.atTop (nhds (C₂ * 0)) :=
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop hc)).const_mul
        C₂)
    rw [mul_zero] at h5
    exact Filter.eventually_atTop.1 (h5.eventually_lt_const (by norm_num))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 R)
    (f := fun r : ℝ => Real.exp (-g r))
    (Real.continuous_exp.comp (hg.contDiff.continuous.comp continuous_ofReal).neg).continuousOn
  have h5 {r : ℝ} (hr : 0 ≤ r) : Real.exp (-g r) ≤ (|K| + 2) * (1 + r) := by
    rcases le_total r R with h6 | h6
    · have h7 := (le_abs_self _).trans ((hK r ⟨hr, h6⟩).trans (le_abs_self K))
      nlinarith [abs_nonneg K]
    · have h7 : 1 / 2 ≤ r * Real.exp (g r) := by
        have := h3 hr
        have := hR r h6
        nlinarith [mul_nonneg hr (Real.exp_pos (g r)).le]
      have h8 : Real.exp (g r) * Real.exp (-g r) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h9 : Real.exp (-g r) ≤ 2 * r := by
        nlinarith [Real.exp_pos (-g r), mul_le_mul_of_nonneg_right h7 (Real.exp_pos (-g r)).le]
      nlinarith [abs_nonneg K, mul_nonneg (abs_nonneg K) hr]
  -- the constants
  have h6 {r : ℝ} (hr : 0 ≤ r) :
      (1 + r) * Real.exp (-(c * r)) ≤ (1 + 2 / c) * Real.exp (-(c / 2 * r)) := by
    have h7 : Real.exp (-(c * r)) = Real.exp (-(c / 2 * r)) * Real.exp (-(c / 2 * r)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h8 : (1 + r) * Real.exp (-(c / 2 * r)) ≤ 1 + 2 / c := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have h9 := Real.add_one_le_exp (c / 2 * r)
      have h10 : r = 2 / c * (c / 2 * r) := by field_simp
      have h11 : 0 ≤ 2 / c := by positivity
      have h12 : 0 ≤ c / 2 * r := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h9 h11]
    rw [h7, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
  have hK0 : 0 ≤ (|K| + 2) * C₁ * (1 + 2 / c) := by positivity
  refine ⟨c / 2, by positivity, |C₂| + (|K| + 2) * C₁ * (1 + 2 / c) + (|K| + 2), by positivity,
    fun r hr => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [← ha hr, sub_nonneg]
    exact pow_le_one₀ (norm_nonneg _) (hg.isVortex.norm_le_one _)
  · refine (h3 hr).trans ?_
    gcongr
    · linarith [le_abs_self C₂, abs_nonneg K]
    · linarith
  · calc |1 + r ^ 2 * VortexSurface.slope g r|
        = Real.exp (-g r) * (Real.exp (g r) * |1 + r ^ 2 * VortexSurface.slope g r|) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ (|K| + 2) * (1 + r) * (C₁ * Real.exp (-(c * r))) :=
          mul_le_mul (h5 hr) (h4 hr) (by positivity) (by positivity)
      _ = (|K| + 2) * C₁ * ((1 + r) * Real.exp (-(c * r))) := by ring
      _ ≤ (|K| + 2) * C₁ * ((1 + 2 / c) * Real.exp (-(c / 2 * r))) :=
          mul_le_mul_of_nonneg_left (h6 hr) (by positivity)
      _ ≤ _ := by
          rw [← mul_assoc]
          gcongr
          linarith [abs_nonneg C₂, abs_nonneg K]
  · exact (h5 hr).trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C₂]) (by linarith))

end SeibergWitten.VortexLine
