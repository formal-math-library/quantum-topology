import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A smooth bump over a semicircle

A smooth function with support slightly longer than the diameter of a semicircle whose graph
stays in a thin half annulus outside it.

## Main results

* `Canon.exists_bump_over_semicircle`
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

/-- A smooth bump whose graph rises to just outside a semicircle and stays near it. -/
theorem exists_bump_over_semicircle {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (m : ℝ) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ (∀ t, 0 ≤ w t) ∧ (∀ t, c + δ / 4 ≤ |t - m| → w t = 0) ∧
      (∀ t, |t - m| ≤ c + δ / 4 → (t - m) ^ 2 + w t ^ 2 ≤ (c + δ / 2) ^ 2 ∧
        c ^ 2 < (t - m) ^ 2 + w t ^ 2) := by
  set R₁ := c + δ / 8
  set R₂ := c + δ / 4 with hR₂
  set R₃ := c + δ / 2 with hR₃
  set κ := R₂ ^ 2 - R₁ ^ 2
  have h12 : R₁ < R₂ := by simp only [R₁, R₂]; linarith
  have hR₁ : 0 < R₁ := by positivity
  have hκ : 0 < κ := sub_pos.2 (pow_lt_pow_left₀ h12 hR₁.le two_ne_zero)
  set ρ : ℝ → ℝ := fun t => Real.smoothTransition ((R₂ ^ 2 - (t - m) ^ 2) / κ)
  have hρ0 : ∀ t, R₂ ≤ |t - m| → ρ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by
      nlinarith [sq_abs (t - m), hR₁]) hκ.le)
  have hρ1 : ∀ t, |t - m| ≤ R₁ → ρ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div hκ).2 (by
      have := pow_le_pow_left₀ (abs_nonneg _) ht 2
      rw [sq_abs] at this
      simp only [κ]; linarith))
  refine ⟨fun t => ρ t * √(R₃ ^ 2 - (t - m) ^ 2), ?_,
    fun t => mul_nonneg (Real.smoothTransition.nonneg _) (Real.sqrt_nonneg _),
    fun t ht => by simp [hρ0 t ht], fun t ht => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun t => ?_
    have hρs : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)).div_const _)
    rcases lt_or_ge |t - m| R₃ with h | h
    · refine hρs.contDiffAt.mul ((contDiffAt_const.sub
        ((contDiffAt_id.sub contDiffAt_const).pow 2)).sqrt ?_)
      have := pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero
      rw [sq_abs] at this
      exact (sub_pos.2 this).ne'
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun s : ℝ => |s - m|)
        ).mem_nhds (show R₂ < |t - m| by simp only [R₂, R₃] at h ⊢; linarith)] with s hs
      simp [hρ0 s (le_of_lt hs)]
  · have hsq : (t - m) ^ 2 ≤ R₃ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (ht.trans (show R₂ ≤ R₃ by
        simp only [R₂, R₃]; linarith)) 2
      rwa [sq_abs] at this
    have hρle : ρ t ^ 2 ≤ 1 := pow_le_one₀ (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.2 hsq)]
    have hle := mul_le_of_le_one_left (sub_nonneg.2 hsq) hρle
    have hnn := mul_nonneg (sq_nonneg (ρ t)) (sub_nonneg.2 hsq)
    refine ⟨by linarith, ?_⟩
    rcases le_or_gt |t - m| R₁ with h | h
    · rw [hρ1 t h]
      have : c ^ 2 < R₃ ^ 2 :=
        pow_lt_pow_left₀ (by simp only [R₃]; linarith) hc.le two_ne_zero
      linarith
    · have := pow_lt_pow_left₀ h hR₁.le two_ne_zero
      rw [sq_abs] at this
      have : c ^ 2 < R₁ ^ 2 :=
        pow_lt_pow_left₀ (by simp only [R₁]; linarith) hc.le two_ne_zero
      linarith

end Canon

end
