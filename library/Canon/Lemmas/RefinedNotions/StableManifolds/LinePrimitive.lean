/-
Primitives of functions that depend on a parameter or decay.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.DecayingPrimitive

/-!
# Primitives of functions on the line

## Main results

* `RefinedNotions.hasDerivAt_primitive`: primitives of functions that depend on a parameter.
* `RefinedNotions.exists_primitive_limits`: primitives of functions that decay exponentially converge
  exponentially.
-/

open Set MeasureTheory
open FurtherProofs.InstantonKnot (norm_integral_Ioi_le)
open scoped ContDiff

namespace RefinedNotions

/-- The derivative of a primitive in a parameter. -/
theorem hasDerivAt_primitive {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {a' : ℝ → ℝ} {r : ℝ}
    (h : ∀ τ, HasDerivAt (fun r => a (r, τ)) (a' τ) r) (t : ℝ) :
    HasDerivAt (fun r => ∫ τ in 0..t, a (r, τ)) (∫ τ in 0..t, a' τ) r := by
  have h1 (τ : ℝ) : (fderiv ℝ a (r, τ)).comp (.inl ℝ ℝ ℝ) 1 = a' τ :=
    (((ha.differentiable (by simp) (r, τ)).hasFDerivAt.comp r
      (hasFDerivAt_prodMk_left r τ)).hasDerivAt).unique (h τ)
  have h2 := (ParametricInterval.hasFDerivAt_integral (a := 0) (b := t) isOpen_univ
    ((ha.of_le (by simp)).contDiffOn) (mem_univ r)).hasDerivAt
  have h3 : Continuous fun τ => (fderiv ℝ a (r, τ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
    ((ha.continuous_fderiv (by simp)).comp (by fun_prop : Continuous fun τ : ℝ => (r, τ))).clm_comp
      continuous_const
  rw [ContinuousLinearMap.intervalIntegral_apply (h3.intervalIntegrable _ _)] at h2
  simpa only [h1] using h2

/-- **Primitives of decaying functions** have limits at both ends. -/
theorem exists_primitive_limits {a : ℝ → ℝ} (ha : Continuous a) {C μ : ℝ} (hμ : 0 < μ)
    (h : ∀ t, |a t| ≤ C * Real.exp (-μ * |t|)) : ∃ α β : ℝ, ∀ t,
      (t ≤ 0 → |(∫ τ in 0..t, a τ) - α| ≤ C / μ * Real.exp (μ * t)) ∧
        (0 ≤ t → |(∫ τ in 0..t, a τ) - β| ≤ C / μ * Real.exp (-μ * t)) := by
  have key {a : ℝ → ℝ} (ha : Continuous a) (h : ∀ t, |a t| ≤ C * Real.exp (-μ * |t|)) :
      ∃ β : ℝ, ∀ t, 0 ≤ t → |(∫ τ in 0..t, a τ) - β| ≤ C / μ * Real.exp (-μ * t) := by
    have h1 (t : ℝ) (ht : 0 ≤ t) : ‖a t‖ ≤ C * Real.exp (-μ * t) := by
      simpa [abs_of_nonneg ht] using h t
    have h2 (t : ℝ) (ht : 0 ≤ t) : IntegrableOn a (Ioi t) :=
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hμ) t).const_mul C).mono'
        ha.aestronglyMeasurable.restrict ((ae_restrict_mem measurableSet_Ioi).mono
          fun s hs => h1 s (ht.trans (le_of_lt hs)))
    refine ⟨∫ τ in Ioi 0, a τ, fun t ht => ?_⟩
    rw [← intervalIntegral.integral_interval_add_Ioi (h2 0 le_rfl) (h2 t ht), sub_add_cancel_left,
      abs_neg]
    exact norm_integral_Ioi_le hμ h1 ht
  obtain ⟨β, hβ⟩ := key ha h
  obtain ⟨α, hα⟩ := key (a := fun t => a (-t)) (by fun_prop) fun t => by simpa using h (-t)
  refine ⟨-α, β, fun t => ⟨fun ht => ?_, hβ t⟩⟩
  have h1 := hα (-t) (neg_nonneg.2 ht)
  rw [intervalIntegral.integral_comp_neg, neg_neg, neg_zero, intervalIntegral.integral_symm,
    ← abs_neg] at h1
  simpa [add_comm] using h1

end RefinedNotions
