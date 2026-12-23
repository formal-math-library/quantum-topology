/-
A function that is smooth in each of two variables and not continuous in both together.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Separate smoothness

The function `a x / (a² + x²)`, zero at the origin, is smooth in each variable, and its value on
the diagonal away from the origin is `1/2`; so it is not continuous.

## Main results

* `QuantisationTheory.contDiff_separately`, `QuantisationTheory.not_continuous_separately`.
-/

open scoped ContDiff

noncomputable section

namespace QuantisationTheory

/-- The function `a x / (a² + x²)` is smooth in each variable separately. -/
theorem contDiff_separately (a : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ => ((a * x / (a ^ 2 + x ^ 2) : ℝ) : ℂ)) ∧
      ContDiff ℝ ∞ (fun x : ℝ => ((x * a / (x ^ 2 + a ^ 2) : ℝ) : ℂ)) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [contDiff_const]
  · have h : 0 < a ^ 2 := by positivity
    exact ⟨Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).div
        (contDiff_const.add (contDiff_id.pow 2)) fun x => by positivity),
      Complex.ofRealCLM.contDiff.comp ((contDiff_id.mul contDiff_const).div
        ((contDiff_id.pow 2).add contDiff_const) fun x => by positivity)⟩

/-- It is not continuous in the two variables together. -/
theorem not_continuous_separately :
    ¬ Continuous fun z : ℝ × ℝ => ((z.1 * z.2 / (z.1 ^ 2 + z.2 ^ 2) : ℝ) : ℂ) := fun h => by
  have hc : Continuous fun t : ℝ => ((t * t / (t ^ 2 + t ^ 2) : ℝ) : ℂ) :=
    h.comp (show Continuous fun t : ℝ => (t, t) by fun_prop)
  have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have h1 : Filter.Tendsto (fun t : ℝ => ((t * t / (t ^ 2 + t ^ 2) : ℝ) : ℂ))
      (nhdsWithin 0 {0}ᶜ) (nhds (((1 / 2 : ℝ)) : ℂ)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) => by
      congr 1
      field_simp
      ring)
  simpa using tendsto_nhds_unique h0 h1

end QuantisationTheory

end
