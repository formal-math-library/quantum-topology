/-
The damping function of a perturbed isotopy.
-/
import Canon.Lemmas.Reidemeister.Smooth.MultiJet
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The damping function of a perturbed isotopy

An isotopy is perturbed only between the times `0` and `1`: `Reidemeister.Smooth.damping` is smooth,
and positive there alone.
-/

open scoped ContDiff Topology

open MeasureTheory Set Filter

noncomputable section

namespace Reidemeister.Smooth

variable {ι : Type*}

/-- The field with zero coefficients vanishes. -/
theorem pertField_zero (S D : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : pertField S D 0 x = 0 := by
  have h := pertField_smul S D 0 0 x
  rwa [zero_smul, zero_smul] at h

/-- A property which holds near a point and a property which holds almost everywhere, for a
measure which is positive on open sets, hold together at some point. -/
theorem exists_and_of_eventually_of_ae {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] {Q R : X → Prop} (x : X) (hQ : ∀ᶠ p in 𝓝 x, Q p)
    (hR : ∀ᵐ p ∂μ, R p) : ∃ p, Q p ∧ R p := by
  obtain ⟨V, hVQ, hVo, hxV⟩ := mem_nhds_iff.1 hQ
  obtain ⟨p, hpR, hpV⟩ := (Measure.dense_of_ae hR).exists_mem_open hVo ⟨x, hxV⟩
  exact ⟨p, hVQ hpV, hpR⟩

/-- The damping function of the time used for the perturbation of an isotopy: smooth, positive
between `0` and `1` and zero elsewhere. -/
def damping (u : ℝ) : ℝ :=
  expNegInvGlue u * expNegInvGlue (1 - u)

/-- The damping function is smooth. -/
theorem contDiff_damping : ContDiff ℝ ∞ damping :=
  expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

/-- The damping function vanishes exactly outside the open interval from `0` to `1`. -/
theorem damping_eq_zero_iff (u : ℝ) : damping u = 0 ↔ u ∉ Ioo (0 : ℝ) 1 := by
  simp only [damping, mul_eq_zero, expNegInvGlue.zero_iff_nonpos, mem_Ioo, not_and_or, not_lt]
  constructor <;> rintro (h | h)
  · exact Or.inl h
  · exact Or.inr (by linarith)
  · exact Or.inl h
  · exact Or.inr (by linarith)

end Reidemeister.Smooth
