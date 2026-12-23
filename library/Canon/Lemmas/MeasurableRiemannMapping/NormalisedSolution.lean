/-
Normalising a smooth solution of the Beltrami equation at `0` and `1`.
-/
import Canon.Lemmas.MeasurableRiemannMapping.Normalised
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.Transfer

/-!
# Normalised smooth solutions

A bijective solution of the Beltrami equation with positive Jacobian is an open map, and composing
it with the affine map that returns `0` and `1` to their places gives a normalised homeomorphism
with the same coefficient.

## Main results

* `MeasurableRiemann.isOpenMap_of_normSq_lt`.
* `MeasurableRiemann.exists_isNormalised`.
-/

open Complex Filter Function Set Topology
open StableMappingClass.Moduli

noncomputable section

namespace MeasurableRiemann

variable {F μ : ℂ → ℂ} {k : ℝ}

/-- A map with positive Jacobian everywhere is open. -/
theorem isOpenMap_of_normSq_lt (hF : ContDiff ℝ 1 F)
    (hpos : ∀ z, normSq (wirtingerBar F z) < normSq (wirtinger F z)) : IsOpenMap F :=
  isOpenMap_iff_nhds_le.2 fun z => (map_nhds_eq_of_normSq_lt hF.contDiffAt (hpos z)).ge

/-- **The normalised solution.** A bijective `C¹` solution with positive Jacobian, normalised at
`0` and `1`, is a normalised homeomorphism with the same coefficient. -/
theorem exists_isNormalised (hF : ContDiff ℝ 1 F) (hbij : Bijective F)
    (hpos : ∀ z, normSq (wirtingerBar F z) < normSq (wirtinger F z))
    (hbel : ∀ z, wirtingerBar F z = μ z * wirtinger F z) (hμ : ∀ z, ‖μ z‖ ≤ k) :
    ∃ e : ℂ ≃ₜ ℂ, (∀ z, e z = (F z - F 0) / (F 1 - F 0)) ∧ IsNormalised k e ∧
      ∀ z, wirtingerBar e z = μ z * wirtinger e z := by
  have hne : F 1 - F 0 ≠ 0 := sub_ne_zero.2 fun h => one_ne_zero (hbij.1 h)
  set c := (F 1 - F 0)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero hne
  set h₀ := (Equiv.ofBijective F hbij).toHomeomorphOfContinuousOpen hF.continuous
    (isOpenMap_of_normSq_lt hF hpos)
  set e : ℂ ≃ₜ ℂ := (h₀.trans (Homeomorph.addRight (-F 0))).trans (Homeomorph.mulLeft₀ c hc0)
  have he : ∀ z, e z = c * (F z - F 0) := fun z => by
    simp only [e, Homeomorph.trans_apply, Homeomorph.coe_mulLeft₀, Homeomorph.coe_addRight,
      sub_eq_add_neg]
    rfl
  have hw : ∀ z, wirtinger e z = c * wirtinger F z ∧
      wirtingerBar e z = c * wirtingerBar F z := fun z => by
    have hd : DifferentiableAt ℝ (fun w => F w - F 0) z :=
      (hF.differentiable one_ne_zero z).sub_const _
    have h1 := wirtinger_const_mul c hd
    rw [show (⇑e : ℂ → ℂ) = fun w => c * (F w - F 0) from funext he, h1.1, h1.2]
    simp only [wirtinger, wirtingerBar, fderiv_sub_const, and_self]
  have hbel' : ∀ z, wirtingerBar e z = μ z * wirtinger e z := fun z => by
    rw [(hw z).1, (hw z).2, hbel z]
    ring
  refine ⟨e, fun z => by rw [he, hc]; ring, ⟨?_, fun z => ?_, fun z h => ?_, ?_, ?_⟩, hbel'⟩
  · rw [show (⇑e : ℂ → ℂ) = fun w => c * (F w - F 0) from funext he]
    exact contDiff_const.mul (hF.sub contDiff_const)
  · rw [hbel' z, norm_mul]
    exact mul_le_mul_of_nonneg_right (hμ z) (norm_nonneg _)
  · rw [(hw z).1, mul_eq_zero] at h
    have := hpos z
    rw [h.resolve_left hc0, normSq_zero] at this
    linarith [normSq_nonneg (wirtingerBar F z)]
  · simp [he]
  · rw [he, hc, inv_mul_cancel₀ hne]

end MeasurableRiemann
