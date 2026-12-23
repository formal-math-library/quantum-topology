/-
The gradient of the Seiberg-Witten functional for fields with a multiplier of gauge fixing.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Orbits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.Exact
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Solvable
import Canon.Lemmas.SeibergWitten.LargeField.Setting

/-!
# Multipliers of gauge fixing

A perturbation by fields without divergence is invariant under gauge transformations. So the
gradient is orthogonal to the gauge orbits, and it is not larger than its sum with a vector along
the orbit.

## Main results

* `SeibergWitten.VortexLine.meanNorm_gradient_le`: this estimate.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField
open FarTopology.InstantonClosed (FrameFields meanNorm)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b c : Y → Fin 3 → ℝ} {x : MonopoleFloer.Field Y}
  {ξ : Y → ℝ} [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A one-form without divergence is orthogonal to the gauge orbits. -/
theorem fieldInner_orbitDirection_of_codifferential_eq_zero
    (hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c)
    (hc0 : ∀ y, FrameHodge.codifferential he (fun k x => c x k) y = 0)
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ) : fieldInner e (c, 0) (orbitDirection he u x ξ) = 0 := by
  have h1 := (integral_sum_frameDeriv_mul_eq_neg he
    (fun i => (contMDiff_pi_space.1 hc i).of_le (by simp)) hξ (.of_compactSpace ξ)).2
  have h2 (y : Y) : ∑ i, (frameDeriv e i (fun z => c z i) y + frameDivergence he i y * c y i) = 0 :=
    neg_eq_zero.1 (hc0 y)
  simp only [h2, mul_zero, integral_zero, neg_zero] at h1
  have h3 (y : Y) : ⟪(c, (0 : Y → ℍ[ℝ])).2 y, (orbitDirection he u x ξ).2 y⟫ +
      1 / 4 * ∑ k, (c, (0 : Y → ℍ[ℝ])).1 y k * (orbitDirection he u x ξ).1 y k =
      -(1 / 2) * ∑ k, frameDeriv e k ξ y * c y k := by
    simp only [orbitDirection, Pi.zero_apply, inner_zero_left, Fin.sum_univ_three]
    ring
  rw [fieldInner, integral_congr_ae (ae_of_all _ h3), integral_const_mul, h1, mul_zero]

/-- **The gradient** is at most its sum with a vector along the gauge orbit. -/
theorem meanNorm_gradient_le (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ y, u y ≠ 0)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hv0 : ∀ y, FrameHodge.codifferential he (fun k x => v x k) y = 0)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hb0 : ∀ y, FrameHodge.codifferential he (fun k x => b x k) y = 0)
    (hx : IsSmoothField x) (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ) (r : ℝ) :
    meanNorm e (extendedSection (0, gradient he u (perturbation v b r) x)) ≤
      meanNorm e (extendedSection
        (0, gradient he u (perturbation v b r) x + orbitDirection he u x ξ)) := by
  have hdir := contMDiff_direction he u hu hu0
  have hc : IsSmoothField (perturbation v b r x) :=
    ⟨((contDiff_const_smul r).contMDiff.comp hv).sub hb, contMDiff_const⟩
  have hO := isSmoothField_orbitDirection (he := he) hξ hdir hx
  have hG0 := isSmoothField_gradient he hdir hx
  have hG : IsSmoothField (gradient he u (perturbation v b r) x) := by
    rw [gradient_eq_add]
    exact ⟨hG0.1.add hc.1, hG0.2.add hc.2⟩
  have h0 : fieldInner e (gradient he u (perturbation v b r) x) (orbitDirection he u x ξ) = 0 := by
    rw [gradient_eq_add, fieldInner_add_left he hG0 hc hO,
      fieldInner_gradient_zero_orbitDirection hξ hu hu0 hx, zero_add]
    refine fieldInner_orbitDirection_of_codifferential_eq_zero hc.1 (fun y => ?_) hξ
    have h1 := codifferential_comb (he := he) (x := y)
      (fun k => (contMDiff_pi_space.1 hv k).mdifferentiableAt (by simp))
      (fun k => (contMDiff_pi_space.1 hb k).mdifferentiableAt (by simp)) r (-1)
    rw [hv0, hb0, mul_zero, mul_zero, add_zero] at h1
    simpa only [perturbation, sub_eq_add_neg, neg_one_mul] using h1
  let G : FrameFields he SpinorPair := .mk he _ (contMDiff_extendedSection
    (w := (0, gradient he u (perturbation v b r) x)) ⟨contMDiff_const, hG⟩)
  let O : FrameFields he SpinorPair := .mk he _
    (contMDiff_extendedSection (w := (0, orbitDirection he u x ξ)) ⟨contMDiff_const, hO⟩)
  have h1 : ⟪G, O⟫ = 0 := by
    rw [FrameFields.inner_def, ← h0, fieldInner]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change ⟪extendedSection _ y, extendedSection _ y⟫ = _
    rw [inner_extendedSection]
    simp
  have h2 : ‖G‖ ≤ ‖G + O‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_add_sq_real, h1]
    nlinarith [sq_nonneg ‖O‖]
  rw [FrameFields.norm_eq, FrameFields.norm_eq] at h2
  refine h2.trans_eq (congrArg (meanNorm e) ?_)
  change extendedSection _ + extendedSection _ = _
  rw [← map_add, Prod.mk_add_mk, add_zero]

end SeibergWitten.VortexLine
