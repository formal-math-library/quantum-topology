/-
Static pairs that are near a start over a part of a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyMeans
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyOver
import Canon.Lemmas.SeibergWitten.VortexSurface.SameFrames
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCurve

/-!
# Pairs near a start over a part, in another frame

Let a static pair be near an approximate solution with thin vortices over a part of a
three-manifold, which contains the vortices. If we cut off the difference near the border of the
part, then the pair is near another approximate solution, which is the same near the vortices. The
frame may be another one off the part.

## Main results

* `SeibergWitten.VortexSurface.IsNearbyOver.exists_isNearbyMean`: the other solution.
* `SeibergWitten.VortexSurface.WideCurve.IsNear.of_isSameOn`: it is near the same vortices.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e e₁ : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he₁ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₁ univ}
  {u₁ : (y : Y) → TangentSpace (𝓡 3) y} {U : Set Y}

/-- The norm with exponent four of a field that is cut off where the frames change. -/
private theorem windowFour_smul_le [T2Space Y] [CompactSpace Y]
    (hU : IsSameOn he he₁ u u₁ 0 0 U) {χ : Y → ℝ} (hχ : Continuous χ)
    (hχ1 : ∀ y, χ y ∈ Icc (0 : ℝ) 1) (hχU : ∀ y ∉ U, χ y = 0) {V : Y → SpinorPair}
    (hV : Continuous V) (s : ℝ) :
    windowFour e₁ (fun _ y => χ y • V y) s ≤ windowFour e (fun _ => V) s := by
  have := isFiniteMeasure_frameVolume he
  have := isFiniteMeasure_frameVolume he₁
  have h1 : ((volume : Measure ℝ).prod (frameVolume e)).restrict (Icc s (s + 1) ×ˢ U) =
      (volume.prod (frameVolume e₁)).restrict (Icc s (s + 1) ×ˢ U) := by
    rw [← Measure.prod_restrict, ← Measure.prod_restrict, hU.restrict_eq subset_rfl]
  have h2 : Icc s (s + 1) ×ˢ U ⊆ Icc s (s + 1) ×ˢ univ := prod_mono subset_rfl (subset_univ U)
  have h3 {f : Y → SpinorPair} (hf : Continuous f) : IntegrableOn (fun p : ℝ × Y => ‖f p.2‖ ^ 4)
      (Icc s (s + 1) ×ˢ univ) (volume.prod (frameVolume e)) :=
    (by fun_prop : Continuous fun p : ℝ × Y => ‖f p.2‖ ^ 4).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_univ)
  have h4 := h3 (hχ.smul hV)
  have h5 : ∫ p in Icc s (s + 1) ×ˢ univ, ‖χ p.2 • V p.2‖ ^ 4 ∂(volume.prod (frameVolume e₁)) =
      ∫ p in Icc s (s + 1) ×ˢ U, ‖χ p.2 • V p.2‖ ^ 4 ∂(volume.prod (frameVolume e₁)) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Icc.prod .univ) h2
      fun p hp => by simp [hχU p.2 fun h => hp.2 ⟨hp.1.1, h⟩]
  have h6 : ∫ p in Icc s (s + 1) ×ˢ U, ‖χ p.2 • V p.2‖ ^ 4 ∂(volume.prod (frameVolume e)) ≤
      ∫ p in Icc s (s + 1) ×ˢ univ, ‖χ p.2 • V p.2‖ ^ 4 ∂(volume.prod (frameVolume e)) :=
    setIntegral_mono_set h4 (.of_forall fun p => by positivity) h2.eventuallyLE
  have h7 : ∫ p in Icc s (s + 1) ×ˢ univ, ‖χ p.2 • V p.2‖ ^ 4 ∂(volume.prod (frameVolume e)) ≤
      ∫ p in Icc s (s + 1) ×ˢ univ, ‖V p.2‖ ^ 4 ∂(volume.prod (frameVolume e)) := by
    refine setIntegral_mono h4 (h3 hV) fun p => pow_le_pow_left₀ (norm_nonneg _) ?_ 4
    rw [norm_smul, Real.norm_of_nonneg (hχ1 p.2).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 p.2).2
  rw [h1, ← h5] at h6
  exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (h6.trans h7))

/-- **A pair near a start over a part** of the manifold is near a pair that is the start where the
function `χ` is one. The frames may change where `χ` is zero. -/
theorem IsNearbyOver.exists_isNearbyMean [T2Space Y] [CompactSpace Y] {v m : Y → Fin 3 → ℝ}
    {τ τ' ρ δ : ℝ} {A φ : Y → ℍ[ℝ]} {B : Set Y} {V : Y → SpinorPair} {z : MonopoleFloer.Field Y}
    (h : IsNearbyOver he u v m τ ρ A φ B V z) (hz : IsSmoothField z)
    (hU : IsSameOn he he₁ u u₁ 0 0 U) {χ : Y → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ)
    (hχ1 : ∀ y, χ y ∈ Icc (0 : ℝ) 1) (hχU : ∀ y ∉ U, χ y = 0) (hρ : 1 ≤ ρ) (hτ : τ ≤ τ')
    (hδ : 0 ≤ δ) (hV : ∀ y, χ y ≠ 0 → ‖(V y).snd‖ ≤ δ * ρ) :
    ∃ (A' φ' : Y → ℍ[ℝ]) (V' : Y → SpinorPair), IsNearbyMean e₁ τ' δ ρ A' φ' V' z ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A' ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ' ∧
        ∀ y ∈ B, χ y = 1 → A' y = A y ∧ φ' y = φ y := by
  have hV' : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ fun y => χ y • V y := hχ.smul h.contMDiff
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => (χ y • V y).fst :=
    (WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV'
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => (χ y • V y).snd :=
    (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV'
  refine ⟨fun y => imQ (z.1 y) + 2 * star (χ y • V y).fst, fun y => z.2 y - (χ y • V y).snd,
    fun y => χ y • V y, ⟨hV', fun y => add_sub_cancel_right _ _, fun y => sub_add_cancel _ _,
      fun s => ?_, fun y => ?_⟩, ?_, hz.2.sub h2, fun y hy h3 => ?_⟩
  · refine (windowFour_smul_le hU hχ.continuous hχ1 hχU h.contMDiff.continuous s).trans
      ((h.isSlowlySmall s).1.trans (Real.rpow_le_rpow_of_exponent_le hρ (by linarith)))
  · by_cases h3 : χ y = 0
    · simp only [h3, zero_smul, WithLp.zero_snd, norm_zero]
      positivity
    · rw [WithLp.smul_snd, norm_smul, Real.norm_of_nonneg (hχ1 y).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ1 y).2).trans (hV y h3)
  · exact (imQCLM.contMDiff.comp hz.1).add
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ] 2).contMDiff.comp (contMDiff_star_quaternion h1))
  · simp only [h3, one_smul, ← h.form_eq y hy, ← h.spinor_eq y hy, sub_add_cancel,
      add_sub_cancel_right, and_self]

namespace WideCurve

variable {g : ℕ} {X X₁ : WideCurve Y g} {κ δ ρ : ℝ} {f : ℂ → ℝ} {A φ A₁ φ₁ : ℝ → Y → ℍ[ℝ]}

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- **Pairs near the vortices along a curve** in another frame: it is enough that the frames and the
pairs are the same over the region of the curve. -/
theorem IsNear.of_isSameOn (h : X.IsNear he u κ f δ ρ A φ) (hU : IsSameOn he he₁ u u₁ 0 0 U)
    (hX : X₁.v = X.v ∧ X₁.σ = X.σ ∧ X₁.P = X.P ∧ X₁.B = X.B ∧ X₁.μ = X.μ)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A₁ p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ₁ p.1 p.2)
    (hΩ : ∀ p ∈ X₁.Ω, p ∈ X.Ω ∧ p.2 ∈ U ∧ A₁ p.1 p.2 = A p.1 p.2 ∧ φ₁ p.1 p.2 = φ p.1 p.2) :
    X₁.IsNear he₁ u₁ κ f δ ρ A₁ φ₁ where
  contMDiff_form := hA
  contMDiff_spinor := hφ
  norm_sub_le p hp := by
    obtain ⟨h1, h2, h3, h4⟩ := hΩ p hp
    obtain ⟨e1, e2, e3, e4, e5⟩ := hX
    have h5 := h.norm_sub_le p h1
    simp only [vortexForm, strengthForm, pathGradient, hU.pathDeriv_eq h2, hU.pathDirac_eq h2,
      hU.direction_eq p.2 h2] at h5
    rw [h3, h4, e1, e2, e3, e4, e5]
    exact h5

end WideCurve

end SeibergWitten.VortexSurface
