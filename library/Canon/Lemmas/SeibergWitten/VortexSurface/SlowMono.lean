/-
Smaller regions with slow directions, and larger constants.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms
import Canon.Lemmas.SeibergWitten.VortexSurface.PathMean
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowRegion

/-!
# Smaller regions with slow directions

A field that changes slowly along planes on a region does so on smaller regions and with larger
constants.

## Main results

* `SeibergWitten.VortexSurface.IsSlowAlong.mono`: slow fields.
* `SeibergWitten.VortexSurface.IsMassiveWeight.mono`: weights.
* `SeibergWitten.VortexSurface.IsSlowRegion.mono`: regions with slow directions.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : ℝ → Y → Fin 3 → ℝ} {Ω Ω' : Set (ℝ × Y)}
  {K K' ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {w : ℝ → Y → ℝ}

/-- Fields that change slowly, on smaller regions and with larger constants. -/
theorem IsSlowAlong.mono (h : IsSlowAlong he u v m Ω K ρ A φ) (hΩ : Ω' ⊆ Ω) (hK : K ≤ K')
    (hρ : 0 ≤ ρ) : IsSlowAlong he u v m Ω' K' ρ A φ := by
  have hρ' := mul_le_mul_of_nonneg_right hK hρ
  have hn {x : ℝ} (h : ℍ[ℝ]) (hx : x ≤ K * ρ * ‖h‖) : x ≤ K' * ρ * ‖h‖ :=
    hx.trans (mul_le_mul_of_nonneg_right hρ' (norm_nonneg h))
  refine ⟨fun t y hp => h.dotProduct_plane t y (hΩ hp), fun t y i j hp =>
    (h.norm_plane_le t y i j (hΩ hp)).imp hK.trans' hρ'.trans',
    fun t y hp => (h.norm_le t y (hΩ hp)).imp hρ'.trans' hρ'.trans', fun t y q hp hq => ?_,
    fun t y i hp => (h.norm_betaPart_le t y i (hΩ hp)).imp hK.trans' hρ'.trans',
    fun t y hp => (h.norm_pathDirac_le t y (hΩ hp)).trans hρ', fun t y hp =>
      (h.exists_pathCurvature_le t y (hΩ hp)).imp fun q hq => hq.imp_right hρ'.trans'⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.along_le t y q (hΩ hp) hq
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hK (norm_nonneg q)), hn q h2, hn q h3,
    fun i => hn q (h4 i)⟩

/-- Weights, on smaller regions and with larger constants. -/
theorem IsMassiveWeight.mono (h : IsMassiveWeight he u Ω K ρ A φ w) (hΩ : Ω' ⊆ Ω) (hK : K ≤ K') :
    IsMassiveWeight he u Ω' K' ρ A φ w :=
  ⟨fun t y i hp => (h.abs_le t y i (hΩ hp)).imp hK.trans' hK.trans', fun t y hp hw =>
    (h.le_norm t y (hΩ hp) (hK.trans hw)).imp_left fun h1 =>
      h1.trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))⟩

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **Regions with slow directions**, on smaller regions and with larger constants. -/
theorem IsSlowRegion.mono (h : IsSlowRegion he u v m Ω K ρ A φ w) (hΩ : Ω' ⊆ Ω) (hK : K ≤ K')
    (hρ : 0 ≤ ρ) : IsSlowRegion he u v m Ω' K' ρ A φ w := by
  have h0 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {V : ℝ → Y → W}
      (hV : IsTestField Ω' V) : IsTestField Ω V := ⟨hV.1, hV.2.1, hV.2.2.trans hΩ⟩
  have h1 (x : ℝ → Y → SpinorPair) {V : ℝ → Y → SpinorPair} : 0 ≤ pathMean e x +
      (∑ i, pathMean e fun t y => w t y • pathDeriv e V t y (unit i)) + pathMean e V :=
    add_nonneg (add_nonneg (pathMean_nonneg _) (Finset.sum_nonneg fun i _ => pathMean_nonneg _))
      (pathMean_nonneg _)
  refine ⟨h.contMDiff_plane, h.contMDiff_form, h.contMDiff_spinor, h.contMDiff_weight,
    h.isSlowAlong.mono hΩ hK hρ, fun f hf => (h.hasMass f (h0 hf)).trans
      (mul_le_mul_of_nonneg_right hK (by positivity)), h.isMassiveWeight.mono hΩ hK,
    fun V k hV hs => (h.pathMean_planeDeriv_le V k (h0 hV) hs).trans
      (mul_le_mul_of_nonneg_right hK (h1 _)),
    fun V hV hs => (h.pathFour_sq_le V (h0 hV) hs).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (h1 _)) (add_nonneg
        (pathMeanOne_nonneg _) (mul_nonneg hρ (pathMean_nonneg _))))⟩

end SeibergWitten.VortexSurface
