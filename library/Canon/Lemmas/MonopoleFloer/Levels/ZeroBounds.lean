/-
The curvature of the vacua along a path of metrics and one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ZeroEnergy
import Canon.Lemmas.SeibergWitten.LargeField.FamilyBounds
import Canon.Lemmas.SeibergWitten.LargeField.ZerosCurvature

/-!
# The means of the curvature of the vacua

The metric of a three-manifold and a one-form depend on the time; near the zeros of the curl of the
one-form they change by constant factors only.  Then the integrals of the lengths of the curvature
of the vacua are bounded for the times in a compact set.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.isSmoothFunctionFamily_direction`: the direction of the
  field of the spin-c structure is smooth.
* `FurtherProofs.MonopoleKnot.DataPath.exists_integral_norm_le`: the integrals.
-/

open scoped ContDiff Manifold Matrix Topology
open Filter Manifold MeasureTheory MonopoleFloer SeibergWitten SeibergWitten.LargeField Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y]

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The direction of the field of the spin-c structure is smooth. -/
theorem isSmoothFunctionFamily_direction (P : DataPath Y) : IsSmoothFunctionFamily fun t =>
    SeibergWitten.direction (P.isLocalFrameOn t) (P.datum t).field := by
  have h := SeibergWitten.contMDiff_direction (P.isLocalFrameOn 0) _ (P.datum 0).contMDiff_field
    (P.datum 0).field_ne_zero
  simp_rw [funext (direction_datum (P := P) _)] at h ⊢
  exact isSmoothFunctionFamily_const h

/-- **The means of the curvature of the vacua** are bounded for a compact set of times. -/
theorem exists_integral_norm_le (P : DataPath Y) {l : ℝ → Y → Fin 3 → ℝ}
    (hl : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => l p.1 p.2)
    (hdl : ∀ t k y, frameCurl (P.isLocalFrameOn t) (fun k y => l t y k) k y = P.form t y k)
    (h0 : ∀ t y, P.form t y = 0 → ∃ μ : ℝ → ℝ, ∀ᶠ z in 𝓝 y, ∀ s,
      l s z = μ s • l 0 z ∧ ∀ i, P.frame s i z = μ s • P.frame 0 i z)
    {A : ℝ → Y → Fin 3 → ℝ} {τ : ℝ → Y → Fin 3 → Fin 3 → ℝ}
    (hA : ∀ t, IsVacuumData (P.isLocalFrameOn t) (P.datum t).field (P.form t) (A t) (τ t))
    (hA0 : Integrable (A 0) (frameVolume (P.frame 0)))
    (hz : frameVolume (P.frame 0) {y | P.form 0 y = 0} = 0) {I : Set ℝ} (hI : IsCompact I) :
    ∃ B, ∀ t ∈ I, ∫ y, ‖A t y‖ ∂frameVolume (P.frame t) ≤ B := by
  have hf := P.isLocalFrameOn
  have hE : IsFrameFamily P.frame := ⟨_, hf 0, P.contMDiff_frame⟩
  obtain ⟨c, X, hc, -, h⟩ := P.exists_isVacuumData_change hl hdl h0 hA 0
  set W : ℝ → Y → Fin 3 → ℝ := fun s y => A s y - starCurvature (hf s) (P.datum s).field 0 y
  obtain ⟨N, hN0, hN⟩ := exists_norm_le_of_isCompact hI (ι := Fin 3) fun k =>
    isSmoothFunctionFamily_mulVec P (l := fun _ _ => Pi.single k 1) contMDiff_const 0
  obtain ⟨R, hR0, hR⟩ := exists_norm_le_of_isCompact hI (ι := Unit)
    (f := fun _ s y => frameRatio (hf 0) (P.frame s) y) fun _ =>
      contMDiff_frameRatio_family (hf 0) (P.det_frameMatrix_pos · 0) P.contMDiff_frame
  obtain ⟨G, hG0, hG⟩ := exists_norm_le_of_isCompact hI (ι := Unit) fun _ =>
    hE.frameCurl (he := hf) hc
  obtain ⟨K, hK0, hK⟩ := exists_norm_le_of_isCompact hI (ι := Unit) fun _ =>
    hE.starCurvature (he := hf) P.isSmoothFunctionFamily_direction (a := fun _ => 0)
      contMDiff_const
  have := isFiniteMeasure_frameVolume (hf 0)
  refine ⟨∫ y, (3 * (N * ‖W 0 y‖) + R * (G + K)) ∂frameVolume (P.frame 0), fun s hs => ?_⟩
  rw [integral_frameVolume_eq_integral_frameRatio_smul (hf 0) (hf s)]
  refine integral_mono_of_nonneg (.of_forall fun y => ?_) ?_ ?_
  · exact smul_nonneg (frameRatio_pos (hf 0) (hf s) y).le (norm_nonneg _)
  · exact (((hA0.sub (integrable_starCurvature_zero P 0)).norm.const_mul N).const_mul 3).add
      (integrable_const _)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hz] with y hy
  have h1 := frameRatio_pos (hf 0) (hf s) y
  have h2 := hR () s hs y
  rw [Real.norm_of_nonneg h1.le] at h2
  have h3 (k : Fin 3) : frameRatio (hf 0) (P.frame s) y * W s y k =
      (frameMatrix (hf s) (P.frame 0) y *ᵥ Pi.single k 1) ⬝ᵥ W 0 y +
        frameRatio (hf 0) (P.frame s) y * frameCurl (hf s) (fun i y => c s y i) k y := by
    have h4 := (h y hy).1 s (frameMatrix (hf s) (P.frame 0) y *ᵥ Pi.single k 1)
    rwa [Matrix.mulVec_mulVec, P.frameMatrix_mul, frameMatrix_self, Matrix.one_mulVec,
      single_one_dotProduct, single_one_dotProduct] at h4
  have h5 : ‖frameRatio (hf 0) (P.frame s) y • W s y‖ ≤ 3 * (N * ‖W 0 y‖) + R * G := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    rw [Pi.smul_apply, smul_eq_mul, h3]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (abs_dotProduct_le _ _).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hN k s hs y) (norm_nonneg _)) (by norm_num))
    · rw [norm_mul, Real.norm_of_nonneg h1.le]
      exact mul_le_mul h2 ((norm_le_pi_norm _ k).trans (hG () s hs y)) (norm_nonneg _) hR0
  have h6 := norm_add_le (W s y) (starCurvature (hf s) (P.datum s).field 0 y)
  rw [show W s y + starCurvature (hf s) (P.datum s).field 0 y = A s y from sub_add_cancel _ _] at h6
  rw [norm_smul, Real.norm_of_nonneg h1.le] at h5
  have h7 := mul_le_mul_of_nonneg_left h6 h1.le
  have h8 := mul_le_mul h2 (hK () s hs y) (norm_nonneg _) hR0
  dsimp only [smul_eq_mul] at h8 ⊢
  linarith

end FurtherProofs.MonopoleKnot.DataPath
