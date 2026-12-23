/-
Bounds for smooth families of frames and stable fields.
-/
import Canon.Lemmas.SeibergWitten.DirectionHomotopy
import Canon.Lemmas.SeibergWitten.LargeField.FrameBounds
import Canon.Lemmas.SeibergWitten.LargeField.FrameFamily
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Spaces

/-!
# Bounds for families of frames

The frames and the stable fields of a smooth family have bounded derivatives and volumes for
parameters in a compact set.

## Main results

* `SeibergWitten.LargeField.IsFrameFamily.exists_frameVolume_le`: the volumes.
* `SeibergWitten.LargeField.IsFrameFamily.exists_hasFrameBounds`: all bounds.
-/

open scoped ContDiff Manifold Matrix
open Manifold MeasureTheory FurtherProofs.MonopoleKnot Set

noncomputable section

namespace SeibergWitten.LargeField.IsFrameFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {I : Set W}
  {e : W → Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (hE : IsFrameFamily e)
  (he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ) (hI : IsCompact I)

include hE he hI in
/-- The volumes of the frames are bounded. -/
theorem exists_frameVolume_le : ∃ V, 0 ≤ V ∧ ∀ w ∈ I, (frameVolume (e w)).real univ ≤ V := by
  obtain ⟨e₀, he₀, h⟩ := hE
  have h1 : Continuous fun p : W × Y => (frameMatrix he₀ (e p.1) p.2).det :=
    Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => (h i j).continuous)
  obtain ⟨C, hC⟩ := (hI.prod isCompact_univ).exists_bound_of_continuousOn
    (f := fun p : W × Y => frameRatio he₀ (e p.1) p.2) (h1.abs.inv₀ fun p =>
      abs_ne_zero.2 (isUnit_det_frameMatrix he₀ (he p.1) p.2).ne_zero).continuousOn
  have hfin := isFiniteMeasure_frameVolume he₀
  refine ⟨(ENNReal.ofReal C * frameVolume e₀ univ).toReal, ENNReal.toReal_nonneg,
    fun w hw => ENNReal.toReal_mono (by finiteness) ?_⟩
  rw [frameVolume_eq_withDensity_frameRatio he₀ (he w), withDensity_apply _ .univ,
    ← setLIntegral_const]
  exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal
    ((Real.le_norm_self _).trans (hC (w, y) ⟨hw, trivial⟩))

include hE hI in
/-- **The frames and the stable fields of a family are bounded** for parameters in a compact set. -/
theorem exists_hasFrameBounds {v : W → Y → Fin 3 → ℝ} (hv : IsSmoothFunctionFamily v)
    (h : ∀ w ∈ I, IsStableField (he w) (v w)) {n : Y → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn0 : ∀ y, n y ≠ 0) :
    ∃ K, ∀ w ∈ I, HasFrameBounds (he w) (fun y => ∑ k, n y k • e w k y) (v w) K := by
  set u : W → (y : Y) → TangentSpace (𝓡 3) y := fun w y => ∑ k, n y k • e w k y
  have hd (w : W) (y : Y) : direction (he w) (u w) y = (√(∑ j, n y j ^ 2))⁻¹ • n y := by
    have h1 (i : Fin 3) : (he w).coeff i y (u w y) = n y i := by
      simp [u, map_sum, map_smul, (he w).coeff_self (mem_univ y)]
    simp only [direction, h1]
  have hu0 (w : W) (y : Y) : u w y ≠ 0 := fun h0 => hn0 y <| funext <|
    Fintype.linearIndependent_iff.1 ((he w).linearIndependent (mem_univ y)) _ h0
  have hds : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => (√(∑ j, n y j ^ 2))⁻¹ • n y := fun y =>
    (contDiffAt_inv_sqrt_smul fun h0 => hn0 y <| funext fun j => by
      simpa using (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (n y j)).1 h0 j
        (Finset.mem_univ j)).comp_contMDiffAt (hn y)
  have hv' (k : Fin 3) : IsSmoothFunctionFamily fun w y => v w y k := contMDiff_pi_space.1 hv k
  have hn' (k : Fin 3) : IsSmoothFunctionFamily fun w y => direction (he w) (u w) y k :=
    (isSmoothFunctionFamily_const (contMDiff_pi_space.1 hds k)).congr fun p =>
      congrFun (hd p.1 p.2) k
  have hs (p : Fin 3 × Fin 3 × Fin 3) := hE.structureFunction he p.1 p.2.1 p.2.2
  obtain ⟨V, hV0, hV⟩ := hE.exists_frameVolume_le he hI
  obtain ⟨A, hA0, hA⟩ := exists_norm_le_of_isCompact hI hs
  obtain ⟨B, hB0, hB⟩ := exists_norm_le_of_isCompact hI fun p : Fin 3 × Fin 3 =>
    hE.frameDeriv (hv' p.2) p.1
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_isCompact hI fun p : Fin 3 × Fin 3 =>
    hE.frameDeriv (hn' p.2) p.1
  obtain ⟨D, hD0, hD⟩ := exists_norm_le_of_isCompact hI fun p : Fin 3 × Fin 3 × Fin 3 × Fin 3 =>
    hE.frameDeriv (hs p.2) p.1
  obtain ⟨F, hF0, hF⟩ := exists_norm_le_of_isCompact hI fun p : Fin 3 × Fin 3 × Fin 3 =>
    hE.frameDeriv (hE.frameDeriv (hv' p.2.2) p.2.1) p.1
  have hint {w : W} (hw : w ∈ I) {f : Y → ℝ} {c : ℝ} (hf : ∀ y, ‖f y‖ ≤ c) :
      ∫ y, f y ^ 2 ∂frameVolume (e w) ≤ c ^ 2 * V := by
    have hfin := isFiniteMeasure_frameVolume (he w)
    refine ((Real.le_norm_self _).trans (norm_integral_le_of_norm_le_const (C := c ^ 2)
      (.of_forall fun y => ?_))).trans (mul_le_mul_of_nonneg_left (hV w hw) (sq_nonneg c))
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf y) 2
  have h1 := mul_nonneg (sq_nonneg D) hV0
  have h2 := mul_nonneg (sq_nonneg F) hV0
  refine ⟨V + A + B + C + D ^ 2 * V + F ^ 2 * V, fun w hw => ⟨h w hw, ?_, fun y =>
    dotProduct_direction_self _ _ (hu0 w y), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact hds.congr (hd w)
  · linarith [hV w hw]
  · exact fun i j k y => (hA (i, j, k) w hw y).trans (by linarith)
  · exact fun i k y => (hB (i, k) w hw y).trans (by linarith)
  · exact fun i k y => (hC (i, k) w hw y).trans (by linarith)
  · exact fun i j k l => (hint hw (hD (i, j, k, l) w hw)).trans (by linarith)
  · exact fun i j k => (hint hw (hF (i, j, k) w hw)).trans (by linarith)

end SeibergWitten.LargeField.IsFrameFamily
