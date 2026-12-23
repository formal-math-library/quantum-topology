/-
The jet norms of two frames of a closed manifold are equivalent.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameJet
import Canon.Lemmas.Manifold.FrameComparison.Divergence

/-!
# Jet norms in another frame

The volumes of two frames of a closed manifold differ by a factor bounded above and below, and the
derivatives along one of them are combinations of those along the other with smooth coefficients.
So in every order the jet norm of each is bounded by that of the other.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_jetNorm_le_of_frames`: the bound.
-/

open Set Module MeasureTheory Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e e' : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)

include he he'

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The square mean norms of two frames are equivalent. -/
theorem exists_meanNorm_le_of_frames : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M → V, Continuous u →
    meanNorm e' u ≤ C * meanNorm e u := by
  obtain ⟨B, hB⟩ := (isCompact_range (contMDiff_frameRatio he he').continuous).bddAbove
  refine ⟨√(max B 0), Real.sqrt_nonneg _, fun u hu => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume he
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h (frameVolume e) := fun hh =>
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg) ?_
  rw [meanNorm_sq he' hu, mul_pow, Real.sq_sqrt (le_max_right _ _), meanNorm_sq he hu,
    integral_frameVolume_eq_integral_frameRatio_smul he he', ← integral_const_mul]
  refine integral_mono (hint ((contMDiff_frameRatio he he').continuous.smul (hu.norm.pow 2)))
    (hint (continuous_const.mul (hu.norm.pow 2))) fun x => ?_
  exact mul_le_mul_of_nonneg_right ((hB ⟨x, rfl⟩).trans (le_max_left _ _)) (sq_nonneg _)

/-- **The jet norms of two frames are equivalent.** -/
theorem exists_jetNorm_le_of_frames (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ u : M → V, ContMDiff I 𝓘(ℝ, V) ∞ u → jetNorm e' m u ≤ C * jetNorm e m u := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_meanNorm_le_of_frames (V := V) he he'
  induction m with
  | zero => exact ⟨C₀, hC₀, fun u hu => h0 u hu.continuous⟩
  | succ m ih =>
    obtain ⟨C, hC, hle⟩ := ih
    have hc : ∀ i j, ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ fun x =>
        frameMatrix he e' x i j • ContinuousLinearMap.id ℝ V := fun i j =>
      (contMDiff_frameMatrix he he' i j).smul contMDiff_const
    choose D hD hD' using fun i j => exists_jetNorm_clm_le he m (hc i j)
    refine ⟨C₀ + ∑ i, ∑ j, C * D i j, add_nonneg hC₀ (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg hC (hD i j)), fun u hu => ?_⟩
    rw [add_mul, Finset.sum_mul]
    refine add_le_add ((h0 u hu.continuous).trans
      (mul_le_mul_of_nonneg_left (meanNorm_le_jetNorm _ _) hC₀)) (Finset.sum_le_sum fun i _ => ?_)
    have hd := fun j => contMDiff_frameDeriv' he j hu
    have hs : ∀ j, ContMDiff I 𝓘(ℝ, V) ∞ fun x =>
        (frameMatrix he e' x i j • ContinuousLinearMap.id ℝ V) (frameDeriv e j u x) := fun j =>
      contMDiff_bilin (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) (hc i j) (hd j)
    have hsum : frameDeriv e' i u = ∑ j, fun x =>
        (frameMatrix he e' x i j • ContinuousLinearMap.id ℝ V) (frameDeriv e j u x) := by
      funext x
      simp [frameDeriv_eq_sum_frameMatrix_smul he e' i u x]
    refine ((hle _ (contMDiff_frameDeriv' he' i hu)).trans (mul_le_mul_of_nonneg_left
      (hsum ▸ jetNorm_sum_le he m _ hs) hC)).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hD' i j _ (hd j)).trans
      (mul_le_mul_of_nonneg_left (jetNorm_frameDeriv_le m u j) (hD i j))) hC

end FarTopology.InstantonClosed.Cylinder
