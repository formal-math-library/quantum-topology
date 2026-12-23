/-
Curves have no volume.
-/
import Canon.Lemmas.Manifold.ChartVolumeOverlap
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Curves have no volume

On a manifold of dimension at least two differentiable curves are null sets for the volume of a
frame.

## Main result

* `Manifold.frameVolume_image_Icc_eq_zero`
-/

open Set Filter Topology Module MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {ι : Type*} [Fintype ι]

/-- **Curves have no volume.** -/
theorem frameVolume_image_Icc_eq_zero (hE : 1 < finrank ℝ E) (e : ι → (x : M) → TangentSpace I x)
    {γ : ℝ → M} (hγ : MDifferentiable 𝓘(ℝ, ℝ) I γ) (a b : ℝ) :
    frameVolume e (γ '' Icc a b) = 0 := by
  have hc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hK : IsCompact (γ '' Icc a b) := isCompact_Icc.image hc
  refine hK.measure_zero_of_nhdsWithin fun x₀ _ => ?_
  set φ := extChartAt I x₀
  set A := γ '' Icc a b ∩ φ.source
  have hA : MeasurableSet A := hK.measurableSet.inter (isOpen_extChartAt_source x₀).measurableSet
  refine ⟨A, inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (extChartAt_source_mem_nhds x₀)), ?_⟩
  rw [frameVolume_apply_of_subset e x₀ hA (by
    rw [← extChartAt_source I]
    exact inter_subset_right), chartVolume_apply e x₀ hA]
  refine setLIntegral_measure_zero _ _ ?_
  -- the curve as the image of the space
  have hE0 : Nontrivial E := finrank_pos_iff.1 (one_pos.trans hE)
  obtain ⟨X, hX⟩ := exists_ne (0 : E)
  obtain ⟨p, hp⟩ := SeparatingDual.exists_eq_one (R := ℝ) hX
  have hd (y : E) (hy : γ (p y) ∈ φ.source) : DifferentiableAt ℝ (fun t => φ (γ t)) (p y) :=
    mdifferentiableAt_iff_differentiableAt.1 (((contMDiffAt_extChartAt' (n := 1)
      (by rwa [← extChartAt_source I])).mdifferentiableAt one_ne_zero).comp _ (hγ _))
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
    (finBasis ℝ E).addHaar (f := fun y => φ (γ (p y))) (s := p ⁻¹' (γ ⁻¹' φ.source))
    (f' := fun y => (fderiv ℝ (fun t => φ (γ t)) (p y)).comp p)
    (fun y hy => ((hd y hy).hasFDerivAt.comp y p.hasFDerivAt).hasFDerivWithinAt) fun y _ => ?_)
  · rintro z ⟨hz, ⟨t, -, ht⟩, hzs⟩
    refine ⟨t • X, ?_, ?_⟩
    · simpa [hp, ht] using hzs
    · simp only [map_smul, hp, smul_eq_mul, mul_one, ht]
      exact φ.right_inv hz
  · refine LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun h => ?_
    refine LinearMap.ker_ne_bot_of_finrank_lt (f := p.toLinearMap) (by simpa using hE)
      (eq_bot_iff.2 fun w hw => h.le ?_)
    rw [LinearMap.mem_ker] at hw ⊢
    change fderiv ℝ (fun t => φ (γ t)) (p y) (p.toLinearMap w) = 0
    rw [hw, map_zero]

end Manifold
