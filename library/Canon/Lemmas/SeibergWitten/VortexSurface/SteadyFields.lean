/-
Paths that come to rest as bounded functions of the time.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.LimitSection

/-!
# Paths that come to rest as bounded functions

Functions with bounded derivatives over the product of the line with a closed three-manifold are
bounded functions of the time with values in the bounded functions on the three-manifold. If they
come to rest then they converge uniformly.

## Main results

* `SeibergWitten.VortexSurface.HasBoundedDerivs.exists_field`: these functions.
* `SeibergWitten.VortexSurface.IsSteady.tendsto_field`: **their limits.**
-/

open Filter Function Manifold Topology
open SeibergWitten.MovingPath
open scoped BoundedContinuousFunction ContDiff

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]

/-- A continuous family of functions on a compact space. -/
private theorem exists_continuous {F : Type*} [NormedAddCommGroup F] {f : ℝ → Y → F}
    (hf : Continuous fun p : ℝ × Y => f p.1 p.2) :
    ∃ g : ℝ → Y →ᵇ F, Continuous g ∧ ∀ t y, g t y = f t y :=
  ⟨_, (ContinuousMap.isometryEquivBoundedOfCompact Y F).continuous.comp
    (ContinuousMap.curry ⟨_, hf⟩).continuous, fun _ _ => rfl⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **Functions with bounded derivatives** as bounded functions of the time. -/
theorem HasBoundedDerivs.exists_field {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → Y → F} (hf : HasBoundedDerivs e f) : ∃ g : ℝ →ᵇ Y →ᵇ F, ∀ t y, g t y = f t y := by
  obtain ⟨g, hg, h⟩ := exists_continuous hf.contMDiff.continuous
  obtain ⟨C, hC⟩ := hf.exists_norm_le []
  exact ⟨.ofNormedAddCommGroup g hg |C| fun t =>
    (BoundedContinuousFunction.norm_le (abs_nonneg C)).2 fun y => by
      rw [h]
      exact (hC t y).trans (le_abs_self C), h⟩

/-- **The limits** of functions that come to rest are uniform. -/
theorem IsSteady.tendsto_field [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : ℝ → Y →ᵇ F}
    (hf : IsSteady e fun t y => f t y) {ς : ℤˣ} {f' : Y →ᵇ F}
    (h : ∀ y, Tendsto (fun t => f ((ς : ℤ) * t) y) atTop (𝓝 (f' y))) :
    Tendsto (fun t : ℝ => f ((ς : ℤ) * t)) atTop (𝓝 f') := by
  obtain ⟨g, hg, hg1, -⟩ := hf.exists_extension he ς
  obtain ⟨G, hG, hGg⟩ := exists_continuous (f := fun a y => g a 0 y)
    (hg.continuous.comp (f := fun p : ℝ × Y => (p.1, (0 : ℝ), p.2)) (by fun_prop))
  have h1 : G 0 = f' := BoundedContinuousFunction.ext fun y => (hGg 0 y).trans <|
    tendsto_nhds_unique ((tendsto_extension (f := fun t y => f t y) hg hg1 y).comp
      (tendsto_id.prodMk tendsto_const_nhds)) (h y)
  rw [← h1]
  refine ((hG.tendsto 0).comp tendsto_inv_atTop_zero).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  refine BoundedContinuousFunction.ext fun y => ?_
  rw [comp_apply, hGg, hg1 _ (inv_pos.2 ht), zero_add, div_inv_eq_mul]

end SeibergWitten.VortexSurface
