/-
The sphere sews to a torus with every parameter up to `exp (-P)`.
-/
import Canon.TopologicalTheories.ConformalBlocks.Plumbing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.StretchedTorus

/-!
# Plumbing with small parameters

The torus stretched by `a ≥ 0` is plumbed from the sphere with the parameter `exp (-(P + a))`.

## Main results

* `FarTopology.PlumbedTorus.exists_isPlumbed_of_le`: every parameter `0 < t ≤ exp (-P)` occurs.
-/

open Set Module Metric BordismB BordismB.MarkedSurface BordismB.SphereTorus
  FarTopology.ConformalBlocks
open scoped Manifold ContDiff Topology NNReal Real

noncomputable section

namespace FarTopology.PlumbedTorus

open Manifold (FlatTorus)

attribute [local instance] PoleSphere.chartedSpace

variable (a : ℝ≥0) (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
  (r' : FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)))

/-- The stretched torus is plumbed from the sphere. -/
theorem isPlumbed_stretched :
    (sphereCurve r).IsPlumbed (glueing r r') (stretchedParameter a) (stretchedCurve a r') := by
  refine ⟨Real.exp_pos _, 3 / 4, 3 / 4 / 2, stretchedBandCoordinate a, by norm_num,
    isPlumbingRadius r, fun y hy => mdifferentiableAt_collapse_stretched a r hy,
    ⟨(bijOn_stretchBand a (by norm_num) (by norm_num)).comp (bijOn_bandCoordinate r),
      fun y hy => ?_⟩, fun y hy => stretchedBandCoordinate_north a r hy,
    fun y hy => stretchedBandCoordinate_south a r hy,
    fun y hy => ⟨fun h => stretchBand_mul_mem_slitPlane a (pinned_north r r' hy h),
      fun h => stretchBand_mul_mem_slitPlane a (pinned_south r h)⟩,
    fun v hv => stretchBand_mul_mem_slitPlane a (pinned_seam r r' v hv),
    fun y => (Finset.notMem_empty _ y.2).elim,
    fun i => ⟨midPoint_notMem_range_seam, collapse_midPoint,
      Filter.EventuallyEq.trans (eventually_stretchedMidChart_eq a) (midChart_eventuallyEq r r' i)⟩⟩
  obtain ⟨z, hz, rfl⟩ := (band_iff r (by norm_num) (by norm_num) y).1 hy
  exact mdifferentiableAt_stretchedBandCoordinate a (hz.trans (level_lt_half (by norm_num)))

/-- **The sphere is plumbed to a torus with every parameter up to `exp (-P)`.** -/
theorem exists_isPlumbed_of_le {t : ℝ} (ht : 0 < t) (hle : t ≤ parameter) :
    ∃ c' : PointedCurve (markedTorusWith ∅ r') 1,
      (sphereCurve r).IsPlumbed (glueing r r') t c' :=
  let ⟨a, ha⟩ := exists_stretchedParameter_eq ht hle
  ⟨stretchedCurve a r', ha ▸ isPlumbed_stretched a r r'⟩

end FarTopology.PlumbedTorus

end
