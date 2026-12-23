/-
The volume of a frame is positive on nonempty open sets, also on manifolds with boundary.
-/
import Canon.Lemmas.Manifold.FrameVolumeFinite

/-!
# The volume of a frame is positive on open sets

## Main results

* `Manifold.isOpenPosMeasure_frameVolume_of_corners`: on a manifold with boundary or corners the
  volume of a continuous frame is positive on nonempty open sets.
-/

open MeasureTheory Set Module Bundle
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- **The volume of a continuous frame is positive on nonempty open sets**, on a manifold with
boundary or corners as well: near every point its density in a chart is bounded below. -/
theorem isOpenPosMeasure_frameVolume_of_corners {n : WithTop ℕ∞}
    (he : IsLocalFrameOn I E n e univ) : (frameVolume e).IsOpenPosMeasure := by
  classical
  refine ⟨fun U hU ⟨x₀, hx₀⟩ => ne_of_gt ?_⟩
  let b : Basis ι ℝ E := he.toBasisAt (mem_univ x₀)
  let g : M → ℝ := fun x => b.det fun i => tangentCoordChange I x x₀ x (e i x)
  have hgc : ContinuousOn g (chartAt H x₀).source := by
    have hdet : Continuous fun v : ι → E => b.det v := by
      simp only [Basis.det_apply]
      refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
      exact ((b.coord i).continuous_of_finiteDimensional).comp (continuous_apply j)
    exact hdet.comp_continuousOn (continuousOn_pi.2 fun i => continuousOn_tangentCoordChange_apply
      (continuousOn_univ.1 (he.contMDiffOn i).continuousOn) x₀)
  -- an open set around the point on which the determinant is bounded
  have hW : IsOpen ((chartAt H x₀).source ∩ (fun x => |g x|) ⁻¹' Iio (|g x₀| + 1)) :=
    hgc.abs.isOpen_inter_preimage (chartAt H x₀).open_source isOpen_Iio
  set W := ((chartAt H x₀).source ∩ (fun x => |g x|) ⁻¹' Iio (|g x₀| + 1)) ∩ U with hWd
  have hWo : IsOpen W := hW.inter hU
  have hxW : x₀ ∈ W := ⟨⟨mem_chart_source H x₀, lt_add_one |g x₀|⟩, hx₀⟩
  set μ := (finBasis ℝ E).addHaar
  set S := (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' W
  have hS : 0 < μ S := by
    have h1 : S ∈ 𝓝[range I] (extChartAt I x₀ x₀) := by
      refine Filter.inter_mem (extChartAt_target_mem_nhdsWithin x₀) ?_
      have h2 := (continuousOn_extChartAt_symm (I := I) x₀ _ (mem_extChartAt_target x₀))
      rw [ContinuousWithinAt, extChartAt_to_inv] at h2
      exact (h2.mono_left (nhdsWithin_le_of_mem (extChartAt_target_mem_nhdsWithin x₀)))
        (hWo.mem_nhds hxW)
    obtain ⟨O, hO, hxO, hOS⟩ := mem_nhdsWithin.1 h1
    have h2 : (O ∩ interior (range I)).Nonempty :=
      mem_closure_iff.1 (I.range_subset_closure_interior (mem_range_self _)) O hO hxO
    exact ((hO.inter isOpen_interior).measure_pos μ h2).trans_le
      (measure_mono ((inter_subset_inter_right _ interior_subset).trans hOS))
  have hP : μ (parallelepiped b) ≠ ⊤ := by
    rw [← Basis.coe_parallelepiped]
    exact b.parallelepiped.isCompact.measure_lt_top.ne
  calc (0 : ℝ≥0∞) < (ENNReal.ofReal (|g x₀| + 1) * μ (parallelepiped b))⁻¹ * μ S :=
        ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP)) hS.ne'
    _ = ∫⁻ _ in S, (ENNReal.ofReal (|g x₀| + 1) * μ (parallelepiped b))⁻¹ ∂μ :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in S, chartDensity e x₀ y ∂μ := by
        refine setLIntegral_mono' (measurableSet_extChartAt_target_inter_preimage x₀
          hWo.measurableSet) fun y hy => ENNReal.inv_le_inv.2 ?_
        rw [addHaar_parallelepiped_eq_mul μ b]
        gcongr
        exact (le_of_lt hy.2.1.2 : |g _| ≤ _)
    _ = chartVolume e x₀ W := (chartVolume_apply e x₀ hWo.measurableSet).symm
    _ ≤ chartVolume e x₀ U := measure_mono inter_subset_right
    _ ≤ frameVolume e U := Measure.le_iff'.1 (le_iSup (chartVolume e) x₀) U

end Manifold
