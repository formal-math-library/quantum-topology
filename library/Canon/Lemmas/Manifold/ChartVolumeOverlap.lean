/-
Agreement on overlaps of the volumes which a family of vector fields has in the charts.
-/
import Canon.Manifold.FrameVolume
import Canon.Lemmas.Manifold.Integral.ChartChange

/-!
# The chart volumes agree on overlaps

The volume measure `Manifold.frameVolume e` of a family `e` of vector fields is the supremum of
the measures `Manifold.chartVolume e x₀` computed in the preferred charts.  This file proves that
these measures agree where two charts overlap, for every finite family of vector fields and on
manifolds with boundary or corners as well: under a change of coordinates both the Lebesgue
measure and the volume of the parallelepiped spanned by the vectors are multiplied by the
absolute value of the determinant of the derivative, so the density `1 / volume` is carried to
the density in the other chart by the change of variables formula.

## Main results

* `Manifold.chartVolume_apply`: the chart volume of a measurable set as a lower integral of the
  density `Manifold.chartDensity` over a part of the image of the chart.
* `Manifold.chartVolume_restrict_comm`: the volume computed in the chart at `x₀`, restricted to
  the domain of the chart at `x₁`, is the volume computed at `x₁` restricted to the domain at
  `x₀`.
* `Manifold.frameVolume_restrict_chartAt_source`: on the domain of the chart at `x₀` the volume
  measure is the chart volume computed there.
* `Manifold.frameVolume_apply_of_subset`: the volume of a measurable subset of a chart domain.
-/

open scoped Manifold ContDiff ENNReal
open MeasureTheory Module Set

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The part of the image of a preferred chart which the inverse chart sends into a measurable
set is measurable. -/
theorem measurableSet_extChartAt_target_inter_preimage (x : M) {s : Set M}
    (hs : MeasurableSet s) :
    MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' s) := by
  have h := (continuousOn_extChartAt_symm (I := I) x).domRestrict.measurable hs
  have h' := (measurableSet_extChartAt_target I x).subtype_image h
  convert h' using 1
  ext y
  constructor
  · rintro ⟨hy, hys⟩
    exact ⟨⟨y, hy⟩, hys, rfl⟩
  · rintro ⟨⟨z, hz⟩, hzs, rfl⟩
    exact ⟨hz, hzs⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The inverse of a preferred chart is almost everywhere measurable for every measure with a
density with respect to a measure carried by the image of the chart. -/
theorem aemeasurable_extChartAt_symm (x : M) (μ : Measure E) (ρ : E → ℝ≥0∞) :
    AEMeasurable (extChartAt I x).symm ((μ.restrict (extChartAt I x).target).withDensity ρ) :=
  ((continuousOn_extChartAt_symm x).aemeasurable (measurableSet_extChartAt_target I x)).mono_ac
    (withDensity_absolutelyContinuous _ _)

/-- The density of the chart volume of the family `e` in the preferred chart at `x₀`: at the
coordinates `y` of a point `x`, the inverse of the Lebesgue volume of the parallelepiped spanned
by the vectors `e i x` read in the chart. -/
def chartDensity (e : ι → (x : M) → TangentSpace I x) (x₀ : M) (y : E) : ℝ≥0∞ :=
  ((finBasis ℝ E).addHaar (parallelepiped fun i =>
    tangentCoordChange I ((extChartAt I x₀).symm y) x₀ ((extChartAt I x₀).symm y)
      (e i ((extChartAt I x₀).symm y))))⁻¹

/-- The chart volume of a measurable set is the lower integral of the density over the part of
the image of the chart which the inverse chart sends into the set. -/
theorem chartVolume_apply (e : ι → (x : M) → TangentSpace I x) (x₀ : M) {s : Set M}
    (hs : MeasurableSet s) :
    chartVolume e x₀ s =
      ∫⁻ y in (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' s,
        chartDensity e x₀ y ∂(finBasis ℝ E).addHaar := by
  unfold chartVolume
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_extChartAt_symm x₀ _ _) hs,
    withDensity_apply', Measure.restrict_restrict' (measurableSet_extChartAt_target I x₀),
    inter_comm]
  rfl

/-- The chart volume is carried by the domain of its chart. -/
theorem chartVolume_inter_source (e : ι → (x : M) → TangentSpace I x) (x₀ : M) {s : Set M}
    (hs : MeasurableSet s) :
    chartVolume e x₀ (s ∩ (extChartAt I x₀).source) = chartVolume e x₀ s := by
  rw [chartVolume_apply e x₀ hs,
    chartVolume_apply e x₀ (hs.inter (isOpen_extChartAt_source x₀).measurableSet)]
  congr 2
  ext y
  constructor
  · rintro ⟨hy, hys⟩
    exact ⟨hy, hys.1⟩
  · rintro ⟨hy, hys⟩
    exact ⟨hy, hys, (extChartAt I x₀).map_target hy⟩

/-- The chart volume restricted to the domain of its chart is the chart volume. -/
theorem chartVolume_restrict_source (e : ι → (x : M) → TangentSpace I x) (x₀ : M) :
    (chartVolume e x₀).restrict (chartAt H x₀).source = chartVolume e x₀ := by
  ext s hs
  rw [Measure.restrict_apply hs, ← extChartAt_source I x₀, chartVolume_inter_source e x₀ hs]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The density of the chart volume at the coordinates of a point `x` of the domain of the
chart, in terms of `x`. -/
theorem chartDensity_extChartAt (e : ι → (x : M) → TangentSpace I x) {x₀ x : M}
    (hx : x ∈ (extChartAt I x₀).source) :
    chartDensity e x₀ (extChartAt I x₀ x) =
      ((finBasis ℝ E).addHaar (parallelepiped fun i =>
        tangentCoordChange I x x₀ x (e i x)))⁻¹ := by
  unfold chartDensity
  rw [(extChartAt I x₀).left_inv hx]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The densities of the chart volume in two charts differ by the absolute value of the
determinant of the change of coordinates: the volume of the parallelepiped spanned by the
vectors is multiplied by it. -/
theorem ofReal_abs_det_mul_chartDensity (e : ι → (x : M) → TangentSpace I x) {x₀ x₁ x : M}
    (hx : x ∈ (extChartAt I x₀).source ∩ (extChartAt I x₁).source) :
    ENNReal.ofReal |(tangentCoordChange I x₀ x₁ x).det| * chartDensity e x₁ (extChartAt I x₁ x) =
      chartDensity e x₀ (extChartAt I x₀ x) := by
  rw [chartDensity_extChartAt e hx.1, chartDensity_extChartAt e hx.2]
  have hpar : (parallelepiped fun i => tangentCoordChange I x x₁ x (e i x)) =
      (tangentCoordChange I x₀ x₁ x) '' parallelepiped fun i =>
        tangentCoordChange I x x₀ x (e i x) := by
    have h := image_parallelepiped (tangentCoordChange I x₀ x₁ x : E →ₗ[ℝ] E)
      (fun i => tangentCoordChange I x x₀ x (e i x))
    rw [ContinuousLinearMap.coe_coe] at h
    rw [h]
    congr 1
    ext i
    exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hx.1⟩, hx.2⟩).symm
  have hdet : (tangentCoordChange I x₀ x₁ x).det ≠ 0 := by
    intro h
    have hcomp : (tangentCoordChange I x₁ x₀ x : E →ₗ[ℝ] E) ∘ₗ
        (tangentCoordChange I x₀ x₁ x : E →ₗ[ℝ] E) = LinearMap.id := by
      ext v
      exact (tangentCoordChange_comp ⟨⟨hx.1, hx.2⟩, hx.1⟩).trans (tangentCoordChange_self hx.1)
    have h1 := congrArg LinearMap.det hcomp
    rw [LinearMap.det_comp, LinearMap.det_id] at h1
    change (tangentCoordChange I x₁ x₀ x).det * (tangentCoordChange I x₀ x₁ x).det = 1 at h1
    rw [h, mul_zero] at h1
    exact zero_ne_one h1
  have h0 : ENNReal.ofReal |(tangentCoordChange I x₀ x₁ x).det| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.mpr hdet
  rw [hpar, Measure.addHaar_image_continuousLinearMap,
    ENNReal.mul_inv (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc,
    ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, one_mul]

/-- On a measurable set inside the domains of two charts the two chart volumes agree, by the
change of variables formula for the change of coordinates. -/
theorem chartVolume_eq_of_subset (e : ι → (x : M) → TangentSpace I x) (x₀ x₁ : M) {s : Set M}
    (hs : MeasurableSet s) (hs₀ : s ⊆ (extChartAt I x₀).source)
    (hs₁ : s ⊆ (extChartAt I x₁).source) :
    chartVolume e x₀ s = chartVolume e x₁ s := by
  rw [chartVolume_apply e x₀ hs, chartVolume_apply e x₁ hs,
    ← (extChartAt I x₀).image_eq_target_inter_inv_preimage hs₀,
    ← (extChartAt I x₁).image_eq_target_inter_inv_preimage hs₁]
  have hmeas : MeasurableSet (extChartAt I x₀ '' s) := by
    rw [(extChartAt I x₀).image_eq_target_inter_inv_preimage hs₀]
    exact measurableSet_extChartAt_target_inter_preimage x₀ hs
  have himage : extChartAt I x₁ '' s =
      (extChartAt I x₁ ∘ (extChartAt I x₀).symm) '' (extChartAt I x₀ '' s) := by
    rw [image_comp, (extChartAt I x₀).symm_image_image_of_subset_source hs₀]
  have hderiv : ∀ y ∈ extChartAt I x₀ '' s,
      HasFDerivWithinAt (extChartAt I x₁ ∘ (extChartAt I x₀).symm)
        (tangentCoordChange I x₀ x₁ ((extChartAt I x₀).symm y)) (extChartAt I x₀ '' s) y := by
    rintro y ⟨x, hx, rfl⟩
    rw [(extChartAt I x₀).left_inv (hs₀ hx)]
    refine (hasFDerivWithinAt_tangentCoordChange ⟨hs₀ hx, hs₁ hx⟩).mono ?_
    rintro y ⟨z, hz, rfl⟩
    exact extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source (hs₀ hz))
  have hinj : InjOn (extChartAt I x₁ ∘ (extChartAt I x₀).symm) (extChartAt I x₀ '' s) := by
    rintro y ⟨x, hx, rfl⟩ y' ⟨x', hx', rfl⟩ h
    simp only [Function.comp_apply, (extChartAt I x₀).left_inv (hs₀ hx),
      (extChartAt I x₀).left_inv (hs₀ hx')] at h
    rw [(extChartAt I x₁).injOn (hs₁ hx) (hs₁ hx') h]
  rw [himage, lintegral_image_eq_lintegral_abs_det_fderiv_mul _ hmeas hderiv hinj]
  refine (setLIntegral_congr_fun hmeas ?_).symm
  rintro y ⟨x, hx, rfl⟩
  simp only [Function.comp_apply, (extChartAt I x₀).left_inv (hs₀ hx)]
  exact ofReal_abs_det_mul_chartDensity e ⟨hs₀ hx, hs₁ hx⟩

/-- **Agreement of the chart volumes on overlaps.**  For every finite family of vector fields,
the volume computed in the chart at `x₀`, restricted to the domain of the chart at `x₁`, is the
volume computed in the chart at `x₁`, restricted to the domain of the chart at `x₀`. -/
theorem chartVolume_restrict_comm (e : ι → (x : M) → TangentSpace I x) (x₀ x₁ : M) :
    (chartVolume e x₀).restrict (chartAt H x₁).source =
      (chartVolume e x₁).restrict (chartAt H x₀).source := by
  ext s hs
  have h₀ := (isOpen_extChartAt_source (I := I) x₀).measurableSet
  have h₁ := (isOpen_extChartAt_source (I := I) x₁).measurableSet
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, ← extChartAt_source I x₀,
    ← extChartAt_source I x₁, ← chartVolume_inter_source e x₀ (hs.inter h₁),
    ← chartVolume_inter_source e x₁ (hs.inter h₀),
    chartVolume_eq_of_subset e x₀ x₁ ((hs.inter h₁).inter h₀) inter_subset_right
      (inter_subset_left.trans inter_subset_right),
    inter_right_comm]

/-- **The volume of a family of vector fields in a chart.**  On the domain of the chart at `x₀`
the volume measure of the family is the chart volume computed in that chart. -/
theorem frameVolume_restrict_chartAt_source (e : ι → (x : M) → TangentSpace I x) (x₀ : M) :
    (frameVolume e).restrict (chartAt H x₀).source = chartVolume e x₀ := by
  have h₀ := (isOpen_extChartAt_source (I := I) x₀).measurableSet
  refine le_antisymm ?_ ?_
  · have hbound : frameVolume e ≤
        chartVolume e x₀ + (frameVolume e).restrict (chartAt H x₀).sourceᶜ := by
      refine iSup_le fun x => Measure.le_iff.mpr fun s hs => ?_
      have h₁ := (isOpen_extChartAt_source (I := I) x).measurableSet
      rw [Measure.add_apply, Measure.restrict_apply hs, ← extChartAt_source I x₀,
        ← measure_inter_add_sdiff s h₀]
      refine add_le_add ?_ ?_
      · rw [← chartVolume_inter_source e x (hs.inter h₀),
          chartVolume_eq_of_subset e x x₀ ((hs.inter h₀).inter h₁) inter_subset_right
            (inter_subset_left.trans inter_subset_right)]
        exact measure_mono (inter_subset_left.trans inter_subset_left)
      · rw [sdiff_eq]
        exact Measure.le_iff'.mp (le_iSup (fun x => chartVolume e x) x) _
    calc (frameVolume e).restrict (chartAt H x₀).source
        ≤ (chartVolume e x₀ + (frameVolume e).restrict (chartAt H x₀).sourceᶜ).restrict
            (chartAt H x₀).source := Measure.restrict_mono le_rfl hbound
      _ = chartVolume e x₀ := by
          rw [Measure.restrict_add, chartVolume_restrict_source, Measure.restrict_restrict
            (chartAt H x₀).open_source.measurableSet, inter_compl_self, Measure.restrict_empty,
            add_zero]
  · rw [← chartVolume_restrict_source e x₀]
    exact Measure.restrict_mono le_rfl (le_iSup (fun x => chartVolume e x) x₀)

/-- The volume of a measurable subset of the domain of a chart is its chart volume there. -/
theorem frameVolume_apply_of_subset (e : ι → (x : M) → TangentSpace I x) (x₀ : M) {s : Set M}
    (hs : MeasurableSet s) (hsub : s ⊆ (chartAt H x₀).source) :
    frameVolume e s = chartVolume e x₀ s := by
  rw [← frameVolume_restrict_chartAt_source e x₀, Measure.restrict_apply hs,
    inter_eq_left.mpr hsub]

end Manifold
