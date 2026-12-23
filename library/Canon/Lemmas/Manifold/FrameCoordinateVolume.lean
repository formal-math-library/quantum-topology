/-
The volume of a frame in linear coordinates of a chart.
-/
import Canon.Lemmas.Manifold.FrameRadialGauge

/-!
# Linear coordinates of a chart

Every linear map can be the frame at the centre of linear coordinates of a chart. If there it spans
a parallelepiped of volume one, then near the centre the volume of the frame is nearly that of the
coordinates.

## Main results

* `Manifold.exists_frameCoordinateFrame_eq`: coordinates with a given frame at the centre.
* `Manifold.exists_smul_map_le_frameVolume`: the volume.
-/

open Set Filter Topology Module MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {e : Fin 3 → (x : M) → TangentSpace I x}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : M}

/-- **Coordinates with a given frame at the centre.** -/
theorem exists_frameCoordinateFrame_eq (he : IsLocalFrameOn I E ∞ e univ) (p : M)
    (B : (Fin 3 → ℝ) ≃L[ℝ] F) : ∃ L : E ≃L[ℝ] F,
      frameCoordinateFrame p L e (L (extChartAt I p p)) = B := by
  obtain ⟨b, hb, -⟩ := exists_basis_chartVectorField he p (mem_extChartAt_target (I := I) p)
  refine ⟨b.equivFun.toContinuousLinearEquiv.trans B, ContinuousLinearMap.ext fun c => ?_⟩
  rw [frameCoordinateFrame_apply]
  simp only [frameCoordinateField, ContinuousLinearEquiv.symm_apply_apply, ← hb, ← map_smul,
    ← map_sum]
  refine congrArg B ?_
  rw [← b.equivFun_symm_apply]
  exact b.equivFun.apply_symm_apply c

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace F]
  [BorelSpace F]

/-- **The volume near the centre** of the coordinates. -/
theorem exists_smul_map_le_frameVolume (he : IsLocalFrameOn I E ∞ e univ) {L : E ≃L[ℝ] F}
    (ν : Measure F) [ν.IsAddHaarMeasure]
    (hν : ν (parallelepiped fun j => frameCoordinateField p L e j (L (extChartAt I p p))) = 1)
    {a : ℝ≥0∞} (ha : a < 1) : ∃ O, IsOpen O ∧ L (extChartAt I p p) ∈ O ∧
      (∀ z ∈ O, L.symm z ∈ (extChartAt I p).target) ∧
        a • (ν.restrict O).map (fun z => (extChartAt I p).symm (L.symm z)) ≤ frameVolume e := by
  set φ := extChartAt I p
  set μ := (finBasis ℝ E).addHaar
  have hp := mem_extChartAt_target (I := I) p
  obtain ⟨b, hb, -⟩ := exists_basis_chartVectorField he p hp
  have hLm : MeasurableEmbedding L.symm := L.symm.toHomeomorph.measurableEmbedding
  set ν' : Measure E := ν.map L.symm
  have : ν'.IsAddHaarMeasure := L.symm.isAddHaarMeasure_map ν
  have hν' : ν' b.parallelepiped = 1 := by
    rw [hLm.map_apply, Basis.coe_parallelepiped, ← hν]
    congr 1
    have h1 := image_parallelepiped (L : E →ₗ[ℝ] F) b
    refine Eq.trans ?_ (h1.trans (congrArg parallelepiped (funext fun j => ?_)))
    · exact (L.toEquiv.image_eq_preimage_symm _).symm
    · simp [frameCoordinateField, hb, φ]
  have hμν (S : Set E) : μ S = μ b.parallelepiped * ν' S := by
    have h1 := Measure.addHaarMeasure_unique ν' b.parallelepiped
    rw [hν', one_smul] at h1
    rw [h1]
    exact congrArg (fun m : Measure E => m S) (Measure.addHaarMeasure_unique μ b.parallelepiped)
  have hμ0 : μ b.parallelepiped ≠ 0 :=
    (Measure.measure_pos_of_nonempty_interior _ b.parallelepiped.interior_nonempty).ne'
  have hμ1 : μ b.parallelepiped ≠ ⊤ := b.parallelepiped.isCompact.measure_lt_top.ne
  -- the density
  have hd : chartDensity e p (φ p) = (μ b.parallelepiped)⁻¹ := by
    have h1 : (fun j => chartVectorField (e j) p (φ p)) = b := funext fun j => (hb j).symm
    rw [chartDensity_eq_of_basis e p hp b, h1, b.det_self, abs_one, ENNReal.ofReal_one, one_mul,
      Basis.coe_parallelepiped]
  have hev : ∀ᶠ y in 𝓝 (φ p), a * (μ b.parallelepiped)⁻¹ ≤ chartDensity e p y := by
    have h1 := ((contDiffOn_toReal_chartDensity he p).continuousOn.continuousAt
      ((isOpen_extChartAt_target_of_boundaryless p).mem_nhds hp)).eventually_const_lt
        (u := (a * (μ b.parallelepiped)⁻¹).toReal) (by
          change _ < (chartDensity e p (φ p)).toReal
          rw [hd]
          refine ENNReal.toReal_strict_mono (ENNReal.inv_ne_top.2 hμ0) ?_
          conv_rhs => rw [← one_mul (μ b.parallelepiped)⁻¹]
          exact ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.2 hμ1) (ENNReal.inv_ne_top.2 hμ0) ha)
    filter_upwards [h1, (isOpen_extChartAt_target_of_boundaryless p).mem_nhds hp] with y hy hyt
    exact ((ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ha.ne_top (ENNReal.inv_ne_top.2 hμ0))
      (chartDensity_ne_top he p hyt)).1 hy).le
  obtain ⟨O', hO', hO'o, hpO'⟩ := mem_nhds_iff.1 (hev.and
    ((isOpen_extChartAt_target_of_boundaryless p).mem_nhds hp))
  refine ⟨L.symm ⁻¹' O', hO'o.preimage L.symm.continuous, by simpa using hpO',
    fun z hz => (hO' hz).2, Measure.le_iff.2 fun A hA => ?_⟩
  have hm : AEMeasurable (fun z => φ.symm (L.symm z)) (ν.restrict (L.symm ⁻¹' O')) :=
    ((continuousOn_extChartAt_symm p).comp L.symm.continuous.continuousOn
      fun z hz => (hO' hz).2).aemeasurable (hO'o.preimage L.symm.continuous).measurableSet
  have hA' : MeasurableSet (O' ∩ φ.symm ⁻¹' A) := by
    have h1 := hO'o.measurableSet.inter (measurableSet_extChartAt_target_inter_preimage
      (I := I) p hA)
    rwa [← inter_assoc, inter_eq_left.2 (show O' ⊆ φ.target from fun y hy => (hO' hy).2)] at h1
  calc _ = a * ν' (O' ∩ φ.symm ⁻¹' A) := by
        rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply_of_aemeasurable hm hA,
          Measure.restrict_apply' (hO'o.preimage L.symm.continuous).measurableSet, hLm.map_apply,
          inter_comm]
        rfl
    _ = a * (μ b.parallelepiped)⁻¹ * μ (O' ∩ φ.symm ⁻¹' A) := by
        rw [hμν (O' ∩ φ.symm ⁻¹' A), ← mul_assoc, mul_assoc a, ENNReal.inv_mul_cancel hμ0 hμ1,
          mul_one]
    _ = ∫⁻ y in O' ∩ φ.symm ⁻¹' A, a * (μ b.parallelepiped)⁻¹ ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in O' ∩ φ.symm ⁻¹' A, chartDensity e p y ∂μ :=
        setLIntegral_mono' hA' fun y hy => (hO' hy.1).1
    _ ≤ ∫⁻ y in φ.target ∩ φ.symm ⁻¹' A, chartDensity e p y ∂μ :=
        lintegral_mono_set (inter_subset_inter_left _ fun y hy => (hO' hy).2)
    _ = chartVolume e p A := (chartVolume_apply e p hA).symm
    _ ≤ frameVolume e A := Measure.le_iff'.1 (le_iSup (fun x => chartVolume e x) p) A

end Manifold
