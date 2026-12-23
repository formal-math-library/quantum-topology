/-
Existence of the Liouville measure of a field of bilinear forms on a manifold without boundary.
-/
import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Existence of the Liouville measure

For a field `Ω` of bilinear forms on a smooth manifold without boundary, the measures on the chart
domains with densities `√det (Ω (∂ᵢ, ∂ⱼ))` agree on overlaps, since a change of coordinates
multiplies the Gram matrix on both sides by the Jacobian. Their supremum is therefore a measure
with this density in every chart, a `Manifold.LiouvilleMeasure`; for a symplectic form on a
`2m`-manifold it is the measure of `ω^m / m!`.

## Main results

* `Manifold.nonempty_liouvilleMeasure`: a Liouville measure exists.
-/

open MeasureTheory Set
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless]
  (Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The density of the Liouville measure of `Ω` in the chart at `x`. -/
def liouvilleDensity (x : M) (y : E) : ℝ≥0∞ :=
  ENNReal.ofReal √(Matrix.det fun i j => Ω ((extChartAt I x).symm y)
    (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y (stdOrthonormalBasis ℝ E i))
    (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y (stdOrthonormalBasis ℝ E j)))

/-- The Liouville measure of `Ω` on the domain of the chart at `x`. -/
def liouvilleChart (x : M) : Measure M :=
  Measure.map (extChartAt I x).symm
    ((volume.restrict (extChartAt I x).target).withDensity (liouvilleDensity Ω x))

omit [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- The derivative of the inverse chart at `x` is the change of coordinates to the chart at the
point itself. -/
theorem mfderiv_extChartAt_symm_eq_tangentCoordChange {x z : M}
    (hz : z ∈ (extChartAt I x).source) :
    (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x z) : E →L[ℝ] E) =
      tangentCoordChange I x z z := by
  have hd : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x z) := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := I) ((extChartAt I x).map_source hz)
    rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
  rw [hd.mfderiv, tangentCoordChange_def]
  simp only [writtenInExtChartAt, (extChartAt I x).left_inv hz, extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id, id_eq]
  rw [I.range_eq_univ]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

omit [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- A linear map multiplies the square root of a Gram determinant by `|det|`. -/
theorem sqrt_det_gram_comp {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (T : E →L[ℝ] E) :
    √(Matrix.det fun i j => B (T (b i)) (T (b j))) =
      |T.det| * √(Matrix.det fun i j => B (b i) (b j)) := by
  let B₂ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := ContinuousLinearMap.toLinearMap₁₂ B
  have h : (Matrix.of fun i j => B (T (b i)) (T (b j))) =
      (LinearMap.toMatrix b b (T : E →ₗ[ℝ] E)).transpose * LinearMap.toMatrix₂ b b B₂ *
        LinearMap.toMatrix b b (T : E →ₗ[ℝ] E) := by
    rw [← LinearMap.toMatrix₂_compl₁₂ b b b b B₂ (T : E →ₗ[ℝ] E) (T : E →ₗ[ℝ] E)]
    ext i j
    simp [LinearMap.toMatrix₂_apply, B₂]
  have h' : Matrix.det (fun i j => B (T (b i)) (T (b j))) =
      T.det ^ 2 * Matrix.det (fun i j => B (b i) (b j)) := by
    change Matrix.det (Matrix.of fun i j => B (T (b i)) (T (b j))) = _
    rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix]
    have hB : LinearMap.toMatrix₂ b b B₂ = Matrix.of fun i j => B (b i) (b j) := by
      ext i j
      simp [LinearMap.toMatrix₂_apply, B₂]
    rw [hB]
    change _ = (LinearMap.det (T : E →ₗ[ℝ] E)) ^ 2 * Matrix.det (Matrix.of fun i j => B (b i) (b j))
    ring
  rw [h', Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] in
/-- The densities in two charts differ by the Jacobian of the change of coordinates. -/
theorem ofReal_abs_det_mul_liouvilleDensity {x₀ x₁ z : M}
    (hz : z ∈ (extChartAt I x₀).source ∩ (extChartAt I x₁).source) :
    ENNReal.ofReal |(tangentCoordChange I x₀ x₁ z).det| *
        liouvilleDensity Ω x₁ (extChartAt I x₁ z) =
      liouvilleDensity Ω x₀ (extChartAt I x₀ z) := by
  unfold liouvilleDensity
  rw [(extChartAt I x₀).left_inv hz.1, (extChartAt I x₁).left_inv hz.2,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  refine congrArg ENNReal.ofReal ?_
  let B : E →L[ℝ] E →L[ℝ] ℝ := Ω z
  let A : E →L[ℝ] E := tangentCoordChange I x₁ z z
  have key := sqrt_det_gram_comp (stdOrthonormalBasis ℝ E).toBasis (B.bilinearComp A A)
    (tangentCoordChange I x₀ x₁ z)
  have hA : ∀ v, A (tangentCoordChange I x₀ x₁ z v) = tangentCoordChange I x₀ z z v := fun v =>
    tangentCoordChange_comp ⟨hz, mem_extChartAt_source z⟩
  simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.bilinearComp_apply, hA] at key
  rw [mfderiv_extChartAt_symm_eq_tangentCoordChange hz.1,
    mfderiv_extChartAt_symm_eq_tangentCoordChange hz.2]
  exact key.symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The part of a chart's image sent into a measurable set is measurable. -/
theorem measurableSet_target_inter_preimage (x : M) {s : Set M} (hs : MeasurableSet s) :
    MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' s) := by
  have h := (continuousOn_extChartAt_symm (I := I) x).domRestrict.measurable hs
  have h' := ((isOpen_extChartAt_target x).measurableSet).subtype_image h
  convert h' using 1
  ext y
  constructor
  · rintro ⟨hy, hys⟩
    exact ⟨⟨y, hy⟩, hys, rfl⟩
  · rintro ⟨⟨z, hz⟩, hzs, rfl⟩
    exact ⟨hz, hzs⟩

omit [IsManifold I ∞ M] in
/-- The measure of a set on a chart domain as an integral of the density. -/
theorem liouvilleChart_apply (x : M) {s : Set M} (hs : MeasurableSet s) :
    liouvilleChart Ω x s =
      ∫⁻ y in (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' s, liouvilleDensity Ω x y := by
  unfold liouvilleChart
  rw [Measure.map_apply_of_aemeasurable
      (((continuousOn_extChartAt_symm x).aemeasurable
        ((isOpen_extChartAt_target x).measurableSet)).mono_ac (withDensity_absolutelyContinuous _ _)) hs,
    withDensity_apply', Measure.restrict_restrict' ((isOpen_extChartAt_target x).measurableSet),
    inter_comm]

omit [IsManifold I ∞ M] in
/-- The measure of a chart is carried by its domain. -/
theorem liouvilleChart_inter_source (x : M) {s : Set M} (hs : MeasurableSet s) :
    liouvilleChart Ω x (s ∩ (extChartAt I x).source) = liouvilleChart Ω x s := by
  rw [liouvilleChart_apply Ω x hs,
    liouvilleChart_apply Ω x (hs.inter (isOpen_extChartAt_source x).measurableSet)]
  congr 2
  ext y
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (extChartAt I x).map_target h.1⟩⟩

/-- The measures of two charts agree on sets inside both domains. -/
theorem liouvilleChart_eq_of_subset (x₀ x₁ : M) {s : Set M} (hs : MeasurableSet s)
    (hs₀ : s ⊆ (extChartAt I x₀).source) (hs₁ : s ⊆ (extChartAt I x₁).source) :
    liouvilleChart Ω x₀ s = liouvilleChart Ω x₁ s := by
  rw [liouvilleChart_apply Ω x₀ hs, liouvilleChart_apply Ω x₁ hs,
    ← (extChartAt I x₀).image_eq_target_inter_inv_preimage hs₀,
    ← (extChartAt I x₁).image_eq_target_inter_inv_preimage hs₁]
  have hmeas : MeasurableSet (extChartAt I x₀ '' s) := by
    rw [(extChartAt I x₀).image_eq_target_inter_inv_preimage hs₀]
    exact measurableSet_target_inter_preimage x₀ hs
  have himage : extChartAt I x₁ '' s =
      (extChartAt I x₁ ∘ (extChartAt I x₀).symm) '' (extChartAt I x₀ '' s) := by
    rw [image_comp, (extChartAt I x₀).symm_image_image_of_subset_source hs₀]
  have hderiv : ∀ y ∈ extChartAt I x₀ '' s,
      HasFDerivWithinAt (extChartAt I x₁ ∘ (extChartAt I x₀).symm)
        (tangentCoordChange I x₀ x₁ ((extChartAt I x₀).symm y)) (extChartAt I x₀ '' s) y := by
    rintro y ⟨z, hz, rfl⟩
    rw [(extChartAt I x₀).left_inv (hs₀ hz)]
    refine (hasFDerivWithinAt_tangentCoordChange ⟨hs₀ hz, hs₁ hz⟩).mono ?_
    rintro y ⟨w, hw, rfl⟩
    exact extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source (hs₀ hw))
  have hinj : InjOn (extChartAt I x₁ ∘ (extChartAt I x₀).symm) (extChartAt I x₀ '' s) := by
    rintro y ⟨z, hz, rfl⟩ y' ⟨z', hz', rfl⟩ h
    simp only [Function.comp_apply, (extChartAt I x₀).left_inv (hs₀ hz),
      (extChartAt I x₀).left_inv (hs₀ hz')] at h
    rw [(extChartAt I x₁).injOn (hs₁ hz) (hs₁ hz') h]
  rw [himage, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hmeas hderiv hinj]
  refine (setLIntegral_congr_fun hmeas ?_).symm
  rintro y ⟨z, hz, rfl⟩
  simp only [Function.comp_apply, (extChartAt I x₀).left_inv (hs₀ hz)]
  exact ofReal_abs_det_mul_liouvilleDensity Ω ⟨hs₀ hz, hs₁ hz⟩

/-- On each chart domain the supremum of the chart measures is the measure of that chart. -/
theorem iSup_liouvilleChart_restrict (x₀ : M) :
    (⨆ x, liouvilleChart Ω x).restrict (extChartAt I x₀).source = liouvilleChart Ω x₀ := by
  have h₀ := (isOpen_extChartAt_source (I := I) x₀).measurableSet
  have hsupp : (liouvilleChart Ω x₀).restrict (extChartAt I x₀).source = liouvilleChart Ω x₀ := by
    ext s hs
    rw [Measure.restrict_apply hs, liouvilleChart_inter_source Ω x₀ hs]
  refine le_antisymm ?_ ?_
  · have hbound : (⨆ x, liouvilleChart Ω x) ≤ liouvilleChart Ω x₀ +
        (⨆ x, liouvilleChart Ω x).restrict (extChartAt I x₀).sourceᶜ := by
      refine iSup_le fun x => Measure.le_iff.mpr fun s hs => ?_
      have h₁ := (isOpen_extChartAt_source (I := I) x).measurableSet
      rw [Measure.add_apply, Measure.restrict_apply hs, ← measure_inter_add_sdiff s h₀]
      refine add_le_add ?_ ?_
      · rw [← liouvilleChart_inter_source Ω x (hs.inter h₀),
          liouvilleChart_eq_of_subset Ω x x₀ ((hs.inter h₀).inter h₁) inter_subset_right
            (inter_subset_left.trans inter_subset_right)]
        exact measure_mono (inter_subset_left.trans inter_subset_left)
      · rw [sdiff_eq]
        exact Measure.le_iff'.mp (le_iSup (fun x => liouvilleChart Ω x) x) _
    calc (⨆ x, liouvilleChart Ω x).restrict (extChartAt I x₀).source
        ≤ (liouvilleChart Ω x₀ + (⨆ x, liouvilleChart Ω x).restrict
            (extChartAt I x₀).sourceᶜ).restrict (extChartAt I x₀).source :=
          Measure.restrict_mono le_rfl hbound
      _ = liouvilleChart Ω x₀ := by
          rw [Measure.restrict_add, hsupp, Measure.restrict_restrict h₀, inter_compl_self,
            Measure.restrict_empty, add_zero]
  · rw [← hsupp]
    exact Measure.restrict_mono le_rfl (le_iSup (fun x => liouvilleChart Ω x) x₀)

/-- **Existence of the Liouville measure** of a field of bilinear forms on a manifold without
boundary. -/
theorem nonempty_liouvilleMeasure : Nonempty (LiouvilleMeasure I Ω) := by
  refine ⟨⟨⨆ x, liouvilleChart Ω x, fun x => ?_⟩⟩
  rw [iSup_liouvilleChart_restrict Ω x]
  unfold liouvilleChart
  set ν := (volume.restrict (extChartAt I x).target).withDensity (liouvilleDensity Ω x) with hν
  have ht := (isOpen_extChartAt_target (I := I) x).measurableSet
  have hsymm : AEMeasurable (extChartAt I x).symm ν :=
    ((continuousOn_extChartAt_symm x).aemeasurable ht).mono_ac (withDensity_absolutelyContinuous _ _)
  have hmem : ∀ᵐ y ∂ν, y ∈ (extChartAt I x).target :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem ht)
  have hsrc : Measure.map (extChartAt I x).symm ν (extChartAt I x).sourceᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hsymm
      (isOpen_extChartAt_source x).measurableSet.compl]
    exact measure_mono_null (fun y hy h => hy ((extChartAt I x).map_target h)) (ae_iff.mp hmem)
  have he : AEMeasurable (extChartAt I x) (Measure.map (extChartAt I x).symm ν) := by
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsrc)]
    exact (continuousOn_extChartAt x).aemeasurable (isOpen_extChartAt_source x).measurableSet
  rw [AEMeasurable.map_map_of_aemeasurable he hsymm]
  refine (Measure.map_congr (hmem.mono fun y hy => ?_)).trans Measure.map_id
  exact (extChartAt I x).right_inv hy

end Manifold
