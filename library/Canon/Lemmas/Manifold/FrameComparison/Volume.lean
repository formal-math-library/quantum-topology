/-
The volume of a frame, compared with the volume of another frame.
-/
import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.Manifold.Divergence.ChartDensity
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# The volumes of two frames

Let `e` and `e'` be two smooth frames, indexed by the same finite type, on a manifold without
boundary.  At every point `x` the frame `e'` has an invertible matrix `Manifold.frameMatrix` in
the frame `e`, which depends smoothly on `x`, and the volume of `e'` has the smooth positive
density `Manifold.frameRatio`, the inverse of the absolute value of the determinant of this
matrix, with respect to the volume of `e` (`Manifold.frameVolume_eq_withDensity_frameRatio`).
-/

open MeasureTheory Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {e e' : ι → (x : M) → TangentSpace I x}

/-- The matrix of the family of vector fields `e'` in the frame `e` at the point `x`: the row
`i` consists of the coefficients of the vector `e' i x` in the basis `e j x`. -/
def frameMatrix (he : IsLocalFrameOn I E ∞ e univ) (e' : ι → (x : M) → TangentSpace I x)
    (x : M) : Matrix ι ι ℝ :=
  Matrix.of fun i j => he.coeff j x (e' i x)

theorem sum_frameMatrix_smul (he : IsLocalFrameOn I E ∞ e univ)
    (e' : ι → (x : M) → TangentSpace I x) (i : ι) (x : M) :
    ∑ j, frameMatrix he e' x i j • e j x = e' i x :=
  (he.coeff_sum_eq (e' i) (mem_univ x)).symm

/-- The matrix of a frame in another frame is invertible. -/
theorem isUnit_det_frameMatrix [DecidableEq ι] (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (x : M) : IsUnit (frameMatrix he e' x).det := by
  set b := he.toBasisAt (mem_univ x) with hb
  set b' := he'.toBasisAt (mem_univ x) with hb'
  have h : frameMatrix he e' x = (b.toMatrix b').transpose := by
    ext i j
    rw [Matrix.transpose_apply, Basis.toMatrix_apply, hb', he'.toBasisAt_coe]
    exact he.coeff_apply_of_mem (mem_univ x) (e' i) j
  rw [h, Matrix.det_transpose, ← Basis.det_apply]
  exact b.isUnit_det b'

/-- The entries of the matrix of a smooth frame in another smooth frame are smooth. -/
theorem contMDiff_frameMatrix (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (i j : ι) :
    ContMDiff I 𝓘(ℝ) ∞ fun x => frameMatrix he e' x i j :=
  contMDiff_frame_coeff_apply he (contMDiffOn_univ.1 (he'.contMDiffOn i)) j

/-- The determinant of the matrix of a smooth frame in another smooth frame is smooth. -/
theorem contMDiff_det_frameMatrix [DecidableEq ι] (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) :
    ContMDiff I 𝓘(ℝ) ∞ fun x => (frameMatrix he e' x).det := by
  simp only [Matrix.det_apply']
  refine contMDiff_finsetSum fun σ _ => ?_
  exact contMDiff_const.mul (contMDiff_finsetProd fun i _ => contMDiff_frameMatrix he he' _ _)

/-- The density of the volume of the family `e'` with respect to the volume of the frame `e`:
the inverse of the absolute value of the determinant of the matrix of `e'` in `e`. -/
def frameRatio [DecidableEq ι] (he : IsLocalFrameOn I E ∞ e univ)
    (e' : ι → (x : M) → TangentSpace I x) (x : M) : ℝ :=
  |(frameMatrix he e' x).det|⁻¹

theorem frameRatio_pos [DecidableEq ι] (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (x : M) : 0 < frameRatio he e' x :=
  inv_pos.2 (abs_pos.2 (isUnit_det_frameMatrix he he' x).ne_zero)

/-- The density of the volume of a smooth frame with respect to another is smooth. -/
theorem contMDiff_frameRatio [DecidableEq ι] (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) : ContMDiff I 𝓘(ℝ) ∞ (frameRatio he e') := by
  intro x
  have h0 : (frameMatrix he e' x).det ≠ 0 := (isUnit_det_frameMatrix he he' x).ne_zero
  have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => |t|⁻¹) (frameMatrix he e' x).det :=
    (contDiffAt_abs h0).inv (abs_pos.2 h0).ne'
  exact ContDiffAt.comp_contMDiffAt (f := fun x => (frameMatrix he e' x).det) h1
    (contMDiff_det_frameMatrix he he' x)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [DecidableEq ι]

omit [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] in
/-- The densities in a chart of the volumes of two frames differ by the factor
`Manifold.frameRatio`. -/
theorem chartDensity_eq_frameRatio_mul (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) :
    chartDensity e' x₀ y =
      ENNReal.ofReal (frameRatio he e' ((extChartAt I x₀).symm y)) * chartDensity e x₀ y := by
  have hu := isUnit_det_frameMatrix he he' ((extChartAt I x₀).symm y)
  have h := chartDensity_matrix_smul he hu x₀ hy
  have h2 : chartDensity (fun i x => ∑ j,
      frameMatrix he e' ((extChartAt I x₀).symm y) i j • e j x) x₀ y = chartDensity e' x₀ y := by
    unfold chartDensity
    simp only [sum_frameMatrix_smul]
  rw [← h2, h, frameRatio, ENNReal.ofReal_inv_of_pos (abs_pos.2 hu.ne_zero)]

/-- In a chart, the volume of a smooth frame has the density `Manifold.frameRatio` with respect
to the volume of another smooth frame. -/
theorem chartVolume_eq_withDensity_frameRatio (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (x₀ : M) :
    chartVolume e' x₀ =
      (chartVolume e x₀).withDensity fun x => ENNReal.ofReal (frameRatio he e' x) := by
  have hT := measurableSet_extChartAt_target I x₀
  have hρm : Measurable fun x => ENNReal.ofReal (frameRatio he e' x) :=
    ENNReal.measurable_ofReal.comp (contMDiff_frameRatio he he').continuous.measurable
  have hdens : AEMeasurable (chartDensity e x₀)
      (((finBasis ℝ E).addHaar).restrict (extChartAt I x₀).target) := by
    have hc : ContinuousOn (chartDensity e x₀) (extChartAt I x₀).target := by
      have h := ENNReal.continuous_ofReal.comp_continuousOn
        (contDiffOn_toReal_chartDensity he x₀).continuousOn
      refine h.congr fun y hy => ?_
      exact (ENNReal.ofReal_toReal (chartDensity_ne_top he x₀ hy)).symm
    exact hc.aemeasurable hT
  ext s hs
  have hsT := measurableSet_extChartAt_target_inter_preimage (I := I) x₀ hs
  have hind : Measurable (s.indicator fun x => ENNReal.ofReal (frameRatio he e' x)) :=
    hρm.indicator hs
  have hsymm : AEMeasurable (extChartAt I x₀).symm
      (((finBasis ℝ E).addHaar).restrict (extChartAt I x₀).target) :=
    (continuousOn_extChartAt_symm x₀).aemeasurable hT
  have hmap : chartVolume e x₀ = Measure.map (extChartAt I x₀).symm
      ((((finBasis ℝ E).addHaar).restrict (extChartAt I x₀).target).withDensity
        (chartDensity e x₀)) := rfl
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, hmap,
    lintegral_map' hind.aemeasurable (aemeasurable_extChartAt_symm x₀ _ _)]
  have h0 := lintegral_withDensity_eq_lintegral_mul₀ hdens (hind.comp_aemeasurable hsymm)
  simp only [Function.comp_apply] at h0
  rw [h0, chartVolume_apply e' x₀ hs]
  have h1 : ∫⁻ y in (extChartAt I x₀).target,
      (chartDensity e x₀ * fun y => s.indicator
        (fun x => ENNReal.ofReal (frameRatio he e' x)) ((extChartAt I x₀).symm y)) y
        ∂(finBasis ℝ E).addHaar =
      ∫⁻ y in (extChartAt I x₀).target,
        ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' s).indicator
          (chartDensity e' x₀) y ∂(finBasis ℝ E).addHaar := by
    refine setLIntegral_congr_fun hT fun y hy => ?_
    by_cases hys : (extChartAt I x₀).symm y ∈ s
    · rw [indicator_of_mem (show y ∈ (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' s
        from ⟨hy, hys⟩), Pi.mul_apply, indicator_of_mem hys,
        chartDensity_eq_frameRatio_mul he he' x₀ hy, mul_comm]
    · rw [indicator_of_notMem (fun h => hys h.2), Pi.mul_apply, indicator_of_notMem hys,
        mul_zero]
  refine Eq.trans ?_ h1.symm
  rw [lintegral_indicator hsT, Measure.restrict_restrict hsT,
    inter_eq_left.mpr inter_subset_left]

/-- **The volumes of two frames.**  The volume of a smooth frame `e'` has the density
`Manifold.frameRatio he e'`, the inverse of the absolute value of the determinant of the matrix
of `e'` in the smooth frame `e`, with respect to the volume of `e`. -/
theorem frameVolume_eq_withDensity_frameRatio [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) :
    frameVolume e' =
      (frameVolume e).withDensity fun x => ENNReal.ofReal (frameRatio he e' x) := by
  obtain ⟨S, hS, hcov⟩ := countable_cover_nhds_of_sigmaCompact
    (f := fun x : M => (chartAt H x).source)
    (fun x => (chartAt H x).open_source.mem_nhds (mem_chart_source H x))
  refine (Measure.ext_iff_of_biUnion_eq_univ hS hcov).2 fun x₀ _ => ?_
  rw [frameVolume_restrict_chartAt_source,
    restrict_withDensity (chartAt H x₀).open_source.measurableSet,
    frameVolume_restrict_chartAt_source, chartVolume_eq_withDensity_frameRatio he he' x₀]

omit [DecidableEq ι] in
/-- The volume of a smooth frame is absolutely continuous with respect to the volume of every
other smooth frame. -/
theorem frameVolume_absolutelyContinuous_of_frames [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) :
    frameVolume e' ≪ frameVolume e := by
  classical
  rw [frameVolume_eq_withDensity_frameRatio he he']
  exact withDensity_absolutelyContinuous _ _

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Integrability for the volume of a smooth frame, in terms of the volume of another. -/
theorem integrable_frameVolume_iff_frameRatio_smul [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) {F : M → V} :
    Integrable F (frameVolume e') ↔
      Integrable (fun x => frameRatio he e' x • F x) (frameVolume e) := by
  have hρm : Measurable fun x => ENNReal.ofReal (frameRatio he e' x) :=
    ENNReal.measurable_ofReal.comp (contMDiff_frameRatio he he').continuous.measurable
  rw [frameVolume_eq_withDensity_frameRatio he he', integrable_withDensity_iff_integrable_smul'
    hρm (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (frameRatio_pos he he' _).le]

/-- The integral for the volume of a smooth frame, in terms of the volume of another. -/
theorem integral_frameVolume_eq_integral_frameRatio_smul [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) (F : M → V) :
    ∫ x, F x ∂frameVolume e' = ∫ x, frameRatio he e' x • F x ∂frameVolume e := by
  have hρm : Measurable fun x => ENNReal.ofReal (frameRatio he e' x) :=
    ENNReal.measurable_ofReal.comp (contMDiff_frameRatio he he').continuous.measurable
  rw [frameVolume_eq_withDensity_frameRatio he he', integral_withDensity_eq_integral_toReal_smul
    hρm (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (frameRatio_pos he he' _).le]

end Manifold
