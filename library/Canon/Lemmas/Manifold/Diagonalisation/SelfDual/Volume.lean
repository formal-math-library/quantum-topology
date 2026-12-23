/-
The inner product of sections of forms as an integral against the Riemannian volume.
-/
import Canon.Lemmas.Analysis.DiracSystem.SectionReadings
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.HodgeDecomposition.Charts
import Canon.Lemmas.Riemannian.Global.Integral

/-!
# The density of the readings of forms is the Riemannian volume

In the coordinates of a chart the inverse of the determinant of an orthonormal frame is the square
root of the determinant of the metric, so the density of the readings of forms of all degrees is
the volume element, and their inner product is the integral of the pointwise inner product against
`Riemannian.volumeMeasure`.

## Main results

* `Manifold.chartJac_mul_density_eq_volDensity`: the densities agree.
* `Manifold.sum_chartIntegral_density_eq_integral`: the integrals agree.
* `Manifold.sectionInner_formCharts_eq_integral`: the inner product of forms.
-/

open Module Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle RealInnerProductSpace
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {o : Manifold.Orientation (𝓡 n) M}

/-- The frame in the coordinates is orthonormal for the metric of the chart. -/
theorem chartMetric_positiveFrameInChart {c : M} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (extChartAt (𝓡 n) c).target) (i j : Fin n) :
    chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) c) y
        (positiveFrameInChart g o c y (FormCoeff.stdBasis n i))
        (positiveFrameInChart g o c y (FormCoeff.stdBasis n j)) =
      if i = j then 1 else 0 := by
  set x := (extChartAt (𝓡 n) c).symm y with hx
  have hxs : x ∈ (extChartAt (𝓡 n) c).source := (extChartAt (𝓡 n) c).map_target hy
  obtain ⟨B, hB, hon, -⟩ := isPosOrthoFrame_positiveFrameMap (g := g) (o := o) hxs
  have hd : mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) c).symm y =
      tangentCoordChange (𝓡 n) c x x := by
    have h := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 n) (x₀ := c) (x := x)
      (by rwa [← extChartAt_source (I := 𝓡 n)])
    rw [(extChartAt (𝓡 n) c).right_inv hy, ModelWithCorners.range_eq_univ,
      mfderivWithin_univ] at h
    exact h
  have hv : ∀ k, tangentCoordChange (𝓡 n) c x x
      (positiveFrameInChart g o c y (FormCoeff.stdBasis n k)) = B k := fun k => by
    rw [← hB k, positiveFrameMap_eq hxs, (extChartAt (𝓡 n) c).right_inv hy]
    rfl
  rw [← hon i j, ← hv i, ← hv j, ← hd]
  rfl

/-- The inverse of the determinant of the frame is the density of the volume in the chart. -/
theorem abs_det_inv_eq_volDensity {c : M} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (extChartAt (𝓡 n) c).target) :
    |(positiveFrameInChart g o c y).det|⁻¹ =
      Riemannian.Coord.volDensity
        (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) c)) y := by
  set G := chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) c) with hG
  set L := positiveFrameInChart g o c y with hL
  set A := LinearMap.toMatrix (FormCoeff.stdBasis n) (FormCoeff.stdBasis n) L.toLinearMap with hA
  have hvec : ∀ k : Fin n, FormCoeff.stdBasis n k = Riemannian.Coord.vec k := fun k => by
    ext l
    simp [FormCoeff.stdBasis, Riemannian.Coord.vec]
  have hLe : ∀ j, L (FormCoeff.stdBasis n j) = ∑ k, A k j • Riemannian.Coord.vec k := fun j => by
    simp only [hA, LinearMap.toMatrix_apply, ← hvec]
    exact ((FormCoeff.stdBasis n).sum_repr _).symm
  have hone : A.transpose * Riemannian.Coord.gram G y * A = 1 := by
    ext i j
    rw [Matrix.one_apply, ← chartMetric_positiveFrameInChart (g := g) (o := o) hy i j, ← hL, ← hG,
      hLe i, hLe j]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, Riemannian.Coord.gram, Matrix.of_apply, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hdet : L.det ^ 2 * (Riemannian.Coord.gram G y).det = 1 := by
    have h := congrArg Matrix.det hone
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, hA,
      LinearMap.det_toMatrix] at h
    rw [ContinuousLinearMap.det, ← h]
    ring
  rw [Riemannian.Coord.volDensity, eq_comm]
  have hne : L.det ≠ 0 := fun h0 => by simp [h0] at hdet
  rw [← Real.sqrt_sq (inv_nonneg.2 (abs_nonneg L.det))]
  congr 1
  rw [inv_pow, sq_abs]
  exact eq_inv_of_mul_eq_one_right hdet

/-- **The density of the readings is the Riemannian volume element.** -/
theorem chartJac_mul_density_eq_volDensity {c : M} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (extChartAt (𝓡 n) c).target) :
    chartJac (𝓡 n) c ((extChartAt (𝓡 n) c).symm y) *
        (formCharts g o).density ((extChartAt (𝓡 n) c).symm y) =
      Riemannian.Coord.volDensity
        (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) c)) y := by
  rw [← abs_det_inv_eq_volDensity hy]
  refine (chartJac_mul_volumeDensity ((extChartAt (𝓡 n) c).map_target hy)).trans ?_
  rw [(extChartAt (𝓡 n) c).right_inv hy]

/-- The pointwise inner product of two sections of forms is continuous. -/
theorem continuous_inner_coord (s t : (formCharts g o).sections) :
    Continuous fun x => ⟪(formCharts g o).coord x x (s.1 x), (formCharts g o).coord x x (t.1 x)⟫ := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  set φ := extChartAt (𝓡 n) x
  have h : ContinuousOn
      (fun z => ⟪(formCharts g o).reading x s.1 (φ z), (formCharts g o).reading x t.1 (φ z)⟫)
      φ.source :=
    (((s.2.2 x).continuousOn.inner (t.2.2 x).continuousOn).comp
      (continuousOn_extChartAt (I := 𝓡 n) x) φ.mapsTo)
  refine (h.continuousAt (extChartAt_source_mem_nhds x)).congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 n) x] with z hz
  refine (congrArg (fun w => ⟪(formCharts g o).coord x w (s.1 w),
    (formCharts g o).coord x w (t.1 w)⟫) (φ.left_inv hz)).trans ?_
  exact ((formCharts g o).inner_coord z x z (mem_extChartAt_source z) hz _ (s.2.1 z) _
    (t.2.1 z)).symm

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **The sum of the chart integrals of a function times the density is its integral against the
volume.** -/
theorem sum_chartIntegral_density_eq_integral {f : M → ℝ} (hf : Continuous f) :
    ∑ c ∈ DiracSystem.SectionCharts.chartIndex (𝓡 n) M,
        chartIntegral (𝓡 n) volume (fun x => (formCharts g o).density x * f x) c
          ((chartPartition (𝓡 n) M).1 c) =
      ∫ x, f x ∂Riemannian.volumeMeasure g := by
  set ρ := (chartPartition (𝓡 n) M).1 with hρ
  have hsum : ∫ x, f x ∂Riemannian.volumeMeasure g =
      ∑ c ∈ DiracSystem.SectionCharts.chartIndex (𝓡 n) M,
        ∫ x, ρ c x * f x ∂Riemannian.volumeMeasure g := by
    rw [← integral_finsetSum _ fun c _ =>
      Riemannian.Global.integrable_of_continuous g (f := fun x => ρ c x * f x)
        (((ρ c).contMDiff.continuous).mul hf)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [← Finset.sum_mul, hρ, DiracSystem.SectionCharts.sum_chartPartition]
  rw [hsum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Riemannian.Global.integral_eq_setIntegral_chart g (chart_mem_atlas _ c)
    (f := fun x => ρ c x * f x)
    (((ρ c).contMDiff.continuous).mul hf) (fun x hx => ?_), chartIntegral,
    show (extChartAt (𝓡 n) c).target = (chartAt (EuclideanSpace ℝ (Fin n)) c).target by simp]
  · refine setIntegral_congr_fun (chartAt _ c).open_target.measurableSet fun y hy => ?_
    have hy' : y ∈ (extChartAt (𝓡 n) c).target := by simpa using hy
    rw [← chartJac_mul_density_eq_volDensity (o := o) hy', smul_eq_mul]
    simp
    ring
  · exact (chartPartition (𝓡 n) M).2 c (subset_tsupport _ (left_ne_zero_of_mul hx))

/-- **The inner product of sections of forms is the integral of their pointwise inner product
against the Riemannian volume.** -/
theorem sectionInner_formCharts_eq_integral (s t : (formCharts g o).sections) :
    (formCharts g o).sectionInner volume s.1 t.1 =
      ∫ x, ⟪(formCharts g o).coord x x (s.1 x), (formCharts g o).coord x x (t.1 x)⟫
        ∂Riemannian.volumeMeasure g :=
  sum_chartIntegral_density_eq_integral (continuous_inner_coord s t)

end Manifold

end
