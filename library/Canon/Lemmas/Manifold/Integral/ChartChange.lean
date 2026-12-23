/-
Change of chart for integrals of densities on a manifold.
-/
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Integrals in charts and change of chart

Auxiliary notions for the integral of differential forms.  A *density* on the manifold `M` is represented by a
function `D : M → F`, read as follows: in the preferred chart at `c`, at the point `x`, the
density has coefficient `chartJac I c x • D x`, where `chartJac I c x` is the absolute value of
the Jacobian determinant of the change of coordinates from the chart at `c` to the preferred chart
at `x`.  The main result is `Manifold.chartIntegral_congr_chart`: the integral of a density
supported in the domains of two charts is the same in both charts.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The absolute value of the Jacobian determinant, at the point `x`, of the change of
coordinates from the preferred chart at `c` to the preferred chart at `x`. -/
def chartJac (c x : M) : ℝ := |(tangentCoordChange I c x x).det|

/-- The integral, in the preferred chart at `c` and for the measure `μ` on the model space, of
the density represented by `D`, weighted by the function `f`. -/
def chartIntegral (μ : Measure E) (D : M → F) (c : M) (f : M → ℝ) : F :=
  ∫ y in (extChartAt I c).target,
    (f ((extChartAt I c).symm y) * chartJac I c ((extChartAt I c).symm y)) •
      D ((extChartAt I c).symm y) ∂μ

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The image of a preferred chart is a measurable subset of the model vector space. -/
theorem measurableSet_extChartAt_target (c : M) : MeasurableSet (extChartAt I c).target := by
  rw [extChartAt_target]
  exact ((chartAt H c).open_target.preimage I.continuous_symm).measurableSet.inter
    I.isClosed_range.measurableSet

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The part of the image of the chart at `c` that lies in the domain of the chart at `c'` is
measurable. -/
theorem measurableSet_extChartAt_target_inter (c c' : M) :
    MeasurableSet ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' (extChartAt I c').source) := by
  obtain ⟨u, hu, h⟩ := (continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := I) c))
    (extChartAt I c').source (isOpen_extChartAt_source (I := I) c')
  rw [inter_comm, h]
  exact hu.measurableSet.inter (measurableSet_extChartAt_target I c)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Jacobian factors of two charts differ by the Jacobian of the change of chart. -/
theorem chartJac_eq_mul {c c' x : M} (hx : x ∈ (extChartAt I c).source)
    (hx' : x ∈ (extChartAt I c').source) :
    chartJac I c x = |(tangentCoordChange I c c' x).det| * chartJac I c' x := by
  have h : tangentCoordChange I c x x =
      (tangentCoordChange I c' x x).comp (tangentCoordChange I c c' x) := by
    ext v
    exact (tangentCoordChange_comp (I := I) ⟨⟨hx, hx'⟩, mem_extChartAt_source (I := I) x⟩).symm
  unfold chartJac
  rw [h, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, abs_mul,
    mul_comm]

/-- **Change of chart.**  If the weight `f` vanishes outside the domains of the charts at `c` and
at `c'`, the integral of the density `D` weighted by `f` is the same in both charts. -/
theorem chartIntegral_congr_chart (μ : Measure E) [μ.IsAddHaarMeasure] (D : M → F) (c c' : M)
    (f : M → ℝ)
    (hf : Function.support f ⊆ (extChartAt I c).source ∩ (extChartAt I c').source) :
    chartIntegral I μ D c f = chartIntegral I μ D c' f := by
  set φ := extChartAt I c with hφ
  set φ' := extChartAt I c' with hφ'
  set s : Set E := φ.target ∩ φ.symm ⁻¹' φ'.source with hs
  set s' : Set E := φ'.target ∩ φ'.symm ⁻¹' φ.source with hs'
  have hs_meas : MeasurableSet s := measurableSet_extChartAt_target_inter I c c'
  -- the integrands vanish outside `s` and `s'`
  have h1 : chartIntegral I μ D c f = ∫ y in s,
      (f (φ.symm y) * chartJac I c (φ.symm y)) • D (φ.symm y) ∂μ := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_extChartAt_target I c)
      inter_subset_left fun y hy => ?_
    have : f (φ.symm y) = 0 := by
      by_contra hne
      exact hy.2 ⟨hy.1, (hf hne).2⟩
    rw [this, zero_mul, zero_smul]
  have h2 : chartIntegral I μ D c' f = ∫ y in s',
      (f (φ'.symm y) * chartJac I c' (φ'.symm y)) • D (φ'.symm y) ∂μ := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_extChartAt_target I c')
      inter_subset_left fun y hy => ?_
    have : f (φ'.symm y) = 0 := by
      by_contra hne
      exact hy.2 ⟨hy.1, (hf hne).1⟩
    rw [this, zero_mul, zero_smul]
  -- the change of coordinates maps `s` onto `s'`
  have himg : (φ' ∘ φ.symm) '' s = s' := by
    ext z
    constructor
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      refine ⟨φ'.map_source hy', ?_⟩
      simp only [mem_preimage, Function.comp_apply]
      rw [φ'.left_inv hy']
      exact φ.map_target hy
    · rintro ⟨hz, hz'⟩
      refine ⟨φ (φ'.symm z), ⟨φ.map_source hz', ?_⟩, ?_⟩
      · simp only [mem_preimage]
        rw [φ.left_inv hz']
        exact φ'.map_target hz
      · simp only [Function.comp_apply]
        rw [φ.left_inv hz', φ'.right_inv hz]
  have hinj : InjOn (φ' ∘ φ.symm) s := by
    intro y hy z hz hyz
    have := φ'.injOn hy.2 hz.2 hyz
    exact φ.symm.injOn hy.1 hz.1 this
  have hderiv : ∀ y ∈ s, HasFDerivWithinAt (φ' ∘ φ.symm)
      (tangentCoordChange I c c' (φ.symm y)) s y := by
    intro y hy
    have h := hasFDerivWithinAt_tangentCoordChange (I := I) (x := c) (y := c') (z := φ.symm y)
      ⟨φ.map_target hy.1, hy.2⟩
    rw [φ.right_inv hy.1] at h
    exact h.mono (inter_subset_left.trans (extChartAt_target_subset_range (I := I) c))
  rw [h1, h2, ← himg, integral_image_eq_integral_abs_det_fderiv_smul μ hs_meas hderiv hinj]
  refine setIntegral_congr_fun hs_meas fun y hy => ?_
  have hx : φ.symm y ∈ φ.source := φ.map_target hy.1
  simp only [Function.comp_apply]
  rw [φ'.left_inv hy.2, chartJac_eq_mul I hx hy.2, smul_smul]
  congr 1
  ring

end Manifold
