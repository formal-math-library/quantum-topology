/-
The plane with two charts on half-planes that differ by a dilation, and its area.
-/
import Canon.Lemmas.LinearAlgebra.OrthonormalGramDet
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The plane with a dilating chart

`Manifold.ScalePlane` is the plane `ℂ` with the atlas of two charts, the identity on the
half-plane `re < 1` and `p ↦ 2 p` on the half-plane `-1 < re`. The preferred chart is the
dilation at the points of the open right half-plane and the identity at the other points. So
neither chart is defined on the whole plane, the tangent spaces on the two sides of the
imaginary axis are identified with the model `ℂ` through different charts, and the derivative
of the inverse of a chart, read in the preferred charts, is multiplication by `1`, `2` or
`1 / 2`.

The area form of the plane has in these coordinates the coefficient `1 / 4` on the right
half-plane and `1` elsewhere (`Manifold.ScalePlane.areaForm`). Its density in a chart, the
square root of the determinant of its matrix on the coordinate vector fields of the chart, is
constant, and Lebesgue measure is the one measure that has this density in every chart, on the
domain of the chart: the derivatives of the charts make up for the jump of the coefficient.

The file uses no notion of the library, so that tests about volumes on manifolds, and their
counter-proofs, can share it.

## Main definitions

* `Manifold.ScalePlane`: the plane, with instances `ChartedSpace ℂ`, `IsManifold 𝓘(ℝ, ℂ) ∞` and
  the topology, Borel structure and Lebesgue measure of `ℂ`.
* `Manifold.ScalePlane.chartScale`, `Manifold.ScalePlane.chartDomain`: the factor and the domain
  of the preferred chart at a point.
* `Manifold.ScalePlane.areaForm`: the area form in the coordinates of the preferred charts.

## Main results

* `Manifold.ScalePlane.mfderiv_extChartAt_symm_apply`: the derivative of the inverse of a chart.
* `Manifold.ScalePlane.sqrt_det_areaForm_mfderiv`: the density of the area form in a chart.
* `Manifold.ScalePlane.map_extChartAt_volume`: a chart multiplies areas by the square of its
  factor.
* `Manifold.ScalePlane.forall_map_extChartAt_eq_iff`: a measure has the density of the area form
  in the preferred chart at every point if and only if it is Lebesgue measure.
-/

open MeasureTheory Complex
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Manifold

/-- The plane `ℂ` with two charts, the identity on the half-plane `re < 1`, preferred at the
points `p` with `p.re ≤ 0`, and `p ↦ 2 p` on the half-plane `-1 < re`, preferred at the points
with `0 < p.re`. -/
def ScalePlane : Type := ℂ

namespace ScalePlane

/-- The topology of `ScalePlane` is the topology of `ℂ`. -/
instance : TopologicalSpace ScalePlane := inferInstanceAs (TopologicalSpace ℂ)

/-- The measure of `ScalePlane` is the Lebesgue measure of `ℂ`. -/
instance : MeasureSpace ScalePlane := inferInstanceAs (MeasureSpace ℂ)

/-- The measurable sets of `ScalePlane` are its Borel sets. -/
instance : BorelSpace ScalePlane := inferInstanceAs (BorelSpace ℂ)

/-- The point of `ScalePlane` with coordinate `z`. -/
def mk (z : ℂ) : ScalePlane := z

/-- The factor of the preferred chart at `p`: `2` on the open right half-plane and `1`
elsewhere. -/
def chartScale (p : ScalePlane) : ℝ := if 0 < Complex.re p then 2 else 1

/-- The factor of the preferred chart is `2` at the points of positive real part. -/
theorem chartScale_of_pos {z : ℂ} (h : 0 < z.re) : chartScale (mk z) = 2 := if_pos h

/-- The factor of the preferred chart is `1` at the points of real part at most `0`. -/
theorem chartScale_of_nonpos {z : ℂ} (h : z.re ≤ 0) : chartScale (mk z) = 1 :=
  if_neg (not_lt.mpr h)

/-- The factor of the preferred chart is positive at every point. -/
theorem chartScale_pos (p : ScalePlane) : 0 < chartScale p := by
  unfold chartScale
  split_ifs <;> norm_num

/-- The domain of the preferred chart at `p`: the half-plane `-1 < re` on the open right
half-plane, and the half-plane `re < 1` elsewhere. -/
def chartDomain (p : ScalePlane) : Set ScalePlane :=
  if 0 < Complex.re p then {q | -1 < Complex.re q} else {q | Complex.re q < 1}

/-- The domain of the preferred chart at a point of positive real part is the half-plane
`-1 < re`. -/
theorem chartDomain_of_pos {z : ℂ} (h : 0 < z.re) :
    chartDomain (mk z) = {q | -1 < Complex.re q} :=
  if_pos h

/-- The domain of the preferred chart at a point of real part at most `0` is the half-plane
`re < 1`. -/
theorem chartDomain_of_nonpos {z : ℂ} (h : z.re ≤ 0) :
    chartDomain (mk z) = {q | Complex.re q < 1} :=
  if_neg (not_lt.mpr h)

/-- The domain of the preferred chart at a point is open. -/
theorem isOpen_chartDomain (p : ScalePlane) : IsOpen (chartDomain p) := by
  unfold chartDomain
  split_ifs
  · exact isOpen_lt continuous_const Complex.continuous_re
  · exact isOpen_lt Complex.continuous_re continuous_const

/-- The identity chart of `ScalePlane`, on the half-plane `re < 1`. -/
def idChart : OpenPartialHomeomorph ScalePlane ℂ :=
  OpenPartialHomeomorph.ofSet {z : ℂ | z.re < 1}
    (isOpen_lt Complex.continuous_re continuous_const)

/-- The dilating chart `p ↦ 2 p` of `ScalePlane`, on the half-plane `-1 < re`. -/
def doubleChart : OpenPartialHomeomorph ScalePlane ℂ :=
  (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero : ℂ ≃ₜ ℂ).toOpenPartialHomeomorph.restrOpen
    {z : ℂ | -1 < z.re} (isOpen_lt continuous_const Complex.continuous_re)

/-- The charts `idChart` and `doubleChart` make `ScalePlane` a charted space over `ℂ`; the preferred
chart is `doubleChart` at the points of positive real part and `idChart` at the other points. -/
instance : ChartedSpace ℂ ScalePlane where
  atlas := {idChart, doubleChart}
  chartAt p := if 0 < Complex.re p then doubleChart else idChart
  mem_chart_source p := by
    split_ifs with h
    · exact ⟨trivial, lt_trans (by norm_num) h⟩
    · exact lt_of_le_of_lt (not_lt.mp h) one_pos
  chart_mem_atlas p := by
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- The preferred chart at `x` is multiplication by the factor `chartScale x`. -/
theorem coe_chartAt (x : ScalePlane) : ⇑(chartAt ℂ x) = fun q : ℂ => chartScale x • q := by
  change ⇑(if 0 < Complex.re x then doubleChart else idChart) = _
  unfold chartScale
  split_ifs
  · rfl
  · exact funext fun q : ℂ => (one_smul ℝ q).symm

/-- The inverse of the preferred chart at `x` is multiplication by the inverse of the factor
`chartScale x`. -/
theorem coe_chartAt_symm (x : ScalePlane) :
    ⇑(chartAt ℂ x).symm = fun y : ℂ => mk ((chartScale x)⁻¹ • y) := by
  change ⇑(if 0 < Complex.re x then doubleChart else idChart).symm = _
  unfold chartScale
  split_ifs
  · rfl
  · exact funext fun y : ℂ => (by simp [mk] : y = mk ((1 : ℝ)⁻¹ • y))

/-- The preferred chart at `x` is defined on the half-plane `chartDomain x`. -/
theorem chartAt_source (x : ScalePlane) : (chartAt ℂ x).source = chartDomain x := by
  change (if 0 < Complex.re x then doubleChart else idChart).source = _
  unfold chartDomain
  split_ifs
  · exact Set.univ_inter _
  · rfl

/-- The image of the preferred chart at `x`. -/
theorem chartAt_target (x : ScalePlane) :
    (chartAt ℂ x).target = (fun y : ℂ => mk ((chartScale x)⁻¹ • y)) ⁻¹' chartDomain x := by
  change (if 0 < Complex.re x then doubleChart else idChart).target = _
  unfold chartDomain chartScale
  split_ifs
  · exact Set.univ_inter _
  · ext y
    change y.re < 1 ↔ ((1 : ℝ)⁻¹ • y).re < 1
    rw [inv_one, one_smul]

/-- The extended chart at `x` is multiplication by the factor `chartScale x`. -/
theorem coe_extChartAt (x : ScalePlane) :
    ⇑(extChartAt 𝓘(ℝ, ℂ) x) = fun q : ℂ => chartScale x • q := by
  rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp, coe_chartAt]

/-- The inverse of the extended chart at `x` is multiplication by the inverse of the factor
`chartScale x`. -/
theorem coe_extChartAt_symm (x : ScalePlane) :
    ⇑(extChartAt 𝓘(ℝ, ℂ) x).symm = fun y : ℂ => mk ((chartScale x)⁻¹ • y) := by
  rw [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id, coe_chartAt_symm]

/-- The extended chart at `x` is defined on the half-plane `chartDomain x`. -/
theorem extChartAt_source (x : ScalePlane) : (extChartAt 𝓘(ℝ, ℂ) x).source = chartDomain x := by
  rw [_root_.extChartAt_source, chartAt_source]

/-- The image of the extended chart at `x` is the set of the `y` whose product with the inverse of
the factor `chartScale x` lies in `chartDomain x`. -/
theorem extChartAt_target (x : ScalePlane) : (extChartAt 𝓘(ℝ, ℂ) x).target =
    (fun y : ℂ => mk ((chartScale x)⁻¹ • y)) ⁻¹' chartDomain x := by
  rw [_root_.extChartAt_target, chartAt_target, modelWithCornersSelf_coe_symm, Set.preimage_id,
    modelWithCornersSelf_coe, Set.range_id, Set.inter_univ]

/-- The two charts are smoothly compatible, their coordinate changes being linear: the plane
with its two charts is a smooth manifold. -/
instance : IsManifold 𝓘(ℝ, ℂ) ∞ ScalePlane := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, ℂ) ∞ ScalePlane fun e e' he he' => ?_
  have key : ∀ e ∈ atlas ℂ ScalePlane, ∃ c : ℝ, (⇑e = fun q : ℂ => c • q) ∧
      ⇑e.symm = fun y : ℂ => c⁻¹ • y := by
    rintro e (rfl | rfl)
    · exact ⟨1, funext fun q : ℂ => (one_smul ℝ q).symm,
        funext fun y : ℂ => (by simp : y = (1 : ℝ)⁻¹ • y)⟩
    · exact ⟨2, rfl, rfl⟩
  obtain ⟨c, -, hc⟩ := key e he
  obtain ⟨c', hc', -⟩ := key e' he'
  refine ContDiff.contDiffOn ?_
  rw [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, OpenPartialHomeomorph.coe_trans, hc, hc']
  exact (contDiff_const_smul c').comp (contDiff_const_smul c⁻¹)

/-- The derivative of the inverse of the preferred chart at `x` is, in the preferred chart at
its value, multiplication by the quotient of the factors of the two charts. -/
theorem mfderiv_extChartAt_symm (x : ScalePlane) (y : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm y =
      (chartScale ((extChartAt 𝓘(ℝ, ℂ) x).symm y) * (chartScale x)⁻¹) •
        ContinuousLinearMap.id ℝ ℂ := by
  refine HasMFDerivAt.mfderiv ⟨?_, ?_⟩
  · rw [coe_extChartAt_symm]
    exact (continuous_const_smul _ : Continuous fun y : ℂ => (chartScale x)⁻¹ • y).continuousAt
  · have hw : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) y (extChartAt 𝓘(ℝ, ℂ) x).symm =
        ⇑((chartScale ((extChartAt 𝓘(ℝ, ℂ) x).symm y) * (chartScale x)⁻¹) •
          ContinuousLinearMap.id ℝ ℂ) := by
      funext z
      change extChartAt 𝓘(ℝ, ℂ) ((extChartAt 𝓘(ℝ, ℂ) x).symm y)
        ((extChartAt 𝓘(ℝ, ℂ) x).symm ((extChartAt 𝓘(ℝ, ℂ) y).symm z)) = _
      rw [coe_extChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, id_eq, coe_extChartAt_symm]
      exact smul_smul _ _ z
    rw [hw]
    exact (ContinuousLinearMap.hasFDerivAt _).hasFDerivWithinAt

/-- The derivative at `y` of the inverse of the extended chart at `x` multiplies a vector by the
factor of the preferred chart at the value, divided by the factor `chartScale x`. -/
theorem mfderiv_extChartAt_symm_apply (x : ScalePlane) (y v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm y v =
      (chartScale ((extChartAt 𝓘(ℝ, ℂ) x).symm y) * (chartScale x)⁻¹) • v := by
  rw [mfderiv_extChartAt_symm]
  rfl

/-- The area form `(v, w) ↦ v.re * w.im - v.im * w.re` of `ℂ`. -/
def planeArea : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (innerSL ℝ (E := ℂ)).comp (Complex.I • ContinuousLinearMap.id ℝ ℂ)

/-- The form `planeArea` takes on `v` and `w` the value `v.re * w.im - v.im * w.re`. -/
theorem planeArea_apply (v w : ℂ) : planeArea v w = v.re * w.im - v.im * w.re := by
  change ⟪Complex.I * v, w⟫_ℝ = _
  rw [Complex.inner]
  simp only [map_mul, conj_I, mul_re, mul_im, conj_re, conj_im, neg_re, neg_im, I_re, I_im]
  ring

/-- The area form of the plane in the coordinates of the preferred charts: at `p` it is the
area form of `ℂ` divided by the square of the factor of the preferred chart at `p`, since a
tangent vector with coordinates `v` at `p` is the vector `v / chartScale p` of the plane. -/
def areaForm (p : ScalePlane) :
    TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] ℝ :=
  ((chartScale p)⁻¹ ^ 2) • planeArea

/-- The form `areaForm p` takes on `v` and `w` the value `v.re * w.im - v.im * w.re` divided by the
square of the factor `chartScale p`. -/
theorem areaForm_apply (p : ScalePlane) (v w : ℂ) :
    areaForm p v w = (chartScale p)⁻¹ ^ 2 * (v.re * w.im - v.im * w.re) := by
  change (chartScale p)⁻¹ ^ 2 * planeArea v w = _
  rw [planeArea_apply]

/-- The determinant of the matrix of the area form at `p` on the multiples by `a` of the
vectors of the standard orthonormal basis of `ℂ`. -/
theorem det_areaForm_smul (p : ScalePlane) (a : ℝ) :
    Matrix.det (fun i j => areaForm p (a • stdOrthonormalBasis ℝ ℂ i)
      (a • stdOrthonormalBasis ℝ ℂ j)) = ((chartScale p)⁻¹ ^ 2 * a ^ 2) ^ 2 := by
  have h := OrthonormalBasis.det_bilin_eq Complex.orthonormalBasisOneI (stdOrthonormalBasis ℝ ℂ)
    ((((chartScale p)⁻¹ ^ 2 * a ^ 2) • planeArea).toLinearMap₁₂)
  rw [Matrix.det_fin_two] at h
  have hm : (fun i j => areaForm p (a • stdOrthonormalBasis ℝ ℂ i)
      (a • stdOrthonormalBasis ℝ ℂ j)) =
      Matrix.of fun i j => (((chartScale p)⁻¹ ^ 2 * a ^ 2) • planeArea).toLinearMap₁₂
        (stdOrthonormalBasis ℝ ℂ i) (stdOrthonormalBasis ℝ ℂ j) := by
    funext i j
    simp [areaForm_apply, planeArea_apply]
    ring
  rw [hm, h]
  simp [planeArea_apply]
  ring

/-- The density of the area form in the preferred chart at `x`: the square root of the
determinant of the matrix of `areaForm` on the coordinate vector fields of the chart is the
inverse square of the factor of the chart, at every point of the chart. -/
theorem sqrt_det_areaForm_mfderiv (x : ScalePlane) (y : ℂ) :
    √(Matrix.det fun i j => areaForm ((extChartAt 𝓘(ℝ, ℂ) x).symm y)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm y (stdOrthonormalBasis ℝ ℂ i))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm y (stdOrthonormalBasis ℝ ℂ j))) =
      (chartScale x)⁻¹ ^ 2 := by
  simp only [mfderiv_extChartAt_symm_apply]
  rw [det_areaForm_smul, Real.sqrt_sq (by positivity)]
  have h := (chartScale_pos ((extChartAt 𝓘(ℝ, ℂ) x).symm y)).ne'
  field_simp

/-- For a real `c ≠ 0` and a measurable set `s` of `ℂ`, the multiplication by `c` carries the
restriction of a measure `ν` to `s` to `c⁻²` times the restriction of Lebesgue measure to the
image of `s` if and only if `ν` and Lebesgue measure have the same restriction to `s`. -/
theorem map_smul_restrict_eq_iff (ν : Measure ℂ) {c : ℝ} (hc : c ≠ 0) {s : Set ℂ}
    (hs : MeasurableSet s) :
    Measure.map (fun q : ℂ => c • q) (ν.restrict s) =
        ENNReal.ofReal (c⁻¹ ^ 2) • volume.restrict ((fun y : ℂ => c⁻¹ • y) ⁻¹' s) ↔
      ν.restrict s = volume.restrict s := by
  have hpre : (fun q : ℂ => c • q) ⁻¹' ((fun y : ℂ => c⁻¹ • y) ⁻¹' s) = s := by
    ext q
    simp only [Set.mem_preimage, inv_smul_smul₀ hc]
  have key : ENNReal.ofReal (c⁻¹ ^ 2) • (volume : Measure ℂ).restrict
      ((fun y : ℂ => c⁻¹ • y) ⁻¹' s) = Measure.map (fun q : ℂ => c • q) (volume.restrict s) := by
    rw [← Measure.restrict_smul, ← abs_of_nonneg (by positivity : (0 : ℝ) ≤ c⁻¹ ^ 2), inv_pow,
      ← Complex.finrank_real_complex, ← Measure.map_addHaar_smul volume hc,
      Measure.restrict_map (measurable_const_smul c) (measurable_const_smul c⁻¹ hs), hpre]
  rw [key]
  exact (measurableEmbedding_const_smul₀ hc).map_injective.eq_iff

/-- The preferred chart at `x` carries Lebesgue measure on its domain to `(chartScale x)⁻²`
times Lebesgue measure on its image: it multiplies areas by `(chartScale x)²`. -/
theorem map_extChartAt_volume (x : ScalePlane) :
    ((volume : Measure ScalePlane).restrict (extChartAt 𝓘(ℝ, ℂ) x).source).map
        (extChartAt 𝓘(ℝ, ℂ) x) =
      ENNReal.ofReal ((chartScale x)⁻¹ ^ 2) •
        (volume : Measure ℂ).restrict (extChartAt 𝓘(ℝ, ℂ) x).target := by
  rw [extChartAt_source, extChartAt_target, coe_extChartAt]
  exact (map_smul_restrict_eq_iff volume (chartScale_pos x).ne'
    (isOpen_chartDomain x).measurableSet).mpr rfl

/-- A measure on `ScalePlane` has, in the preferred chart at `x`, the density of the area form
with respect to Lebesgue measure if and only if it is Lebesgue measure on the domain of the
chart. -/
theorem map_extChartAt_eq_iff (μ : Measure ScalePlane) (x : ScalePlane) :
    (μ.restrict (extChartAt 𝓘(ℝ, ℂ) x).source).map (extChartAt 𝓘(ℝ, ℂ) x) =
      (volume.restrict (extChartAt 𝓘(ℝ, ℂ) x).target).withDensity (fun y =>
        ENNReal.ofReal √(Matrix.det fun i j => areaForm ((extChartAt 𝓘(ℝ, ℂ) x).symm y)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm y (stdOrthonormalBasis ℝ ℂ i))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm y
            (stdOrthonormalBasis ℝ ℂ j)))) ↔
      μ.restrict (chartDomain x) = (volume : Measure ScalePlane).restrict (chartDomain x) := by
  simp only [sqrt_det_areaForm_mfderiv, extChartAt_source, extChartAt_target, coe_extChartAt,
    withDensity_const]
  exact map_smul_restrict_eq_iff μ (chartScale_pos x).ne' (isOpen_chartDomain x).measurableSet

/-- A measure on `ScalePlane` has, in the preferred chart at every point, the density of the
area form with respect to Lebesgue measure if and only if it is Lebesgue measure. -/
theorem forall_map_extChartAt_eq_iff (μ : Measure ScalePlane) :
    (∀ x : ScalePlane, (μ.restrict (extChartAt 𝓘(ℝ, ℂ) x).source).map (extChartAt 𝓘(ℝ, ℂ) x) =
      (volume.restrict (extChartAt 𝓘(ℝ, ℂ) x).target).withDensity (fun y =>
        ENNReal.ofReal √(Matrix.det fun i j => areaForm ((extChartAt 𝓘(ℝ, ℂ) x).symm y)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm y (stdOrthonormalBasis ℝ ℂ i))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm y
            (stdOrthonormalBasis ℝ ℂ j))))) ↔
      μ = volume := by
  simp only [map_extChartAt_eq_iff]
  constructor
  · intro h
    have hu : (chartDomain (mk 0) ∪ chartDomain (mk 1) : Set ScalePlane) = Set.univ := by
      rw [chartDomain_of_nonpos (by simp), chartDomain_of_pos (by simp)]
      exact Set.eq_univ_of_forall fun z => (lt_or_ge (Complex.re z) 1).imp id fun hz =>
        lt_of_lt_of_le (by norm_num) hz
    have h2 := Measure.restrict_union_congr.mpr ⟨h (mk 0), h (mk 1)⟩
    rwa [hu, Measure.restrict_univ, Measure.restrict_univ] at h2
  · rintro rfl x
    rfl

end ScalePlane

end Manifold
