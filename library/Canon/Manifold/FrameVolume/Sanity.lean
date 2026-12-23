/-
Tests for the volume measure of a frame of vector fields.
-/
import Canon.Manifold.FrameVolume
import Canon.Lemmas.Checks.FrameVolume
import Canon.Lemmas.Manifold.FrameMetric
import Canon.Lemmas.Manifold.FrameVolumeModel
import Canon.Lemmas.Manifold.ChartVolumeOverlap
import Canon.Lemmas.Manifold.CircleLength
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.Manifold.FrameComparison.Volume
import Canon.Lemmas.Manifold.TorusFrame
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# Tests for the volume of a frame

On a vector space the volume of a frame has the density `1 / μ (P x)` for the parallelepiped
`P x` spanned by the frame at `x`.  So an orthonormal basis of a Euclidean space, as a constant
frame, has Lebesgue measure as its volume, a frame scaled by `c` has the volume divided by
`|c| ^ dim`, and on the real line the frame `f • d/dx` has the density `1 / |f|`: the line with
the frame `(1 + x ^ 2) d/dx`, which is the angle coordinate of a half circle, has total volume
`π`.  On `Fin 3 → ℝ` the coordinate frame has Lebesgue measure as its volume and the frame
`∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)`, orthonormal for the product of the hyperbolic plane
with a line, has the density `exp (-x 0)`; for this volume the divergence theorem holds with
the divergences of the frame fields.

Every smooth frame is orthonormal for exactly one Riemannian metric, and its volume is the volume
measure `Riemannian.volumeMeasure` of that metric, with the density `√(det g_ij)` in every chart.

On a manifold with several charts the measures computed in the charts agree where the charts
overlap, and the volume restricted to the domain of a chart is the measure computed there.  On
every Hausdorff, σ-compact manifold without boundary the divergence theorem holds for the volume
of every smooth frame, with the divergences of the frame fields, and the volume is positive on
nonempty open sets; it is finite on compact sets, so a closed manifold has a finite positive
volume.  The volume of a second smooth frame has, with respect to the volume of the
first, the density `1 / |det A|` for the matrix `A` of the second frame in the first, a smooth
function of the point: the volumes of two metrics differ by the factor `√(det g' / det g)`.  The
flat torus `ℝᵈ / ℤᵈ`, a closed manifold, has with its coordinate frame the image of Lebesgue
measure on the unit box as volume, of total mass one.  On every manifold a constant invertible
change of the frame by a matrix `A` divides the volume by `|det A|`; so the circle `ℝ / ℤ` with
the frame `(2 π)⁻¹ ∂/∂t`, the unit circle with its unit speed field, has length `2 π`.

The unit circle of the complex plane, with its stereographic charts, is a closed manifold which
is not a quotient of a vector space and which no chart covers: its rotation field has a volume
of total mass `2 π`, the open arc without the point `-1` has length `2 π` and that point has
length zero.
-/

namespace Manifold

open MeasureTheory Module Set
open scoped Manifold ContDiff ENNReal Pointwise

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- The volume of a frame does not depend on the order of its fields: reindexing the family by
a bijection of the index types does not change the volume measure. -/
theorem frameVolume_comp_equiv (e : ι → (x : M) → TangentSpace I x) (σ : ι' ≃ ι) :
    frameVolume (fun i => e (σ i)) = frameVolume e := by
  unfold frameVolume chartVolume
  congr 1
  funext x₀
  congr 2
  funext y
  congr 2
  exact parallelepiped_comp_equiv (fun i => tangentCoordChange I ((extChartAt I x₀).symm y) x₀
    ((extChartAt I x₀).symm y) (e i ((extChartAt I x₀).symm y))) σ

/-- **The volume of a changed frame.**  On every manifold, replacing the fields of a frame by
their combinations with the rows of an invertible constant matrix `A` divides the volume by
`|det A|`: the parallelepipeds of the new frame are `|det A|` times as large.  So the volume is
that of the metric for which the frame is orthonormal: it does not change under constant
rotations and reflections of the frame, and scaling the fields by `c` divides it by
`|c| ^ dim`. -/
theorem frameVolume_sum_smul [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {A : Matrix ι ι ℝ} (hA : IsUnit A.det) :
    frameVolume (fun i x => ∑ j, A i j • e j x) = (ENNReal.ofReal |A.det|)⁻¹ • frameVolume e :=
  frameVolume_matrix_smul he hA

/-- The volume of a frame is at least the measure computed in each chart. -/
theorem chartVolume_le_frameVolume (e : ι → (x : M) → TangentSpace I x) (x₀ : M) :
    chartVolume e x₀ ≤ frameVolume e :=
  le_iSup (fun x => chartVolume e x) x₀

/-- On the domain of each chart the volume of a family of vector fields is the measure computed
in that chart: the supremum over all charts glues these measures and adds nothing to them. -/
theorem frameVolume_restrict_source (e : ι → (x : M) → TangentSpace I x) (x₀ : M) :
    (frameVolume e).restrict (chartAt H x₀).source = chartVolume e x₀ :=
  frameVolume_restrict_chartAt_source e x₀

/-- On the overlap of the domains of two charts the volume of a family of vector fields is the
measure computed in either chart, so the two charts compute the same measure there.  Both
Lebesgue measure and the volume of the parallelepiped of the family are multiplied by the
absolute value of the determinant of the derivative of the change of coordinates. -/
theorem frameVolume_restrict_inter_source (e : ι → (x : M) → TangentSpace I x) (x₀ x₁ : M) :
    (frameVolume e).restrict ((chartAt H x₀).source ∩ (chartAt H x₁).source) =
        (chartVolume e x₀).restrict (chartAt H x₁).source ∧
      (frameVolume e).restrict ((chartAt H x₀).source ∩ (chartAt H x₁).source) =
        (chartVolume e x₁).restrict (chartAt H x₀).source := by
  have h : (frameVolume e).restrict ((chartAt H x₀).source ∩ (chartAt H x₁).source) =
      (chartVolume e x₁).restrict (chartAt H x₀).source := by
    rw [← Measure.restrict_restrict (chartAt H x₀).open_source.measurableSet,
      frameVolume_restrict_chartAt_source]
  exact ⟨h.trans (chartVolume_restrict_comm e x₀ x₁).symm, h⟩

/-- The volume does not depend on the Haar measure chosen on the model space.  For every additive
Haar measure `μ` on `E`, the volume of a family of vector fields on any manifold is the supremum
over the charts of the measures with density `1 / μ (parallelepiped of the family)` with respect
to `μ`: the normalisation of `μ` cancels between the density and the measure. -/
theorem frameVolume_eq_iSup_map_withDensity (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : ι → (x : M) → TangentSpace I x) :
    frameVolume e = ⨆ x₀ : M, Measure.map (extChartAt I x₀).symm
      ((μ.restrict (extChartAt I x₀).target).withDensity fun y =>
        (μ (parallelepiped fun i =>
          tangentCoordChange I ((extChartAt I x₀).symm y) x₀ ((extChartAt I x₀).symm y)
            (e i ((extChartAt I x₀).symm y))))⁻¹) := by
  unfold frameVolume chartVolume
  congr 1
  funext x₀
  rw [← restrict_withDensity (measurableSet_extChartAt_target I x₀),
    ← restrict_withDensity (measurableSet_extChartAt_target I x₀),
    withDensity_inv_parallelepiped_eq μ (finBasis ℝ E).addHaar fun i y =>
      tangentCoordChange I ((extChartAt I x₀).symm y) x₀ ((extChartAt I x₀).symm y)
        (e i ((extChartAt I x₀).symm y))]

/-- A measurable set inside the domain of a chart has the volume computed in that chart, whatever
the other charts are. -/
theorem frameVolume_apply_eq_chartVolume (e : ι → (x : M) → TangentSpace I x) (x₀ : M)
    {s : Set M} (hs : MeasurableSet s) (hsub : s ⊆ (chartAt H x₀).source) :
    frameVolume e s = chartVolume e x₀ s :=
  frameVolume_apply_of_subset e x₀ hs hsub

/-- **The divergence theorem for the volume of a frame.**  On every Hausdorff, σ-compact
manifold without boundary and for every smooth frame, the integral of `e i w + (div e i) * w`
for the volume of the frame vanishes for every continuously differentiable real function `w`
with compact support, where the divergence of the frame field `e i` is the sum of structure
functions `Manifold.frameDivergence`.  This is the property of the Riemannian volume of the
metric for which the frame is orthonormal which fixes it up to a constant factor on each
component; in a chart it is the divergence theorem of the model space for the density of the
definition. -/
theorem integral_frameDeriv_add_frameDivergence_mul_eq_zero [T2Space M] [SigmaCompactSpace M]
    [BoundarylessManifold I M] {e : ι → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (i : ι) {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) 1 w)
    (hc : HasCompactSupport w) :
    ∫ x, (frameDeriv e i w x + frameDivergence he i x * w x) ∂frameVolume e = 0 :=
  integral_frameDeriv_add_frameDivergence_smul he i hw hc

/-- The volume of a smooth frame on a manifold without boundary is positive on every nonempty
open set: in a chart its density with respect to Lebesgue measure is positive. -/
theorem frameVolume_pos_of_isOpen [BoundarylessManifold I M]
    {e : ι → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ) {U : Set M}
    (hU : IsOpen U) (hne : U.Nonempty) : 0 < frameVolume e U := by
  have := isOpenPosMeasure_frameVolume he
  exact hU.measure_pos (frameVolume e) hne

/-- The volume of a smooth frame is finite on every compact set: every point has a
neighbourhood of finite volume. -/
theorem frameVolume_lt_top_of_isCompact {e : ι → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {K : Set M} (hK : IsCompact K) : frameVolume e K < ⊤ := by
  have := isLocallyFiniteMeasure_frameVolume he
  exact hK.measure_lt_top

/-- A closed manifold with a smooth frame has a finite positive volume. -/
theorem frameVolume_univ_pos_and_lt_top [CompactSpace M] [Nonempty M]
    [BoundarylessManifold I M] {e : ι → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) : 0 < frameVolume e univ ∧ frameVolume e univ < ⊤ :=
  ⟨frameVolume_pos_of_isOpen he isOpen_univ univ_nonempty,
    frameVolume_lt_top_of_isCompact he isCompact_univ⟩

/-- **The volumes of two frames.**  Let `e` and `e'` be two smooth frames on a σ-compact manifold
without boundary, and `A x` the matrix of `e'` in `e` at `x`, with rows the coefficients
`he.coeff j x (e' i x)` of `e' i x` in the basis `e j x`.  Then the volume of `e'` has the
density `1 / |det (A x)|` with respect to the volume of `e`.  This is the change of the
Riemannian volume with the metric, by the factor `√(det g' / det g)`; for a constant matrix it is
`Manifold.frameVolume_sum_smul`, and the density is `1` when the matrices `A x` are rotations or
reflections, that is when the two frames are orthonormal for the same metric. -/
theorem frameVolume_eq_withDensity_of_frames [SigmaCompactSpace M] [BoundarylessManifold I M]
    [DecidableEq ι] {e e' : ι → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) :
    frameVolume e' = (frameVolume e).withDensity fun x =>
      ENNReal.ofReal |(Matrix.of fun i j => he.coeff j x (e' i x)).det|⁻¹ :=
  frameVolume_eq_withDensity_frameRatio he he'

/-- Two smooth frames which are orthonormal for the same metric have the same volume: if at
every point the matrix of `e'` in `e` has determinant `1` or `-1`, as orthogonal matrices do,
then `frameVolume e' = frameVolume e`.  The volume is that of the metric, not of the frame. -/
theorem frameVolume_eq_of_abs_det_eq_one [SigmaCompactSpace M] [BoundarylessManifold I M]
    [DecidableEq ι] {e e' : ι → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hdet : ∀ x, |(Matrix.of fun i j => he.coeff j x (e' i x)).det| = 1) :
    frameVolume e' = frameVolume e := by
  rw [frameVolume_eq_withDensity_of_frames he he']
  simp only [hdet, inv_one, ENNReal.ofReal_one]
  exact withDensity_one

end General

section Metric

open Bundle

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin n → (x : M) → TangentSpace (𝓡 n) x}

/-- **The volume of a frame is that of its metric.**  If the frame `e` is orthonormal for a
Riemannian metric `g`, its volume is the volume measure of `g`, which has the density
`√(det g_ij)` in every chart. -/
theorem frameVolume_eq_volumeMeasure
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)}
    (he : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) :
    frameVolume e = Riemannian.volumeMeasure g :=
  Checks.FrameVolume.frameVolume_eq_volumeMeasure he

/-- Every smooth frame is orthonormal for exactly one Riemannian metric, and has its volume. -/
theorem existsUnique_metric_frameVolume_eq
    (he : IsLocalFrameOn (𝓡 n) (EuclideanSpace ℝ (Fin n)) ∞ e univ) :
    ∃! g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x),
      (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
        frameVolume e = Riemannian.volumeMeasure g := by
  obtain ⟨g, hg⟩ := exists_metric_orthonormal he
  refine ⟨g, ⟨hg, frameVolume_eq_volumeMeasure hg⟩, fun g' ⟨hg', _⟩ => ?_⟩
  have h : g'.inner = g.inner := by
    funext x
    refine ContinuousLinearMap.coe_injective ((he.toBasisAt (mem_univ x)).ext fun i =>
      ContinuousLinearMap.coe_injective ((he.toBasisAt (mem_univ x)).ext fun j => ?_))
    rw [he.toBasisAt_coe, he.toBasisAt_coe]
    exact (hg' x i j).trans (hg x i j).symm
  cases g
  cases g'
  cases h
  rfl

end Metric

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

/-- On a finite-dimensional real vector space, as a manifold over itself, the volume of a family
`e` of vector fields has the density `1 / μ (P x)` with respect to any additive Haar measure
`μ`, where `P x` is the parallelepiped spanned by the vectors `e i x`. -/
theorem frameVolume_eq_withDensity (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : ι → (x : E) → TangentSpace 𝓘(ℝ, E) x) :
    frameVolume e = μ.withDensity fun y => (μ (parallelepiped fun i => (e i y : E)))⁻¹ :=
  frameVolume_vectorSpace μ e

/-- The volume of a constant family `v` of vector fields on a vector space is Haar measure
divided by the measure of the parallelepiped spanned by `v`. -/
theorem frameVolume_const (μ : Measure E) [μ.IsAddHaarMeasure] (v : ι → E) :
    frameVolume (I := 𝓘(ℝ, E)) (fun i _ => v i : ι → (x : E) → TangentSpace 𝓘(ℝ, E) x) =
      (μ (parallelepiped v))⁻¹ • μ :=
  frameVolume_vectorSpace_const μ v

end VectorSpace

section Euclidean

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {ι : Type*} [Fintype ι]

/-- The flat metric: an orthonormal basis of a Euclidean space, taken as a constant frame, has
Lebesgue measure as its volume. -/
theorem frameVolume_orthonormalBasis (b : OrthonormalBasis ι ℝ F) :
    frameVolume (I := 𝓘(ℝ, F)) (fun i _ => b i : ι → (x : F) → TangentSpace 𝓘(ℝ, F) x) =
      volume := by
  rw [frameVolume_vectorSpace_const volume, b.volume_parallelepiped, inv_one, one_smul]

/-- On the Euclidean space of dimension `n` the frame of the coordinate vectors has Lebesgue
measure as its volume. -/
theorem frameVolume_euclideanSpace (n : ℕ) :
    frameVolume (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (fun i _ => EuclideanSpace.basisFun (Fin n) ℝ i :
        Fin n → (x : EuclideanSpace ℝ (Fin n)) →
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) = volume :=
  frameVolume_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)

/-- Scaling: the frame `c • b i`, for an orthonormal basis `b` and a real `c`, is orthonormal
for the flat metric divided by `c ^ 2`, and its volume is Lebesgue measure divided by
`|c| ^ dim`.  So longer frame vectors give a smaller volume. -/
theorem frameVolume_smul_orthonormalBasis (b : OrthonormalBasis ι ℝ F) (c : ℝ) :
    frameVolume (I := 𝓘(ℝ, F)) (fun i _ => c • b i : ι → (x : F) → TangentSpace 𝓘(ℝ, F) x) =
      (ENNReal.ofReal |c ^ finrank ℝ F|)⁻¹ • volume := by
  rw [frameVolume_vectorSpace_const volume]
  have h : parallelepiped (fun i => c • b i) = c • parallelepiped b := by
    have := image_parallelepiped (c • (LinearMap.id : F →ₗ[ℝ] F)) b
    rw [← image_smul]
    exact this.symm
  rw [h, Measure.addHaar_smul, b.volume_parallelepiped, mul_one]

end Euclidean

section Line

/-- The parallelepiped spanned by one real number `a` is the segment between `0` and `a`. -/
theorem parallelepiped_fin_one (a : ℝ) : parallelepiped (fun _ : Fin 1 => a) = uIcc 0 a := by
  rw [parallelepiped_eq_sum_segment, Fin.sum_univ_one, segment_eq_uIcc]

/-- On the real line the volume of the frame `f • d/dx` has the density `1 / |f|` with respect
to Lebesgue measure. -/
theorem frameVolume_real (f : ℝ → ℝ) :
    frameVolume (I := 𝓘(ℝ, ℝ)) (fun _ x => f x : Fin 1 → (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x) =
      volume.withDensity fun x => (ENNReal.ofReal |f x|)⁻¹ := by
  refine (frameVolume_vectorSpace volume _).trans ?_
  congr 1
  funext x
  rw [parallelepiped_fin_one, Real.volume_interval, sub_zero]

/-- For the constant frame `c • d/dx` on the line, `c ≠ 0`, the unit interval has volume
`1 / |c|`: its length for the metric in which `c • d/dx` is a unit vector. -/
theorem frameVolume_real_const_Icc (c : ℝ) (hc : c ≠ 0) :
    frameVolume (I := 𝓘(ℝ, ℝ)) (fun _ _ => c : Fin 1 → (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x)
      (Icc 0 1) = ENNReal.ofReal (1 / |c|) := by
  have h := frameVolume_real fun _ => c
  rw [h, withDensity_const, Measure.smul_apply, Real.volume_Icc,
    sub_zero, ENNReal.ofReal_one, smul_eq_mul, mul_one, one_div,
    ENNReal.ofReal_inv_of_pos (abs_pos.mpr hc)]

/-- The volume of the frame `2 • d/dx` is not Lebesgue measure: it gives the unit interval the
volume `1 / 2`. -/
theorem frameVolume_real_two_ne_volume :
    frameVolume (I := 𝓘(ℝ, ℝ))
      (fun _ _ => (2 : ℝ) : Fin 1 → (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x) ≠ volume := by
  intro h
  have h1 := frameVolume_real_const_Icc 2 two_ne_zero
  rw [h, Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by positivity)]
    at h1
  norm_num at h1

/-- The line with the frame `(1 + x ^ 2) • d/dx` has total volume `π`.  Under `x = tan θ` this
frame is `d/dθ` on the open half circle of angles between `-π / 2` and `π / 2`, whose length
is `π`. -/
theorem frameVolume_one_add_sq_univ :
    frameVolume (I := 𝓘(ℝ, ℝ))
      (fun _ x => (1 + x ^ 2 : ℝ) : Fin 1 → (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x) univ =
      ENNReal.ofReal Real.pi := by
  have h := frameVolume_real fun x => 1 + x ^ 2
  rw [h, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← integral_univ_inv_one_add_sq,
    ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq
      (Filter.Eventually.of_forall fun x => by positivity)]
  refine lintegral_congr fun x => ?_
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  rw [abs_of_pos hpos, ENNReal.ofReal_inv_of_pos hpos]

/-- Where the family is linearly dependent the density is infinite: for the zero vector field
on the line every set of positive Lebesgue measure has infinite volume. -/
theorem frameVolume_real_zero (s : Set ℝ) (hs : volume s ≠ 0) :
    frameVolume (I := 𝓘(ℝ, ℝ))
      (fun _ _ => (0 : ℝ) : Fin 1 → (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x) s = ⊤ := by
  have h := frameVolume_real fun _ => 0
  rw [h, withDensity_const, Measure.smul_apply, abs_zero,
    ENNReal.ofReal_zero, ENNReal.inv_zero, smul_eq_mul, ENNReal.top_mul hs]

end Line

section Triples

/-- The coordinate frame of `Fin 3 → ℝ` has Lebesgue measure as its volume. -/
theorem frameVolume_stdFrame_eq_volume :
    frameVolume stdFrame = (volume : Measure (Fin 3 → ℝ)) :=
  frameVolume_stdFrame

/-- The frame `∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)` of `Fin 3 → ℝ`, orthonormal for the
product of the hyperbolic plane with a line, has the volume with density `exp (-x 0)` with
respect to Lebesgue measure. -/
theorem frameVolume_expFrame_eq_withDensity :
    frameVolume expFrame =
      (volume : Measure (Fin 3 → ℝ)).withDensity fun x => ENNReal.ofReal (Real.exp (-x 0)) :=
  frameVolume_expFrame

/-- The frame `s i • ∂/∂(x i)` of multiples of the coordinate fields of `Fin 3 → ℝ` has the
volume with density `1 / |s 0 * s 1 * s 2|` with respect to Lebesgue measure. -/
theorem frameVolume_diagFrame_eq_withDensity (s : Fin 3 → (Fin 3 → ℝ) → ℝ) :
    frameVolume (diagFrame s) =
      (volume : Measure (Fin 3 → ℝ)).withDensity fun x => (∏ i, ENNReal.ofReal |s i x|)⁻¹ :=
  frameVolume_diagFrame_prod s

/-- The volume of a frame is the one of its divergence theorem.  On `Fin 3 → ℝ` with the frame
`∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)`, whose first field has divergence `-1`, the integral
of `e i w + (div e i) * w` for the volume of the frame vanishes, for every continuously
differentiable real function `w` with compact support. -/
theorem integral_frameDeriv_add_frameDivergence_expFrame {w : (Fin 3 → ℝ) → ℝ}
    (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) (i : Fin 3) :
    ∫ x, (frameDeriv expFrame i w x + frameDivergence isLocalFrameOn_expFrame i x * w x)
      ∂frameVolume expFrame = 0 := by
  obtain ⟨-, -, h⟩ := integral_smul_frameDeriv_expFrame hw hc
    (contDiff_const : ContDiff ℝ 1 fun _ : Fin 3 → ℝ => (1 : ℝ)) i
  have hd : ∀ x : Fin 3 → ℝ, frameDeriv expFrame i (fun _ : Fin 3 → ℝ => (1 : ℝ)) x = 0 := by
    intro x
    rw [frameDeriv_expFrame_apply]
    simp
  simp only [hd, smul_eq_mul, mul_zero, integral_zero, mul_one] at h
  linarith

end Triples

section Torus

open FlatTorus

/-- On the flat torus `ℝᵈ / ℤᵈ`, a closed manifold covered by the charts around its points, the
volume of the frame of coordinate vector fields is the image of Lebesgue measure on the unit box
`[0, 1)ᵈ` under the covering projection. -/
theorem frameVolume_torusFrame_eq_map (d : ℕ) :
    frameVolume (torusFrame (d := d)) =
      Measure.map (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) (volume.restrict (unitBox d)) :=
  frameVolume_torusFrame

/-- The flat torus has total volume one for its coordinate frame. -/
theorem frameVolume_torusFrame_univ (d : ℕ) : frameVolume (torusFrame (d := d)) univ = 1 := by
  rw [frameVolume_torusFrame_eq_haar]
  exact measure_univ

/-- **The circle of length `2 π`.**  On the circle `ℝ / ℤ`, a closed manifold, the frame
`(2 π)⁻¹ ∂/∂t` is the unit speed field of the circle of radius one, whose angle is `2 π t`.  Its
volume has total mass `2 π`, the length of the unit circle. -/
theorem frameVolume_circle_univ :
    frameVolume (fun (_ : Fin 1) (q : FlatTorus 1) =>
      (2 * Real.pi)⁻¹ • torusFrame (d := 1) 0 q) univ = ENNReal.ofReal (2 * Real.pi) := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdet : Matrix.det ((2 * Real.pi)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (2 * Real.pi)⁻¹ := by
    simp
  have hA : IsUnit (Matrix.det ((2 * Real.pi)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
    rw [hdet]
    exact (inv_pos.mpr hpos).ne'.isUnit
  have h := frameVolume_matrix_smul (isLocalFrameOn_torusFrame (d := 1)) hA
  have he : (fun (i : Fin 1) (x : FlatTorus 1) =>
      ∑ j, ((2 * Real.pi)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) i j • torusFrame j x) =
      fun (_ : Fin 1) (q : FlatTorus 1) => (2 * Real.pi)⁻¹ • torusFrame (d := 1) 0 q := by
    funext i x
    rw [Fin.sum_univ_one, Subsingleton.elim i 0]
    simp
  rw [he, hdet, abs_of_pos (inv_pos.mpr hpos), ENNReal.ofReal_inv_of_pos hpos, inv_inv] at h
  rw [h, Measure.smul_apply, frameVolume_torusFrame_univ, smul_eq_mul, mul_one]

end Torus

section Circle

/-- **The unit circle has length `2 π`.**  The unit circle `Circle` of the complex plane is a
closed manifold whose charts are the stereographic projections from its points: no chart
contains the whole circle, and the changes of charts are not affine.  Its rotation field
`Manifold.circleRotationField`, the velocity of the rotations `t ↦ z * exp (i t)`, has a volume
of total mass `2 π` (for the Borel sets of the circle). -/
theorem frameVolume_circle_univ_eq_two_pi [MeasurableSpace Circle] [BorelSpace Circle] :
    frameVolume (I := 𝓡 1) (fun (_ : Fin 1) (z : Circle) => circleRotationField z) univ =
      ENNReal.ofReal (2 * Real.pi) :=
  frameVolume_circleRotationField_univ

/-- **Arcs of the unit circle.**  For the volume of the rotation field, the open arc of the unit
circle from `exp (-i π)` to `exp (i π)`, the circle without the point `-1`, has length `2 π`, and
the remaining point has length zero: the volume has no atom there. -/
theorem frameVolume_circle_arc_and_point [MeasurableSpace Circle] [BorelSpace Circle] :
    frameVolume (I := 𝓡 1) (fun (_ : Fin 1) (z : Circle) => circleRotationField z)
        (Circle.exp '' Ioo (-Real.pi) Real.pi) = ENNReal.ofReal (2 * Real.pi) ∧
      frameVolume (I := 𝓡 1) (fun (_ : Fin 1) (z : Circle) => circleRotationField z)
        {Circle.exp Real.pi} = 0 := by
  have hπ := Real.pi_pos
  have hinj : InjOn Circle.exp (Ioc (-Real.pi) Real.pi) := Circle.exp_injOn_Ioc (by linarith)
  have h1 : Circle.exp '' Ioo (-Real.pi) Real.pi = {Circle.exp Real.pi}ᶜ := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩ heq
      exact ht.2.ne (hinj ⟨ht.1, ht.2.le⟩ ⟨by linarith, le_rfl⟩ heq)
    · intro hz
      refine ⟨Complex.arg (z : ℂ), ⟨Complex.neg_pi_lt_arg _,
        lt_of_le_of_ne (Complex.arg_le_pi _) fun h => hz ?_⟩, Circle.exp_arg z⟩
      rw [mem_singleton_iff, ← Circle.exp_arg z, h]
  have h2 : Circle.exp '' {Real.pi} = {Circle.exp Real.pi} := image_singleton
  have hpt : frameVolume (I := 𝓡 1) (fun (_ : Fin 1) (z : Circle) => circleRotationField z)
      {Circle.exp Real.pi} = 0 := by
    have h := frameVolume_circleRotationField_image (A := {Real.pi})
      (measurableSet_singleton Real.pi) (injOn_singleton _ _) (Circle.exp Real.pi)
      (by rw [h2]; exact singleton_subset_iff.2 (mem_chart_source _ _))
      (by rw [h2]; exact measurableSet_singleton _)
    rw [h2] at h
    rw [h, Real.volume_singleton]
  refine ⟨?_, hpt⟩
  have h3 := measure_add_measure_compl (μ := frameVolume (I := 𝓡 1)
    (fun (_ : Fin 1) (z : Circle) => circleRotationField z))
    (measurableSet_singleton (Circle.exp Real.pi))
  rw [hpt, zero_add, frameVolume_circleRotationField_univ] at h3
  rw [h1]
  exact h3

end Circle

end Manifold
