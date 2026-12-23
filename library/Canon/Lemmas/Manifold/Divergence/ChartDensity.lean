/-
The density of the volume of a frame in a chart, and the divergence of the frame fields there.
-/
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.Manifold.Divergence.ChartField
import Canon.Lemmas.Manifold.Divergence.Determinant

/-!
# The volume of a frame in a chart and the divergence of the frame fields

Let `e` be a smooth frame on a manifold without boundary.  In the chart at `x₀` the volume
`Manifold.frameVolume e` has the density `Manifold.chartDensity e x₀` with respect to Lebesgue
measure.  On the image of the chart this density is finite, positive and smooth, and the
divergence for Lebesgue measure of the field `e i`, read in the chart and multiplied by the
density, is the density times `Manifold.frameDivergence he i`: the sum of structure functions
which defines the divergence of a frame field is the divergence for the volume of the frame.

## Main results

* `Manifold.exists_basis_chartVectorField`: the frame read in a chart is a basis at every point.
* `Manifold.contDiffOn_toReal_chartDensity`: the density is smooth.
* `Manifold.trace_fderiv_toReal_chartDensity_smul_chartVectorField`: the divergence of a frame
  field in a chart.
-/

open MeasureTheory Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
/-- At a point of the image of a chart, a frame read in the chart is a basis of the model space,
and the coordinates in this basis of a tangent vector read in the chart are its coefficients in
the frame. -/
theorem exists_basis_chartVectorField (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) :
    ∃ B : Basis ι ℝ E, (∀ j, B j = chartVectorField (e j) x₀ y) ∧
      ∀ (j : ι) (w : TangentSpace I ((extChartAt I x₀).symm y)),
        B.coord j ((mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y).inverse w) =
          he.coeff j ((extChartAt I x₀).symm y) w := by
  obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt_symm (I := I) x₀ hy
  refine ⟨(he.toBasisAt (mem_univ ((extChartAt I x₀).symm y))).map L.symm.toLinearEquiv,
    fun j => ?_, fun j w => ?_⟩
  · have h1 := (he.toBasisAt (mem_univ ((extChartAt I x₀).symm y))).map_apply
      L.symm.toLinearEquiv j
    have h2 : (L.symm : TangentSpace I ((extChartAt I x₀).symm y) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) y) =
        (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y).inverse := by
      rw [← hL, ContinuousLinearMap.inverse_equiv]
    refine h1.trans ?_
    rw [he.toBasisAt_coe]
    exact congrArg (fun T : TangentSpace I ((extChartAt I x₀).symm y) →L[ℝ]
      TangentSpace 𝓘(ℝ, E) y => T (e j ((extChartAt I x₀).symm y))) h2
  · rw [← hL, ContinuousLinearMap.inverse_equiv]
    have key : ∀ {F F' : Type _} [AddCommGroup F] [Module ℝ F] [AddCommGroup F'] [Module ℝ F']
        (b : Basis ι ℝ F) (f : F ≃ₗ[ℝ] F') (w : F), (b.map f).coord j (f w) = b.coord j w := by
      intro F F' _ _ _ _ b f w
      simp [Basis.coord_apply]
    rw [IsLocalFrameOn.coeff, dif_pos (mem_univ _)]
    exact key _ _ w

omit [BoundarylessManifold I M] [IsManifold I ∞ M] in
/-- The density of the chart volume at a point of the image of the chart, in terms of the
determinant of the frame read in the chart in any basis. -/
theorem chartDensity_eq_of_basis [DecidableEq ι] [BoundarylessManifold I M] [IsManifold I ∞ M]
    (e : ι → (x : M) → TangentSpace I x) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) (B : Basis ι ℝ E) :
    chartDensity e x₀ y =
      (ENNReal.ofReal |B.det fun j => chartVectorField (e j) x₀ y| *
        (finBasis ℝ E).addHaar (parallelepiped B))⁻¹ := by
  unfold chartDensity
  rw [← addHaar_parallelepiped_eq_mul]
  congr 3
  funext j
  exact tangentCoordChange_apply_eq_chartVectorField (e j) x₀ hy

/-- The real density of the chart volume at a point of the image of the chart is a constant
divided by the absolute value of the determinant of the frame read in the chart. -/
theorem toReal_chartDensity_eq_of_basis [DecidableEq ι]
    (e : ι → (x : M) → TangentSpace I x) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) (B : Basis ι ℝ E) :
    (chartDensity e x₀ y).toReal =
      ((finBasis ℝ E).addHaar (parallelepiped B)).toReal⁻¹ /
        |B.det fun j => chartVectorField (e j) x₀ y| := by
  rw [chartDensity_eq_of_basis e x₀ hy B, ENNReal.toReal_inv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), mul_inv, div_eq_mul_inv, mul_comm]

/-- The density of the chart volume of a frame is finite on the image of the chart. -/
theorem chartDensity_ne_top (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) : chartDensity e x₀ y ≠ ⊤ := by
  classical
  obtain ⟨B, hB, -⟩ := exists_basis_chartVectorField he x₀ hy
  have h1 : (B.det fun j => chartVectorField (e j) x₀ y) = 1 := by
    have : (fun j => chartVectorField (e j) x₀ y) = B := funext fun j => (hB j).symm
    rw [this, B.det_self]
  rw [chartDensity_eq_of_basis e x₀ hy B, h1, abs_one, ENNReal.ofReal_one, one_mul]
  refine ENNReal.inv_ne_top.2 ?_
  rw [← Basis.coe_parallelepiped]
  exact (Measure.measure_pos_of_nonempty_interior _ B.parallelepiped.interior_nonempty).ne'

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Fintype ι]
  [BoundarylessManifold I M] in
/-- The fields of a smooth frame are smooth maps into the tangent bundle. -/
theorem contMDiff_totalSpace_of_isLocalFrameOn (he : IsLocalFrameOn I E ∞ e univ) (j : ι) :
    ContMDiff I I.tangent ∞ fun x => (⟨x, e j x⟩ : TangentBundle I M) :=
  contMDiffOn_univ.1 (he.contMDiffOn j)

/-- The real density of the chart volume of a smooth frame is positive on the image of the
chart. -/
theorem toReal_chartDensity_pos (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) : 0 < (chartDensity e x₀ y).toReal := by
  classical
  obtain ⟨B, hB, -⟩ := exists_basis_chartVectorField he x₀ hy
  have h1 : (B.det fun j => chartVectorField (e j) x₀ y) = 1 := by
    have : (fun j => chartVectorField (e j) x₀ y) = B := funext fun j => (hB j).symm
    rw [this, B.det_self]
  rw [toReal_chartDensity_eq_of_basis e x₀ hy B, h1, abs_one, div_one, inv_pos,
    ← Basis.coe_parallelepiped]
  exact ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior _ B.parallelepiped.interior_nonempty).ne'
    B.parallelepiped.isCompact.measure_lt_top.ne

/-- The real density of the chart volume of a smooth frame is a smooth function on the image of
the chart. -/
theorem contDiffOn_toReal_chartDensity (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) :
    ContDiffOn ℝ ∞ (fun y => (chartDensity e x₀ y).toReal) (extChartAt I x₀).target := by
  classical
  intro y hy
  have hT := (isOpen_extChartAt_target_of_boundaryless (I := I) x₀).mem_nhds hy
  obtain ⟨B, hB, -⟩ := exists_basis_chartVectorField he x₀ hy
  have hX : ∀ j, ContDiffAt ℝ ∞ (chartVectorField (e j) x₀) y := fun j =>
    (contDiffOn_chartVectorField (contMDiff_totalSpace_of_isLocalFrameOn he j) x₀).contDiffAt hT
  have heq : (fun y => (chartDensity e x₀ y).toReal) =ᶠ[𝓝 y]
      fun y' => ((finBasis ℝ E).addHaar (parallelepiped B)).toReal⁻¹ /
        |B.det fun j => chartVectorField (e j) x₀ y'| := by
    filter_upwards [hT] with y' hy'
    rw [toReal_chartDensity_eq_of_basis e x₀ hy' B]
  exact ((contDiffAt_div_abs_basis_det hX B hB _).congr_of_eventuallyEq heq).contDiffWithinAt

/-- The real density of the chart volume of a smooth frame times a field of the frame read in
the chart is a smooth vector field on the image of the chart. -/
theorem contDiffOn_toReal_chartDensity_smul_chartVectorField (he : IsLocalFrameOn I E ∞ e univ)
    (i : ι) (x₀ : M) :
    ContDiffOn ℝ ∞ (fun y => (chartDensity e x₀ y).toReal • chartVectorField (e i) x₀ y)
      (extChartAt I x₀).target :=
  (contDiffOn_toReal_chartDensity he x₀).smul
    (contDiffOn_chartVectorField (contMDiff_totalSpace_of_isLocalFrameOn he i) x₀)

/-- **The divergence of a frame field in a chart.**  On the image of a chart, the divergence,
for Lebesgue measure, of the field `e i` of a smooth frame read in the chart and multiplied by
the density of the volume of the frame is the density times the divergence
`Manifold.frameDivergence` of `e i`. -/
theorem trace_fderiv_toReal_chartDensity_smul_chartVectorField (he : IsLocalFrameOn I E ∞ e univ)
    (i : ι) (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    LinearMap.trace ℝ E
        (fderiv ℝ (fun y' => (chartDensity e x₀ y').toReal • chartVectorField (e i) x₀ y') y :
          E →ₗ[ℝ] E) =
      (chartDensity e x₀ y).toReal * frameDivergence he i ((extChartAt I x₀).symm y) := by
  classical
  have hT := (isOpen_extChartAt_target_of_boundaryless (I := I) x₀).mem_nhds hy
  obtain ⟨B, hB, hcoord⟩ := exists_basis_chartVectorField he x₀ hy
  have hX : ∀ j, ContDiffAt ℝ ∞ (chartVectorField (e j) x₀) y := fun j =>
    (contDiffOn_chartVectorField (contMDiff_totalSpace_of_isLocalFrameOn he j) x₀).contDiffAt hT
  have heq : (fun y => (chartDensity e x₀ y).toReal • chartVectorField (e i) x₀ y) =ᶠ[𝓝 y]
      fun y' => (((finBasis ℝ E).addHaar (parallelepiped B)).toReal⁻¹ /
        |B.det fun j => chartVectorField (e j) x₀ y'|) • chartVectorField (e i) x₀ y' := by
    filter_upwards [hT] with y' hy'
    rw [toReal_chartDensity_eq_of_basis e x₀ hy' B]
  have h1 : (B.det fun j => chartVectorField (e j) x₀ y) = 1 := by
    have : (fun j => chartVectorField (e j) x₀ y) = B := funext fun j => (hB j).symm
    rw [this, B.det_self]
  have hc : (chartDensity e x₀ y).toReal =
      ((finBasis ℝ E).addHaar (parallelepiped B)).toReal⁻¹ := by
    rw [toReal_chartDensity_eq_of_basis e x₀ hy B, h1, abs_one, div_one]
  rw [heq.fderiv_eq, trace_fderiv_div_abs_basis_det_smul
    (fun j => (hX j).differentiableAt (by simp)) B hB _ i, hc]
  congr 1
  unfold frameDivergence structureFunction
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hcoord j]
  congr 1
  have hΦ : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x₀).symm y :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀).contMDiffAt hT
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le h2
  have hpull := VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, E)) (I' := I)
    (f := (extChartAt I x₀).symm) (V := e j) (W := e i) (x₀ := y) (n := ∞)
    ((contMDiff_totalSpace_of_isLocalFrameOn he j).mdifferentiableAt (by simp))
    ((contMDiff_totalSpace_of_isLocalFrameOn he i).mdifferentiableAt (by simp)) hΦ h2
  have hE : ∀ V W : (x : E) → TangentSpace 𝓘(ℝ, E) x,
      VectorField.mlieBracket 𝓘(ℝ, E) V W = VectorField.lieBracket ℝ V W := by
    intro V W
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    exact VectorField.lieBracketWithin_univ
  exact (hpull.trans (congrFun (hE _ _) y)).symm

end Manifold
