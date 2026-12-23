/-
A chart at the end of the monogon, around which the standard curve is a trivial arc.
-/
import Canon.Lemmas.Skein.HalfPlaneJacobian
import Canon.Lemmas.Skein.PuncturedHalfPlane

/-!
# The end of the monogon

The closed half-plane is a monogon without interior punctures: a disc with one boundary puncture,
the point at infinity.  With `G x = 2 x₀ + √(4 x₀² + x₁²)`, the function of degree one that is
`1` on the standard curve, the map `x ↦ (x₀, -x₁) / (G x)²` exchanges the origin and infinity,
preserves the orientation and maps the standard curve onto itself.  So it has all the properties
of a chart at a boundary puncture but one: the curve cuts off a half-disc, around the origin.

This file does not use the notion of corner chart: `MonogonEnd.chart_spec` states the clauses
that hold.

## Main definitions and statements

* `Skein.MonogonEnd.chart`: the map.
* `Skein.MonogonEnd.chart_spec`: smoothness, orientation, closed embedding of the punctured
  standard half-disc, boundary.
* `Skein.MonogonEnd.image_cornerCurve`: it maps the standard curve onto itself.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.MonogonEnd

open Skein.PuncturedHalfPlane

/-- The function of degree one that is `1` on the standard curve. -/
def gauge (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * z 0 + √(4 * (z 0 * z 0) + z 1 * z 1)

/-- The formula of the chart on the plane. -/
def chartPlane (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[z 0 / gauge z ^ 2, -z 1 / gauge z ^ 2]

/-- The chart at infinity of the half-plane; the origin is sent to itself. -/
def chart (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨chartPlane x.1, by simpa [chartPlane] using div_nonneg x.2 (sq_nonneg (gauge x.1))⟩

/-- The first coordinate of the chart. -/
theorem chart_val_zero (x : EuclideanHalfSpace 2) :
    (chart x).1 0 = x.1 0 / gauge x.1 ^ 2 := by
  simp [chart, chartPlane]

/-- The second coordinate of the chart. -/
theorem chart_val_one (x : EuclideanHalfSpace 2) :
    (chart x).1 1 = -x.1 1 / gauge x.1 ^ 2 := by
  simp [chart, chartPlane]

/-- Away from the origin the sum of squares under the root is positive. -/
theorem radicand_pos {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    0 < 4 * (x.1 0 * x.1 0) + x.1 1 * x.1 1 := by
  rcases val_ne_zero_of_ne hx with h | h
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (x.1 1)]
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (x.1 0)]

/-- Away from the origin the gauge is positive. -/
theorem gauge_pos {x : EuclideanHalfSpace 2} (hx : x ≠ 0) : 0 < gauge x.1 :=
  add_pos_of_nonneg_of_pos (mul_nonneg zero_le_two x.2) (Real.sqrt_pos.2 (radicand_pos hx))

/-- The gauge vanishes at the origin. -/
theorem gauge_zero : gauge (0 : EuclideanHalfSpace 2).1 = 0 := by
  have e : ∀ i : Fin 2, (0 : EuclideanHalfSpace 2).1 i = 0 := fun i => rfl
  simp [gauge, e]

/-- A point of positive gauge is not the origin. -/
theorem ne_zero_of_gauge_pos {x : EuclideanHalfSpace 2} (h : 0 < gauge x.1) : x ≠ 0 :=
  fun e => (e ▸ h).ne' gauge_zero

/-- The chart inverts the gauge. -/
theorem gauge_chart {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    gauge (chart x).1 = (gauge x.1)⁻¹ := by
  have hG := gauge_pos hx
  have e : 4 * ((chart x).1 0 * (chart x).1 0) + (chart x).1 1 * (chart x).1 1 =
      (4 * (x.1 0 * x.1 0) + x.1 1 * x.1 1) / (gauge x.1 ^ 2) ^ 2 := by
    rw [chart_val_zero, chart_val_one]
    field_simp
  rw [gauge, e, Real.sqrt_div (radicand_pos hx).le, Real.sqrt_sq (sq_nonneg _), chart_val_zero,
    ← mul_div_assoc, ← add_div, ← gauge, sq]
  field_simp

/-- The chart is an involution away from the origin. -/
theorem chart_chart {x : EuclideanHalfSpace 2} (hx : x ≠ 0) : chart (chart x) = x := by
  have hG := gauge_pos hx
  refine ext_val ?_ ?_
  · rw [chart_val_zero, gauge_chart hx, chart_val_zero]
    field_simp
  · rw [chart_val_one, gauge_chart hx, chart_val_one]
    field_simp

/-- The chart does not reach the origin from another point. -/
theorem chart_ne_zero {x : EuclideanHalfSpace 2} (hx : x ≠ 0) : chart x ≠ 0 :=
  ne_zero_of_gauge_pos (by rw [gauge_chart hx]; exact inv_pos.2 (gauge_pos hx))

/-- Away from the origin the formula is smooth. -/
theorem contDiffAt_chartPlane {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ chartPlane x.1 := by
  have hp : ∀ i : Fin 2, ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) => z i) x.1 :=
    fun i => (contDiff_piLp_apply 2).contDiffAt
  have hG : ContDiffAt ℝ ∞ gauge x.1 :=
    (contDiffAt_const.mul (hp 0)).add
      (((contDiffAt_const.mul ((hp 0).mul (hp 0))).add ((hp 1).mul (hp 1))).sqrt
        (radicand_pos hx).ne')
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · simp only [chartPlane, Fin.zero_eta, PiLp.toLp_apply, Matrix.cons_val_zero]
    exact (hp 0).div (hG.pow 2) (pow_ne_zero 2 (gauge_pos hx).ne')
  · simp only [chartPlane, Fin.mk_one, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (hp 1).neg.div (hG.pow 2) (pow_ne_zero 2 (gauge_pos hx).ne')

/-- Away from the origin the chart is smooth. -/
theorem contMDiffOn_chart : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ chart {0}ᶜ := by
  have he : OpenPartialHomeomorph.refl (EuclideanHalfSpace 2) ∈
      IsManifold.maximalAtlas (𝓡∂ 2) ∞ (EuclideanHalfSpace 2) := by
    have := IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 2) (n := ∞) (H := EuclideanHalfSpace 2)
      (M := EuclideanHalfSpace 2) (x := 0)
    rwa [chartAt_self_eq] at this
  have hmodel : ∀ y ∈ range (𝓡∂ 2), (𝓡∂ 2) (chart ((𝓡∂ 2).symm y)) = chartPlane y := by
    rintro _ ⟨x, rfl⟩
    rw [(𝓡∂ 2).left_inv]
    rfl
  rw [contMDiffOn_iff_of_mem_maximalAtlas' he he (by simp) (by simp [MapsTo])]
  rintro y ⟨x, hx, rfl⟩
  refine (contDiffAt_chartPlane hx).contDiffWithinAt.congr (fun z hz => ?_) ?_
  · obtain ⟨w, -, rfl⟩ := hz
    exact hmodel _ (mem_range_self w)
  · exact hmodel _ (mem_range_self x)

/-- Away from the origin the chart preserves the orientation: its Jacobian is `1 / G⁴`. -/
theorem preservesAt_chart {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    halfPlaneOrientation.PreservesAt halfPlaneOrientation chart x := by
  have hp : ∀ i : Fin 2, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => v i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x.1 := fun i =>
    ContinuousLinearMap.hasFDerivAt (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  have hs := (((hp 0).mul (hp 0)).const_mul 4).add ((hp 1).mul (hp 1))
  have hG := ((hp 0).const_mul 2).add (hs.sqrt (radicand_pos hx).ne')
  have hpos := gauge_pos hx
  have hN : 0 < gauge x.1 * gauge x.1 := mul_pos hpos hpos
  have hi := HasDerivAt.comp_hasFDerivAt x.1 (hasDerivAt_inv hN.ne') (hG.mul hG)
  have h0 := (hp 0).mul hi
  have h1 := (hp 1).neg.mul hi
  refine (preservesAt_halfPlane_of_hasFDerivAt (G := chart) (Q := chartPlane) (fun _ => rfl) x
    (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_))
    (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)) ?_).2
  · simp [chartPlane, gauge, div_eq_mul_inv, sq]
  · simp [chartPlane, gauge, div_eq_mul_inv, sq]
  refine lt_of_lt_of_eq (pow_pos (inv_pos.2 hN) 2) ?_
  have hs' := Real.sqrt_pos.2 (radicand_pos hx)
  have hr := Real.mul_self_sqrt (radicand_pos hx).le
  simp [gauge]
  unfold gauge at hpos
  generalize x.1 0 = a at *
  generalize x.1 1 = b at *
  generalize √(4 * (a * a) + b * b) = s at *
  field_simp
  linear_combination (8 * s * (2 * a + s)) * hr

/-- The punctured standard half-disc goes onto a closed set, homeomorphically. -/
theorem isClosedEmbedding_chart :
    Topology.IsClosedEmbedding ((standardHalfDisc \ {0}).domRestrict chart) := by
  have hc : Continuous (({0}ᶜ : Set (EuclideanHalfSpace 2)).domRestrict chart) :=
    contMDiffOn_chart.continuousOn.domRestrict
  set e : ↥(standardHalfDisc \ {0}) → ↥({0}ᶜ : Set (EuclideanHalfSpace 2)) :=
    fun x => ⟨chart x.1, chart_ne_zero x.2.2⟩
  have hec : Continuous e :=
    (hc.comp (continuous_subtype_val.subtype_mk fun x => x.2.2)).subtype_mk _
  have he : Topology.IsEmbedding e := by
    refine Topology.IsEmbedding.of_comp hec hc ?_
    convert (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding
      (Subtype.val : ↥(standardHalfDisc \ {0}) → EuclideanHalfSpace 2)) using 1
    exact funext fun x => chart_chart x.2.2
  refine ⟨Topology.IsEmbedding.subtypeVal.comp he, ?_⟩
  have hr : range ((standardHalfDisc \ {0}).domRestrict chart) =
      {y : EuclideanHalfSpace 2 | 1 / 15 ≤ gauge y.1} ∩
        ⋂ i : Fin 2, {y : EuclideanHalfSpace 2 | |y.1 i| ≤ 3 * gauge y.1 ^ 2} := by
    ext y
    simp only [range_domRestrict, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
      have hG := gauge_pos hx0
      have hs : √(4 * (x.1 0 * x.1 0) + x.1 1 * x.1 1) ≤ 2 * |x.1 0| + |x.1 1| := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        nlinarith [abs_mul_abs_self (x.1 0), abs_mul_abs_self (x.1 1), abs_nonneg (x.1 0),
          abs_nonneg (x.1 1)]
      have h15 : gauge x.1 ≤ 15 := by
        unfold gauge
        linarith [hx 0, hx 1, le_abs_self (x.1 0)]
      refine ⟨?_, fun i => ?_⟩
      · rw [gauge_chart hx0, one_div]
        exact inv_anti₀ hG h15
      · rw [gauge_chart hx0]
        fin_cases i
        · simp only [Fin.zero_eta, chart_val_zero, abs_div, abs_pow, abs_of_pos hG,
            inv_pow, ← div_eq_mul_inv]
          gcongr
          exact hx 0
        · simp only [Fin.mk_one, chart_val_one, abs_div, abs_neg, abs_pow, abs_of_pos hG,
            inv_pow, ← div_eq_mul_inv]
          gcongr
          exact hx 1
    · rintro ⟨h15, hy⟩
      have hy0 : y ≠ 0 := ne_zero_of_gauge_pos (lt_of_lt_of_le (by norm_num) h15)
      refine ⟨chart y, ⟨fun i => ?_, chart_ne_zero hy0⟩, chart_chart hy0⟩
      have hG := gauge_pos hy0
      fin_cases i
      · simp only [Fin.zero_eta, chart_val_zero, abs_div, abs_pow, abs_of_pos hG]
        exact (div_le_iff₀ (by positivity)).2 (hy 0)
      · simp only [Fin.mk_one, chart_val_one, abs_div, abs_neg, abs_pow, abs_of_pos hG]
        exact (div_le_iff₀ (by positivity)).2 (hy 1)
  rw [hr]
  have hv : ∀ i : Fin 2, Continuous fun y : EuclideanHalfSpace 2 => y.1 i := fun i =>
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  have hg : Continuous fun y : EuclideanHalfSpace 2 => gauge y.1 :=
    (continuous_const.mul (hv 0)).add
      ((continuous_const.mul ((hv 0).mul (hv 0))).add ((hv 1).mul (hv 1))).sqrt
  exact (isClosed_le continuous_const hg).inter (isClosed_iInter fun i =>
    isClosed_le (hv i).abs (continuous_const.mul (hg.pow 2)))

/-- The clauses of a chart at a boundary puncture that hold at the end of the monogon. -/
theorem chart_spec :
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ chart {0}ᶜ ∧
      (∀ x ≠ 0, halfPlaneOrientation.PreservesAt halfPlaneOrientation chart x) ∧
      Topology.IsClosedEmbedding ((standardHalfDisc \ {0}).domRestrict chart) ∧
      ∀ x ≠ 0, (chart x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ x.1 0 = 0) := by
  refine ⟨contMDiffOn_chart, fun x hx => preservesAt_chart hx, isClosedEmbedding_chart,
    fun x hx => ?_⟩
  rw [Manifold.mem_boundary_euclideanHalfSpace_iff, chart_val_zero, div_eq_zero_iff]
  exact or_iff_left (pow_ne_zero 2 (gauge_pos hx).ne')

/-- The chart maps the standard curve `4 x₀ = 1 - x₁²` onto itself. -/
theorem image_cornerCurve :
    chart '' {x | 4 * x.1 0 = 1 - x.1 1 ^ 2} = {x | 4 * x.1 0 = 1 - x.1 1 ^ 2} := by
  have key : ∀ x : EuclideanHalfSpace 2, 4 * x.1 0 = 1 - x.1 1 ^ 2 →
      x ≠ 0 ∧ 4 * (chart x).1 0 = 1 - (chart x).1 1 ^ 2 := by
    intro x hx
    have hG : gauge x.1 = 1 := by
      have h : 4 * (x.1 0 * x.1 0) + x.1 1 * x.1 1 = (1 - 2 * x.1 0) ^ 2 := by linarith
      rw [gauge, h, Real.sqrt_sq (by nlinarith [sq_nonneg (x.1 1)])]
      ring
    refine ⟨ne_zero_of_gauge_pos (hG ▸ one_pos), ?_⟩
    rw [chart_val_zero, chart_val_one, hG]
    simpa using hx
  refine Subset.antisymm ?_ fun x hx =>
    ⟨chart x, (key x hx).2, chart_chart (key x hx).1⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (key x hx).2

end Skein.MonogonEnd
