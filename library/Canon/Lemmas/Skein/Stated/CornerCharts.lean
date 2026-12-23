import Canon.Lemmas.Skein.Stated.SquareOrientedChart
import Canon.Lemmas.Skein.Stated.CornerCollapse

/-!
# Cube charts and the contraction of a side of the square

The contraction `collapse` of the bottom side of the square to a corner carries oriented cube
charts of the thickened square to oriented cube charts. The edge `edgeMap`, which runs along the
other three sides, follows the boundary orientation: a cube stands on it, shrunk towards the middle
of the bottom side.
-/

noncomputable section

open Set Topology Function unitInterval ThickenedOrientation
open scoped Manifold ContDiff

namespace CornerBlowUp

open SquareEdgeChart (Square coe_clamp)
open SquareOrientedChart (coord)

attribute [local instance] SquareEdgeChart.fact_finrank SquareEdgeChart.fact_finrank_thick

/-- `collapse`, with the height kept, in coordinates. -/
def collapseCoord (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 - halfSum v.1 v.2.1 + halfDiff v.1 v.2.1, 1 - halfSum v.1 v.2.1 - halfDiff v.1 v.2.1, v.2.2)

/-- Inside the square `collapseCoord` is smooth with positive Jacobian determinant. -/
theorem collapseCoord_smooth {v : ℝ × ℝ × ℝ} (hy : v.2.1 ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ collapseCoord v ∧ 0 < LinearMap.det
      ((fderiv ℝ collapseCoord v : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) :
        (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) := by
  obtain ⟨x, y, z⟩ := v
  have hr : (0 : ℝ) < halfDiff x y ^ 2 + 2 * (1 - y) := by
    nlinarith [sq_nonneg (halfDiff x y), hy.2]
  have hQ : 0 < halfSum x y := Real.sqrt_pos.2 hr
  let p : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let q : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let r : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let dd : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ((1 + y) / 2) • p + (x / 2) • q
  let dq : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (1 / (2 * halfSum x y)) • ((2 * halfDiff x y) • dd - (2 : ℝ) • q)
  have hdd : HasFDerivAt (fun v : ℝ × ℝ × ℝ => halfDiff v.1 v.2.1) dd (x, y, z) := by
    have h := (p.hasFDerivAt.mul ((q.hasFDerivAt (x := (x, y, z))).const_add 1)).const_mul
      (2⁻¹ : ℝ)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
    · ext <;> simp [dd, p, q] <;> ring
    · simp only [halfDiff, p, q, ContinuousLinearMap.coe_comp, comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.mul_apply]
      ring
  have hdq : HasFDerivAt (fun v : ℝ × ℝ × ℝ => halfSum v.1 v.2.1) dq (x, y, z) := by
    have h := ((hdd.pow 2).add
      (((q.hasFDerivAt (x := (x, y, z))).const_sub 1).const_mul 2)).sqrt hr.ne'
    refine h.congr_fderiv ?_
    ext <;> simp [dq, dd, p, q, halfSum]
    ring
  have hG : HasFDerivAt collapseCoord ((-dq + dd).prod ((-dq - dd).prod r)) (x, y, z) :=
    ((hdq.const_sub 1).add hdd).prodMk (((hdq.const_sub 1).sub hdd).prodMk r.hasFDerivAt)
  refine ⟨?_, ?_⟩
  · have hd : ContDiffAt ℝ ∞ (fun v : ℝ × ℝ × ℝ => halfDiff v.1 v.2.1) (x, y, z) := by
      unfold halfDiff
      fun_prop
    have hs : ContDiffAt ℝ ∞ (fun v : ℝ × ℝ × ℝ => halfSum v.1 v.2.1) (x, y, z) :=
      ((hd.pow 2).add (contDiffAt_const.mul (contDiffAt_const.sub (by fun_prop)))).sqrt hr.ne'
    exact ((contDiffAt_const.sub hs).add hd).prodMk
      (((contDiffAt_const.sub hs).sub hd).prodMk (by fun_prop))
  · rw [hG.fderiv, SquareEdgeChart.det_of_vertical _ (by simp [dq, dd, p, q])
      (by simp [dq, dd, p, q]) (by simp [r])]
    have e : 2 * (1 + y) / (2 * halfSum x y) > 0 :=
      div_pos (mul_pos two_pos (by linarith [hy.1])) (mul_pos two_pos hQ)
    refine lt_of_lt_of_eq e ?_
    simp [dq, dd, p, q, r]
    field_simp
    ring

/-- `collapseCoord` reads `collapse` in coordinates. -/
theorem coord_collapse (w : ThickenedSquare) :
    coord (collapse w.1, w.2) = collapseCoord (coord w) := by
  obtain ⟨h1, h2⟩ := coe_collapse w.1
  simp [coord, collapseCoord, h1, h2]

/-- The blow-up carries oriented cube charts to oriented cube charts. -/
theorem collapse_comp_mem {β : C(SkeinCube, ThickenedSquare)}
    (hβ : β ∈ SkeinCube.orientedCharts squareOrientation) :
    (collapse.prodMap (ContinuousMap.id _)).comp β ∈ SkeinCube.orientedCharts squareOrientation :=
  SquareOrientedChart.prodMap_comp_mem collapse collapseCoord coord_collapse
    (injOn_collapse.mono fun _ hw h => hw.2.1.ne' h)
    (fun _ _ hy => collapseCoord_smooth hy) hβ

/-- The chart on the edge: at the depth `y` the edge is shrunk towards the middle of the bottom
side. -/
def edgeChart : C(SkeinCube, ThickenedSquare) :=
  ⟨fun p => ((clamp ((3 - p.1.2.1) / 4 * (edgeMap (projIcc 0 1 zero_le_one ((p.1.1 + 1) / 2))).1),
    clamp ((3 - p.1.2.1) / 4 * ((edgeMap (projIcc 0 1 zero_le_one ((p.1.1 + 1) / 2))).2 + 1) - 1)),
    clamp p.1.2.2), by
    have h : Continuous fun p : SkeinCube =>
        edgeMap (projIcc 0 1 zero_le_one ((p.1.1 + 1) / 2)) :=
      edgeMap.continuous.comp (continuous_projIcc.comp (by fun_prop))
    have h1 : Continuous fun p : SkeinCube =>
        ((edgeMap (projIcc 0 1 zero_le_one ((p.1.1 + 1) / 2))).1 : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp h)
    have h2 : Continuous fun p : SkeinCube =>
        ((edgeMap (projIcc 0 1 zero_le_one ((p.1.1 + 1) / 2))).2 : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp h)
    exact ((continuous_clamp.comp (by fun_prop)).prodMk
      (continuous_clamp.comp (by fun_prop))).prodMk (continuous_clamp.comp (by fun_prop))⟩

/-- The edge is the part of the boundary of a box round the middle of the bottom side. -/
theorem max_edgeMap (t : I) :
    max |((edgeMap t).1 : ℝ)| ((((edgeMap t).2 : ℝ) + 1) / 2) = 1 := by
  have h1 := abs_le.2 (edgeMap t).1.2
  have h2 := (edgeMap t).2.2.2
  rcases edgeMap_cases t with ⟨-, h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩
  · rw [h, abs_one]
    exact max_eq_left (by linarith)
  · rw [h, max_eq_right (by linarith)]
    norm_num
  · rw [h, abs_neg, abs_one]
    exact max_eq_left (by linarith)

/-- The three coordinates of a point of the chart. -/
theorem edgeChart_coord (p : SkeinCube) :
    ∃ t : I, 2 * (t : ℝ) - 1 = p.1.1 ∧
      ((edgeChart p).1.1 : ℝ) = (3 - p.1.2.1) / 4 * (edgeMap t).1 ∧
      ((edgeChart p).1.2 : ℝ) = (3 - p.1.2.1) / 4 * ((edgeMap t).2 + 1) - 1 ∧
      ((edgeChart p).2 : ℝ) = p.1.2.2 := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := p.2
  simp only [Prod.fst_neg, Prod.fst_one, Prod.snd_neg, Prod.snd_one] at h1 h2 h3 h4 h5 h6
  have ht : (p.1.1 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have e := projIcc_of_mem zero_le_one ht
  have a := (edgeMap ⟨_, ht⟩).1.2
  have b := (edgeMap ⟨_, ht⟩).2.2
  refine ⟨⟨_, ht⟩, by ring, ?_, ?_, coe_clamp ⟨h3, h6⟩⟩
  · simp only [edgeChart, ContinuousMap.coe_mk, e]
    exact coe_clamp ⟨by nlinarith [a.1, a.2], by nlinarith [a.1, a.2]⟩
  · simp only [edgeChart, ContinuousMap.coe_mk, e]
    exact coe_clamp ⟨by nlinarith [b.1, b.2], by nlinarith [b.1, b.2]⟩

/-- The chart is injective. -/
theorem injective_edgeChart : Injective edgeChart := fun p q h => by
  obtain ⟨s, hs, p1, p2, p3⟩ := edgeChart_coord p
  obtain ⟨t, ht, q1, q2, q3⟩ := edgeChart_coord q
  have hp := p.2.2.2.1
  have hq := q.2.2.2.1
  simp only [Prod.snd_one, Prod.fst_one] at hp hq
  have hp' : (0 : ℝ) < (3 - p.1.2.1) / 4 := by linarith
  have hq' : (0 : ℝ) < (3 - q.1.2.1) / 4 := by linarith
  rw [h] at p1 p2 p3
  have e1 := p1.symm.trans q1
  have e2 := p2.symm.trans q2
  have key (r : ℝ) (hr : 0 < r) (u : I) :
      max |r * ((edgeMap u).1 : ℝ)| (r * (((edgeMap u).2 : ℝ) + 1) / 2) = r := by
    rw [abs_mul, abs_of_pos hr, mul_div_assoc, ← mul_max_of_nonneg _ _ hr.le, max_edgeMap, mul_one]
  have hr : (3 - p.1.2.1) / 4 = (3 - q.1.2.1) / 4 := by
    rw [← key _ hp' s, ← key _ hq' t, e1, show (3 - p.1.2.1) / 4 * (((edgeMap s).2 : ℝ) + 1) =
      (3 - q.1.2.1) / 4 * (((edgeMap t).2 : ℝ) + 1) by linarith]
  rw [hr] at e1 e2
  have hst : s = t := injective_edgeMap (Prod.ext (Subtype.ext (mul_left_cancel₀ hq'.ne' e1))
    (Subtype.ext (by
      have := mul_left_cancel₀ hq'.ne' (sub_left_injective e2)
      linarith)))
  refine Subtype.ext (Prod.ext ?_ (Prod.ext (by linarith) (p3.symm.trans q3)))
  rw [← hs, ← ht, hst]

/-- The half-size chart in coordinates. -/
def edgeCoord (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-(3 / 32) * v.1 * (6 - v.2.1), (2 - v.2.1) / 4, v.2.2 / 2)

/-- `edgeCoord` is smooth with positive Jacobian determinant. -/
theorem edgeCoord_smooth {v : ℝ × ℝ × ℝ} (hv : v.2.1 < 6) :
    ContDiffAt ℝ ∞ edgeCoord v ∧ 0 < LinearMap.det
      ((fderiv ℝ edgeCoord v : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) :
        (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) := by
  let p : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let q : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let r : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have h : HasFDerivAt edgeCoord
      (((-(3 / 32 : ℝ) * v.1) • -q + (6 - v.2.1) • (-(3 / 32 : ℝ)) • p).prod
        (((4 : ℝ)⁻¹ • -q).prod ((2 : ℝ)⁻¹ • r))) v := by
    refine (((p.hasFDerivAt.const_mul (-(3 / 32 : ℝ))).mul (q.hasFDerivAt.const_sub 6)).prodMk
      (((q.hasFDerivAt.const_sub 2).mul_const (4 : ℝ)⁻¹).prodMk
        (r.hasFDerivAt.mul_const (2 : ℝ)⁻¹))).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun w => by simp [edgeCoord, p, q, r, div_eq_mul_inv]
  refine ⟨by unfold edgeCoord; fun_prop, ?_⟩
  rw [h.fderiv, ← LinearMap.det_conj _ SquareEdgeChart.tripleEquiv, ← LinearMap.det_toMatrix',
    Matrix.det_fin_three]
  have hs : ∀ f : Fin 3 → ℝ, SquareEdgeChart.tripleEquiv.symm f = (f 0, f 1, f 2) := fun _ => rfl
  have ha : ∀ v, SquareEdgeChart.tripleEquiv v = ![v.1, v.2.1, v.2.2] := fun _ => rfl
  simp [LinearMap.toMatrix'_apply, hs, ha, p, q, r]
  linarith

/-- The half-size chart is an oriented cube chart of the thickened square. -/
theorem edgeChart_halfBall_mem :
    edgeChart.comp SkeinCube.halfBall ∈ SkeinCube.orientedCharts squareOrientation := by
  let J : Set ℝ := Ioo (-(4 / 3)) (4 / 3)
  let U : Set (ℝ × ℝ × ℝ) := J ×ˢ J ×ˢ J
  let T : ℝ × ℝ × ℝ → ThickenedSquare := fun v =>
    ((clamp (edgeCoord v).1, clamp (edgeCoord v).2.1), clamp (edgeCoord v).2.2)
  have hc : Continuous edgeCoord := by unfold edgeCoord; fun_prop
  have hT : ∀ v ∈ U, coord (T v) = edgeCoord v := by
    rintro ⟨x, y, z⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    refine Prod.ext (coe_clamp ?_) (Prod.ext (coe_clamp ?_) (coe_clamp ?_)) <;>
      simp only [edgeCoord] at * <;> constructor <;> nlinarith
  have hU : IsOpen U := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  refine SquareOrientedChart.mem_of hU ?_ (T := T) (fun v _ => ?_) (fun v hv w hw h => ?_)
    (fun v hv => ?_) fun q => ?_
  · rintro ⟨x, y, z⟩ ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    simp only [Prod.fst_neg, Prod.fst_one, Prod.snd_neg, Prod.snd_one] at h1 h2 h3 h4 h5 h6
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · exact (((continuous_clamp.comp (by fun_prop)).prodMk
      (continuous_clamp.comp (by fun_prop))).prodMk
        (continuous_clamp.comp (by fun_prop))).continuousAt
  · have e := congrArg coord h
    rw [hT v hv, hT w hw] at e
    simp only [edgeCoord, Prod.mk.injEq] at e
    have h2 : v.2.1 = w.2.1 := by linarith [e.2.1]
    refine Prod.ext ?_ (Prod.ext h2 (by linarith [e.2.2]))
    have h1 := e.1
    rw [h2] at h1
    have := hw.2.1.2
    have h3 := mul_right_cancel₀ (show 6 - w.2.1 ≠ 0 by linarith) h1
    linarith
  · have e : (fun y => coord (T y)) =ᶠ[𝓝 v] edgeCoord :=
      Filter.eventually_of_mem (hU.mem_nhds hv) hT
    obtain ⟨h1, h2⟩ := edgeCoord_smooth (v := v) (by linarith [hv.2.1.2])
    exact ⟨h1.congr_of_eventuallyEq e, by rwa [e.fderiv_eq]⟩
  · obtain ⟨⟨a1, a2, a3⟩, a4, a5, a6⟩ := q.2
    simp only [Prod.fst_neg, Prod.fst_one, Prod.snd_neg, Prod.snd_one] at a1 a2 a3 a4 a5 a6
    obtain ⟨t, ht, h1, h2, h3⟩ := edgeChart_coord (SkeinCube.halfBall q)
    have e : (SkeinCube.halfBall q).1 = (1 / 2 * q.1.1, 1 / 2 * q.1.2.1, 1 / 2 * q.1.2.2) := by
      simp only [SkeinCube.halfBall, ContinuousMap.coe_mk]
      rfl
    rw [e] at ht h1 h2 h3
    simp only at ht h1 h2 h3
    have hqU : q.1 ∈ U :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    refine SquareOrientedChart.coord_injective (Eq.trans ?_ (hT _ hqU).symm)
    rcases edgeMap_cases t with ⟨h, -, -⟩ | ⟨-, b1, b2⟩ | ⟨h, -, -⟩
    · linarith
    · rw [b1] at h1
      rw [b2] at h2
      refine Prod.ext (h1.trans ?_) (Prod.ext (h2.trans ?_) (h3.trans ?_)) <;>
        simp only [edgeCoord]
      · rw [show (t : ℝ) = (1 / 2 * q.1.1 + 1) / 2 by linarith]
        ring
      · ring
      · ring
    · linarith

/-- The edge along the three sides follows the boundary orientation: a cube stands on it. -/
theorem exists_chart_edgeMap : ∃ T : C(SkeinCube, ThickenedSquare), IsEmbedding T ∧
    T.comp SkeinCube.halfBall ∈ SkeinCube.orientedCharts squareOrientation ∧
    (∀ p q : SkeinCube, ((T p).2 : ℝ) = p.1.2.2 ∧
      (p.1.1 = q.1.1 → p.1.2.1 = q.1.2.1 → (T p).1 = (T q).1)) ∧
    ∀ (p : SkeinCube) (t : I), p.1 = (2 * (t : ℝ) - 1, -1, 0) → (T p).1 = edgeMap t := by
  refine ⟨edgeChart, (edgeChart.continuous.isClosedEmbedding injective_edgeChart).isEmbedding,
    edgeChart_halfBall_mem, fun p q => ⟨(edgeChart_coord p).choose_spec.2.2.2, fun h1 h2 => ?_⟩,
    fun p t hp => ?_⟩
  · simp only [edgeChart, ContinuousMap.coe_mk, h1, h2]
  · obtain ⟨s, hs, h1, h2, -⟩ := edgeChart_coord p
    rw [hp] at hs h1 h2
    obtain rfl : s = t := Subtype.ext (by linarith)
    exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith))

end CornerBlowUp
