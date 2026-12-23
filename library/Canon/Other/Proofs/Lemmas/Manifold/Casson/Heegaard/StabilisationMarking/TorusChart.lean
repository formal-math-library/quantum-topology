import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking.TorusModel
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt.Sides

/-!
# The crossing chart of the model of a stabilisation

About the point opposite the puncture space has a positive chart in which the torus is the plane
`z = 0` and the two halves of the model are the two half spaces: off the plane the chart scales
the meridian circles about the core.

## Main definitions

* `Canon.CassonHeegaard.StabilisedModel.chart`

## Main results

* `Canon.CassonHeegaard.StabilisedModel.chart_eq_torusMap`
* `Canon.CassonHeegaard.StabilisedModel.isTopologicallyOrientationPreserving_chart`
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold

namespace Canon.CassonHeegaard.StabilisedModel

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The length of the hypotenuse over a leg one. -/
private def hyp (a : ℝ) : ℝ := Real.sqrt (1 + a ^ 2)

private theorem hyp_pos (a : ℝ) : 0 < hyp a := Real.sqrt_pos.2 (by positivity)

private theorem sq_hyp (a : ℝ) : hyp a ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)

private theorem abs_lt_hyp (a : ℝ) : |a| < hyp a := by
  refine abs_lt_of_sq_lt_sq ?_ (hyp_pos a).le
  rw [sq_hyp]; linarith

private theorem one_le_hyp (a : ℝ) : 1 ≤ hyp a :=
  Real.one_le_sqrt.2 (by linarith [sq_nonneg a])

private theorem hyp_div {x y : ℝ} (hy : 0 < y) :
    hyp (x / y) = Real.sqrt (y ^ 2 + x ^ 2) / y := by
  rw [hyp, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), div_mul_div_comm,
    Real.mul_self_sqrt (by positivity)]
  field_simp

private theorem continuous_hyp : Continuous hyp := by
  unfold hyp
  fun_prop

private theorem hasDerivAt_hyp_zero : HasDerivAt hyp 0 0 := by
  unfold hyp
  simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_add 1).sqrt (by norm_num)

/-- The factor by which the third coordinate scales about the core. -/
private def scale (h : ℝ) : ℝ := 1 + h / hyp h / 2

private theorem scale_mem (h : ℝ) : scale h ∈ Ioo (1 / 2 : ℝ) (3 / 2) := by
  have : |h / hyp h| < 1 := by
    rw [abs_div, abs_of_pos (hyp_pos h), div_lt_one (hyp_pos h)]
    exact abs_lt_hyp h
  constructor <;> unfold scale <;> linarith [(abs_lt.1 this).1, (abs_lt.1 this).2]

/-- The distance from the axis at coordinates of the chart. -/
private def axial (v : E3) : ℝ :=
  2 - scale (v 2) / 2 * ((hyp (v 1) + 4) / (4 * hyp (v 1) + 1))

private theorem axial_mem (v : E3) : axial v ∈ Ioo (5 / 4 : ℝ) 2 := by
  have hk := scale_mem (v 2)
  have h1 := one_le_hyp (v 1)
  have h : (hyp (v 1) + 4) / (4 * hyp (v 1) + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have h0 : 0 < (hyp (v 1) + 4) / (4 * hyp (v 1) + 1) := by positivity
  constructor <;> unfold axial <;> nlinarith [hk.1, hk.2]

/-- A chart about the base point: the torus in the plane `z = 0`, scaled about the core off it. -/
def chart (v : E3) : E3 :=
  !₂[-(axial v * (v 0 / hyp (v 0))),
    scale (v 2) * (Real.sqrt 15 / 2 * v 1 / (4 * hyp (v 1) + 1)), axial v / hyp (v 0)]

private theorem chart_coord (v : E3) : chart v 0 = -(axial v * (v 0 / hyp (v 0))) ∧
    chart v 1 = scale (v 2) * (Real.sqrt 15 / 2 * v 1 / (4 * hyp (v 1) + 1)) ∧
    chart v 2 = axial v / hyp (v 0) := ⟨rfl, rfl, rfl⟩

/-- In the plane `z = 0` the chart is the torus. -/
theorem chart_eq_torusMap {v : E3} (hv : v 2 = 0) :
    chart v = torusMap (Circle.exp (Real.pi + Real.arctan (v 0)),
      Circle.exp (Real.pi + Real.arctan (v 1))) := by
  have hc : ∀ x : ℝ, Real.cos (Real.arctan x) = 1 / hyp x ∧
      Real.sin (Real.arctan x) = x / hyp x := fun x =>
    ⟨Real.cos_arctan x, Real.sin_arctan x⟩
  have hc' : ∀ x : ℝ, Real.cos (Real.pi + Real.arctan x) = -(1 / hyp x) ∧
      Real.sin (Real.pi + Real.arctan x) = -(x / hyp x) := fun x => by
    rw [add_comm, Real.cos_add_pi, Real.sin_add_pi, (hc x).1, (hc x).2]
    exact ⟨rfl, rfl⟩
  have h0 := hyp_pos (v 0)
  have h1 := hyp_pos (v 1)
  have h2 : 4 * hyp (v 1) + 1 ≠ 0 := by positivity
  set z : Circle × Circle := (Circle.exp (Real.pi + Real.arctan (v 0)),
    Circle.exp (Real.pi + Real.arctan (v 1)))
  have hz : (z.1 : ℂ).re ≤ 0 := by
    simp only [z, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, (hc' _).1, Left.neg_nonpos_iff]
    positivity
  have hk : scale (v 2) = 1 := by simp [hv, scale]
  ext i
  fin_cases i <;>
    simp [chart_coord v, torusMap_zero, torusMap_one, torusMap_two,
      torusDenom_of_nonpos hz, max_eq_left (neg_nonneg.2 hz)] <;>
    simp only [z, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      hc', axial, hk, sub_neg_eq_add] <;>
    field_simp <;> ring

private theorem chart_two_pos (v : E3) : 0 < chart v 2 := by
  rw [(chart_coord v).2.2]
  exact div_pos (by linarith [(axial_mem v).1]) (hyp_pos _)

private theorem sqrt_chart (v : E3) : Real.sqrt (chart v 0 ^ 2 + chart v 2 ^ 2) = axial v := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by linarith [(axial_mem v).1]),
    (chart_coord v).1, (chart_coord v).2.2]
  have := (hyp_pos (v 0)).ne'
  field_simp
  rw [sq_hyp]; ring

theorem coreDistSq_chart (v : E3) : coreDistSq (chart v) = (scale (v 2) / 2) ^ 2 := by
  rw [coreDistSq, sqrt_chart, (chart_coord v).2.1, axial]
  have h1 : 4 * hyp (v 1) + 1 ≠ 0 := by linarith [hyp_pos (v 1)]
  have key : ((hyp (v 1) + 4) / (4 * hyp (v 1) + 1)) ^ 2 +
      (Real.sqrt 15 * v 1 / (4 * hyp (v 1) + 1)) ^ 2 = 1 := by
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num), ← add_div,
      div_eq_one_iff_eq (pow_ne_zero 2 h1)]
    linear_combination (-15 : ℝ) * sq_hyp (v 1)
  linear_combination (scale (v 2) / 2) ^ 2 * key

theorem chart_mem_lower_iff {v : E3} : chart v ∈ lower ↔ v 2 ≤ 0 := by
  rw [mem_lower_iff, coreDistSq_chart, or_iff_right (chart_two_pos v).not_ge,
    and_iff_right (chart_two_pos v).le]
  have hk := scale_mem (v 2)
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
    pow_le_pow_iff_left₀ (by linarith [hk.1]) (by norm_num) two_ne_zero,
    div_le_div_iff_of_pos_right (by norm_num), scale, add_le_iff_nonpos_right,
    div_le_iff₀ (by norm_num), zero_mul, div_le_iff₀ (hyp_pos _), zero_mul]

theorem chart_mem_upper_iff {v : E3} : chart v ∈ upper ↔ 0 ≤ v 2 := by
  rw [mem_upper_iff, coreDistSq_chart, and_iff_right (chart_two_pos v).le]
  have hk := scale_mem (v 2)
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
    pow_le_pow_iff_left₀ (by norm_num) (by linarith [hk.1]) two_ne_zero,
    div_le_div_iff_of_pos_right (by norm_num), scale, le_add_iff_nonneg_right,
    le_div_iff₀ (by norm_num), zero_mul, le_div_iff₀ (hyp_pos _), zero_mul]

/-- The chart as a homeomorphism onto its image. -/
private def chartHomeomorph : OpenPartialHomeomorph E3 E3 where
  toFun := chart
  invFun w :=
    let r := Real.sqrt (coreDistSq w)
    !₂[-(w 0 / w 2),
      Real.sqrt 15 * w 1 / -(r + 4 * (Real.sqrt (w 0 ^ 2 + w 2 ^ 2) - 2)),
      (4 * r - 2) / Real.sqrt (1 - (4 * r - 2) ^ 2)]
  source := univ
  target := {w | 0 < w 2} ∩
    {w | Real.sqrt (coreDistSq w) + 4 * (Real.sqrt (w 0 ^ 2 + w 2 ^ 2) - 2) < 0} ∩
    coreDistSq ⁻¹' Ioo (1 / 16 : ℝ) (9 / 16)
  map_source' v _ := by
    have hk := scale_mem (v 2)
    refine ⟨⟨chart_two_pos v, ?_⟩, ?_⟩
    · simp only [mem_ofPred_eq, sqrt_chart, coreDistSq_chart, axial,
        Real.sqrt_sq (show 0 ≤ scale (v 2) / 2 by linarith [hk.1])]
      have h1 := one_le_hyp (v 1)
      have : (1 : ℝ) / 4 < (hyp (v 1) + 4) / (4 * hyp (v 1) + 1) := by
        rw [lt_div_iff₀ (by linarith)]; linarith
      nlinarith [hk.1]
    · rw [mem_preimage, coreDistSq_chart]
      exact ⟨by nlinarith [hk.1], by nlinarith [hk.1, hk.2]⟩
  map_target' _ _ := mem_univ _
  left_inv' v _ := by
    have h0 := (hyp_pos (v 0)).ne'
    have h1 : 4 * hyp (v 1) + 1 ≠ 0 := by linarith [hyp_pos (v 1)]
    have h2 := (hyp_pos (v 2)).ne'
    have ha : axial v ≠ 0 := by linarith [(axial_mem v).1]
    have hk : scale (v 2) ≠ 0 := by linarith [(scale_mem (v 2)).1]
    have hsq : Real.sqrt (coreDistSq (chart v)) = scale (v 2) / 2 := by
      rw [coreDistSq_chart, Real.sqrt_sq (by linarith [(scale_mem (v 2)).1])]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val, chart_coord v]
      field_simp
    · simp only [sqrt_chart, hsq, Fin.mk_one, Matrix.cons_val, (chart_coord v).2.1]
      rw [show -(scale (v 2) / 2 + 4 * (axial v - 2)) =
          scale (v 2) / 2 * (15 / (4 * hyp (v 1) + 1)) by simp only [axial]; field_simp; ring]
      field_simp
      rw [Real.sq_sqrt (by norm_num)]
      ring
    · have hr : 4 * (scale (v 2) / 2) - 2 = v 2 / hyp (v 2) := by unfold scale; ring
      have hs : Real.sqrt (1 - (v 2 / hyp (v 2)) ^ 2) = 1 / hyp (v 2) := by
        rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (div_pos one_pos (hyp_pos _))]
        field_simp
        rw [sq_hyp]; ring
      simp only [hsq, hr, hs, Fin.reduceFinMk, Matrix.cons_val]
      field_simp
  right_inv' w hw := by
    obtain ⟨⟨hw2, hD⟩, hF1, hF2⟩ := hw
    simp only [mem_ofPred_eq] at hw2 hD
    show chart !₂[-(w 0 / w 2), Real.sqrt 15 * w 1 /
        -(Real.sqrt (coreDistSq w) + 4 * (Real.sqrt (w 0 ^ 2 + w 2 ^ 2) - 2)),
      (4 * Real.sqrt (coreDistSq w) - 2) /
        Real.sqrt (1 - (4 * Real.sqrt (coreDistSq w) - 2) ^ 2)] = w
    set ρ := Real.sqrt (w 0 ^ 2 + w 2 ^ 2) with hρdef
    set F := coreDistSq w with hFdef
    set r := Real.sqrt F with hrdef
    have hF : F = (ρ - 2) ^ 2 + w 1 ^ 2 := rfl
    have hrF : r ^ 2 = F := Real.sq_sqrt (by linarith)
    have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
    have hk1 : 0 < 1 - (4 * r - 2) ^ 2 := by
      have h1 : (1 : ℝ) / 4 < r := by nlinarith
      have h2 : r < 3 / 4 := by nlinarith
      nlinarith
    set D := -(r + 4 * (ρ - 2)) with hDdef
    have hD0 : 0 < D := by linarith
    have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
    have hn : 0 < 4 * r + (ρ - 2) := by nlinarith [sq_nonneg (w 1)]
    have h15 := Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)
    have e0 : hyp (-(w 0 / w 2)) = ρ / w 2 := by
      rw [← neg_div, hyp_div hw2, neg_sq, add_comm]
    have e1 : hyp (Real.sqrt 15 * w 1 / D) = (4 * r + (ρ - 2)) / D := by
      rw [hyp_div hD0, mul_pow, h15]
      congr 1
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) hn.le, hDdef]
      linear_combination (-15 : ℝ) * hrF - 15 * hF
    have e2 : scale ((4 * r - 2) / Real.sqrt (1 - (4 * r - 2) ^ 2)) = 2 * r := by
      have hs := Real.sqrt_pos.2 hk1
      rw [scale, hyp_div hs, Real.sq_sqrt hk1.le, sub_add_cancel, Real.sqrt_one]
      field_simp
      ring
    have h4 : 4 * ((4 * r + (ρ - 2)) / D) + 1 = 15 * r / D := by
      field_simp
      rw [hDdef]; ring
    have hax : axial (!₂[-(w 0 / w 2), Real.sqrt 15 * w 1 / D,
        (4 * r - 2) / Real.sqrt (1 - (4 * r - 2) ^ 2)]) = ρ := by
      simp only [axial, Matrix.cons_val, e1, e2, h4]
      field_simp
      rw [hDdef]; ring
    ext i
    fin_cases i
    · simp only [chart_coord, hax, Fin.zero_eta, Matrix.cons_val, e0]
      field_simp
    · simp only [chart_coord, Fin.mk_one, Matrix.cons_val, e1, e2, h4]
      field_simp
      linear_combination w 1 * h15
    · simp only [chart_coord, hax, Fin.reduceFinMk, Matrix.cons_val, e0]
      field_simp
  open_source := isOpen_univ
  open_target := by
    have := continuous_coreDistSq
    exact ((isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const)).inter (isOpen_Ioo.preimage this)
  continuousOn_toFun := by
    refine Continuous.continuousOn ?_
    unfold chart axial scale
    have := continuous_hyp
    have h0 : ∀ x, hyp x ≠ 0 := fun x => (hyp_pos x).ne'
    have h1 : ∀ x, 4 * hyp x + 1 ≠ 0 := fun x => by linarith [hyp_pos x]
    fun_prop (disch := intros; first | exact h0 _ | exact h1 _ | norm_num)
  continuousOn_invFun := by
    intro w hw
    obtain ⟨⟨hw2, hD⟩, hF1, hF2⟩ := hw
    simp only [mem_ofPred_eq] at hw2 hD
    refine ContinuousAt.continuousWithinAt ?_
    have hk1 : 0 < 1 - (4 * Real.sqrt (coreDistSq w) - 2) ^ 2 := by
      have := Real.sq_sqrt (show 0 ≤ coreDistSq w by linarith)
      have h1 : (1 : ℝ) / 4 < Real.sqrt (coreDistSq w) := by
        nlinarith [Real.sqrt_nonneg (coreDistSq w)]
      have h2 : Real.sqrt (coreDistSq w) < 3 / 4 := by nlinarith
      nlinarith
    have hc := continuous_coreDistSq
    refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
    fin_cases i
    · show ContinuousAt (fun v : E3 => -(v 0 / v 2)) w
      exact (ContinuousAt.div (f := fun v : E3 => v 0) (g := fun v : E3 => v 2)
        (by fun_prop) (by fun_prop) hw2.ne').neg
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) (neg_ne_zero.2 hD.ne)
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) (Real.sqrt_pos.2 hk1).ne'

theorem isOpenEmbedding_chart : IsOpenEmbedding chart := chartHomeomorph.isOpenEmbedding rfl

theorem chart_zero : chart 0 = torusMap torusBase := by
  rw [torusMap_torusBase]
  ext i
  fin_cases i <;> simp [chart_coord, axial, scale, hyp]
  norm_num

/-- The differential of the chart at the origin. -/
private def chartDeriv : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin (Matrix.diagonal ![-(3 / 2), Real.sqrt 15 / 10, -(1 / 4)]))

private theorem proj_comp_chartDeriv (i : Fin 3) :
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp chartDeriv =
      ![-(3 / 2), Real.sqrt 15 / 10, -(1 / 4)] i • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) := by
  ext v
  simp [chartDeriv, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

private theorem hasFDerivAt_chart : HasFDerivAt chart chartDeriv 0 := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  rw [hasFDerivWithinAt_univ,
    show (PiLp.proj 2 _ i : E3 →L[ℝ] ℝ) = EuclideanSpace.proj i from rfl, proj_comp_chartDeriv]
  have hp : ∀ j : Fin 3,
      HasFDerivAt (fun v : E3 => v j) (EuclideanSpace.proj j : E3 →L[ℝ] ℝ) 0 :=
    fun j => PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (0 : E3) j
  have hdiv : HasDerivAt (fun x => x / hyp x) 1 0 :=
    HasDerivAt.congr_deriv ((hasDerivAt_id (0 : ℝ)).div hasDerivAt_hyp_zero (hyp_pos 0).ne')
      (by simp [hyp])
  have hscale : HasDerivAt scale (1 / 2) 0 := by
    unfold scale
    simpa using ((hdiv.div_const 2).const_add (1 : ℝ))
  have hinv : HasDerivAt (fun x => (hyp x)⁻¹) 0 0 :=
    (hasDerivAt_hyp_zero.inv (hyp_pos 0).ne').congr_deriv (by simp)
  have hne : (4 : ℝ) * hyp 0 + 1 ≠ 0 := by linarith [hyp_pos 0]
  have hden : HasDerivAt (fun x => 4 * hyp x + 1) 0 0 := by
    simpa using (hasDerivAt_hyp_zero.const_mul 4).add_const (1 : ℝ)
  have hquo : HasDerivAt (fun x => (hyp x + 4) / (4 * hyp x + 1)) 0 0 :=
    ((hasDerivAt_hyp_zero.add_const 4).div hden hne).congr_deriv (by simp)
  have hmer : HasDerivAt (fun x => Real.sqrt 15 / 2 * x / (4 * hyp x + 1))
      (Real.sqrt 15 / 10) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (Real.sqrt 15 / 2)).div hden hne).congr_deriv
      (by simp [hyp]; ring)
  have hax : HasFDerivAt axial (-(1 / 4 : ℝ) • (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ)) 0 := by
    have h := (((hscale.div_const 2).comp_hasFDerivAt_of_eq (0 : E3) (hp 2) (by simp)).mul
      (hquo.comp_hasFDerivAt_of_eq (0 : E3) (hp 1) (by simp))).const_sub 2
    refine HasFDerivAt.congr_fderiv (h.congr_of_eventuallyEq (.of_forall fun v => ?_)) ?_
    · simp [axial]
    · ext v; simp [scale, hyp]; norm_num
  fin_cases i
  · refine HasFDerivAt.congr_fderiv
      (hax.mul (hdiv.comp_hasFDerivAt_of_eq (0 : E3) (hp 0) (by simp))).neg ?_
    ext v; simp [axial, scale, hyp]; norm_num
  · refine HasFDerivAt.congr_fderiv
      ((hscale.comp_hasFDerivAt_of_eq (0 : E3) (hp 2) (by simp)).mul
        (hmer.comp_hasFDerivAt_of_eq (0 : E3) (hp 1) (by simp))) ?_
    ext v; simp [scale, hyp]
  · refine HasFDerivAt.congr_fderiv ((hax.mul
      (hinv.comp_hasFDerivAt_of_eq (0 : E3) (hp 0) (by simp))).congr_of_eventuallyEq
        (.of_forall fun v => by simp [chart_coord, div_eq_mul_inv])) ?_
    ext v; simp [axial, scale, hyp]

theorem isTopologicallyOrientationPreserving_chart :
    IsTopologicallyOrientationPreserving (standardOrientation 3) (standardOrientation 3) chart := by
  refine IsTopologicallyOrientationPreservingAt.isTopologicallyOrientationPreserving
    isOpenEmbedding_chart.continuous isOpenEmbedding_chart.injective (x := 0)
    (isTopologicallyOrientationPreservingAt_of_preservesOrientation isOpen_univ (mem_univ _)
      isOpenEmbedding_chart.continuous.continuousOn isOpenEmbedding_chart.injective.injOn
      hasFDerivAt_chart.differentiableAt.mdifferentiableAt ?_)
  have e : differential (𝓡 3) (𝓡 3) chart 0 = chartDeriv := by
    rw [← hasFDerivAt_chart.fderiv, ← mfderiv_eq_fderiv]
    rfl
  rw [e]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [chartDeriv, LinearMap.coe_toContinuousLinearMap, Matrix.toEuclideanLin,
    Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Matrix.det_diagonal]
  simp [Fin.prod_univ_three]

end Canon.CassonHeegaard.StabilisedModel

end
