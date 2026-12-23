/-
The chart of the band below the square of a coupon of a drawing.
-/
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.EvalLaws.StandardCouponChart

/-!
# The chart of the band below the square of a drawn coupon

In the drawing of a coupon the square lies in the centre plane between the heights `1 / 3` and
`2 / 3`, and the legs below it are the curves `RibbonDiagramB.leg false`. The chart
`RibbonDiagramB.couponChart` continues the square downwards to the bottom face of the cube so
that these legs are its vertical lines: the point `(q₁, q₂)` goes to the point of the leg over
`q₁` at the height `RibbonGraphB.crownHeight q₂`.

* `RibbonDiagramB.couponChart`: the chart.
* `RibbonDiagramB.couponChart_injective`, `RibbonDiagramB.fderiv_couponChart_injective`: it is
  an injective immersion of the plane.
-/

open Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace RibbonDiagramB

/-- **The chart of the band below the square of a drawn coupon**: the vertical line over `q₁` is
the leg below the coupon over `q₁`, and the height is `RibbonGraphB.crownHeight q₂`. -/
def couponChart (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  leg false q.1 (3 * crownHeight q.2)

/-- The three coordinates of the chart. -/
theorem couponChart_apply (q : ℝ × ℝ) :
    couponChart q = (1 / 2, q.1 + legStep false (3 * crownHeight q.2) * (1 / 4 - q.1 / 2),
      crownHeight q.2) := by
  rw [couponChart, leg_apply]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp

/-- The chart is smooth. -/
theorem contDiff_couponChart : ContDiff ℝ ∞ couponChart := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => legStep false (3 * crownHeight q.2) :=
    (contDiff_legStep false).comp (contDiff_const.mul (contDiff_crownHeight.comp contDiff_snd))
  have e : couponChart = fun q : ℝ × ℝ =>
      ((1 / 2 : ℝ), q.1 + legStep false (3 * crownHeight q.2) * (1 / 4 - q.1 / 2),
        crownHeight q.2) := funext couponChart_apply
  rw [e]
  exact contDiff_const.prodMk ((contDiff_fst.add
    (h.mul (contDiff_const.sub (contDiff_fst.div_const _)))).prodMk
      (contDiff_crownHeight.comp contDiff_snd))

/-- The chart is injective on the plane. -/
theorem couponChart_injective : Function.Injective couponChart := by
  intro q q' h
  obtain ⟨h1, h2⟩ := leg_injective h
  exact Prod.ext h1 (strictMono_crownHeight.injective (by linarith))

/-- Above the height `-1 / 12` the chart is the affine map of the square. -/
theorem couponChart_of_ge {q : ℝ × ℝ} (h : -1 / 12 ≤ q.2) : couponChart q = square q := by
  rw [couponChart_apply, crownHeight_of_ge h, legStep_of_attached false (by simp; linarith),
    square_eq_flatPlaque]
  simp only [flatPlaque]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show q.1 + 1 * (1 / 4 - q.1 / 2) = 1 / 4 + 1 / 2 * q.1
  ring

/-- Below the height `-1 / 4` the chart is the vertical band over the centre line. -/
theorem couponChart_of_le {q : ℝ × ℝ} (h : q.2 ≤ -1 / 4) :
    couponChart q = (1 / 2, q.1, q.2 + 1 / 3) := by
  rw [couponChart_apply, crownHeight_of_le h, legStep_of_free false (by simp; linarith)]
  simp

/-- The rate at which the second coordinate in the cube grows along a row of the chart. -/
def couponSlope (y : ℝ) : ℝ :=
  1 - legStep false (3 * crownHeight y) / 2

/-- The second coordinate in the cube grows along the rows of the chart. -/
theorem couponSlope_pos (y : ℝ) : 0 < couponSlope y := by
  have := legStep_le_one false (3 * crownHeight y)
  unfold couponSlope
  linarith

/-- The derivative of the chart. -/
theorem fderiv_couponChart (q u : ℝ × ℝ) :
    fderiv ℝ couponChart q u =
      (0, couponSlope q.2 * u.1 + deriv (legStep false) (3 * crownHeight q.2) *
          (3 * crownRise q.2) * (1 / 4 - q.1 / 2) * u.2,
        crownRise q.2 * u.2) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
  have hZ : HasFDerivAt (fun q : ℝ × ℝ => crownHeight q.2)
      (crownRise q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hasDerivAt_crownHeight q.2).comp_hasFDerivAt q h2
  have hs : HasDerivAt (legStep false) (deriv (legStep false) (3 * crownHeight q.2))
      (3 * crownHeight q.2) := ((contDiff_legStep false).differentiable (by simp) _).hasDerivAt
  have hb := hs.comp_hasFDerivAt q (hZ.const_mul 3)
  have hY := h1.add (hb.mul ((h1.mul_const (2 : ℝ)⁻¹).const_sub (1 / 4)))
  have hK : HasFDerivAt (fun q : ℝ × ℝ => ((1 / 2 : ℝ),
      q.1 + legStep false (3 * crownHeight q.2) * (1 / 4 - q.1 * (2 : ℝ)⁻¹),
        crownHeight q.2)) _ q :=
    (hasFDerivAt_const (1 / 2 : ℝ) q).prodMk (hY.prodMk hZ)
  have e : couponChart = fun q : ℝ × ℝ => ((1 / 2 : ℝ),
      q.1 + legStep false (3 * crownHeight q.2) * (1 / 4 - q.1 * (2 : ℝ)⁻¹), crownHeight q.2) :=
    funext fun q => by rw [couponChart_apply]; simp [div_eq_mul_inv]
  rw [e, hK.fderiv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp only [couponSlope, ContinuousLinearMap.prod_apply, add_apply, smul_apply, neg_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Function.comp]
    ring
  · simp

/-- The normal vector of the chart points in the first coordinate direction. -/
theorem chartNormal_couponChart (q : ℝ × ℝ) :
    chartNormal couponChart q = (couponSlope q.2 * crownRise q.2, 0, 0) := by
  simp only [chartNormal, cross3, fderiv_couponChart]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

/-- The chart is an immersion of the plane. -/
theorem fderiv_couponChart_injective (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ couponChart q) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  rw [fderiv_couponChart] at hu
  have e2 : crownRise q.2 * u.2 = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hu
  have hu2 : u.2 = 0 := (mul_eq_zero.1 e2).resolve_left (crownRise_pos q.2).ne'
  have e1 : couponSlope q.2 * u.1 + deriv (legStep false) (3 * crownHeight q.2) *
      (3 * crownRise q.2) * (1 / 4 - q.1 / 2) * u.2 = 0 :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hu
  rw [hu2, mul_zero, add_zero] at e1
  exact Prod.ext ((mul_eq_zero.1 e1).resolve_left (couponSlope_pos q.2).ne') hu2

/-- The points of the band over the open interval lie in the open cube. -/
theorem couponChart_mem_openCube {q : ℝ × ℝ} (h1 : q.1 ∈ Ioo (0 : ℝ) 1)
    (h2 : q.2 ∈ Ioc (-(1 / 3) : ℝ) 0) : couponChart q ∈ openCube := by
  refine ⟨⟨?_, leg_snd_mem h1 false _⟩, ?_, ?_⟩
  · show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1
    constructor <;> norm_num
  · show (0 : ℝ) < (couponChart q).2.2
    rw [couponChart_apply]
    exact crownHeight_pos h2.1
  · show (couponChart q).2.2 < 1
    rw [couponChart_apply]
    linarith [crownHeight_le_third h2.2]

end RibbonDiagramB

end
