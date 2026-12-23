/-
The chart of the band that hangs from the standard coupon.
-/
import Canon.Lemmas.RibbonGraph.Tail.Basic

/-!
# The chart of the band below the standard coupon

The standard coupon over a centred object is the rectangle of the centre plane `x = 1 / 2`
between the heights `1 / 3` and `2 / 3` whose second coordinate runs from a margin `ε` to
`1 - ε`. This file gives a chart of the plane that continues this rectangle downwards to the
bottom face of the cube: above the height `-1 / 12` of the chart it is the affine map of the
rectangle, and below the height `-1 / 4` it is the map `(q₁, q₂) ↦ (1 / 2, q₁, q₂ + 1 / 3)`.
Between these heights the two maps are blended. The chart stays in the centre plane, its third
coordinate depends on the second coordinate of the chart only and increases with it, and its
second coordinate increases with the first coordinate of the chart. So the chart is an injective
immersion of the whole plane.

* `RibbonGraphB.crownBlend`: the blending profile.
* `RibbonGraphB.crownHeight`: the height in the cube over a height of the chart.
* `RibbonGraphB.crownChart`: the chart.
* `RibbonGraphB.fderiv_crownChart`, `RibbonGraphB.chartNormal_crownChart`: its derivative and
  its normal vector.
* `RibbonGraphB.crownChart_injective`, `RibbonGraphB.fderiv_crownChart_injective`: it is an
  injective immersion.
-/

open Set
open scoped ContDiff

noncomputable section

namespace RibbonGraphB

/-! ### The blending profile -/

/-- The blending profile of the band below the standard coupon: a smooth function that is `1`
below the height `-1 / 4` and `0` above the height `-1 / 12`, and decreases between them. -/
def crownBlend (y : ℝ) : ℝ :=
  1 - smoothStep (-1 / 4) (-1 / 12) y

/-- The blending profile is smooth. -/
theorem contDiff_crownBlend : ContDiff ℝ ∞ crownBlend :=
  contDiff_const.sub (contDiff_smoothStep _ _)

/-- Below the height `-1 / 4` the blending profile is `1`. -/
theorem crownBlend_of_le {y : ℝ} (h : y ≤ -1 / 4) : crownBlend y = 1 := by
  rw [crownBlend, smoothStep_of_le (by norm_num) h, sub_zero]

/-- Above the height `-1 / 12` the blending profile is `0`. -/
theorem crownBlend_of_ge {y : ℝ} (h : -1 / 12 ≤ y) : crownBlend y = 0 := by
  rw [crownBlend, smoothStep_of_ge (by norm_num) h, sub_self]

/-- The blending profile is not negative. -/
theorem crownBlend_nonneg (y : ℝ) : 0 ≤ crownBlend y :=
  sub_nonneg.2 (smoothStep_le_one _ _ _)

/-- The blending profile is at most `1`. -/
theorem crownBlend_le_one (y : ℝ) : crownBlend y ≤ 1 :=
  sub_le_self _ (smoothStep_nonneg _ _ _)

/-- The derivative of the blending profile. -/
theorem hasDerivAt_crownBlend (y : ℝ) : HasDerivAt crownBlend (deriv crownBlend y) y :=
  (contDiff_crownBlend.differentiable (by simp) y).hasDerivAt

/-- The blending profile decreases. -/
theorem deriv_crownBlend_nonpos (y : ℝ) : deriv crownBlend y ≤ 0 := by
  have h : HasDerivAt crownBlend (0 - deriv (smoothStep (-1 / 4) (-1 / 12)) y) y :=
    (hasDerivAt_const y (1 : ℝ)).sub
      ((contDiff_smoothStep _ _).differentiable (by simp) y).hasDerivAt
  rw [h.deriv]
  linarith [deriv_smoothStep_nonneg (show (-1 / 4 : ℝ) < -1 / 12 by norm_num) y]

/-- Above the height `-1 / 12` the derivative of the blending profile vanishes. -/
theorem deriv_crownBlend_of_gt {y : ℝ} (h : -1 / 12 < y) : deriv crownBlend y = 0 := by
  have : crownBlend =ᶠ[nhds y] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds h] with s hs
    exact crownBlend_of_ge (le_of_lt hs)
  rw [this.deriv_eq]
  simp

/-- The derivative of the blending profile has the sign of the height: it vanishes at the
positive heights. -/
theorem deriv_crownBlend_mul_nonneg (y : ℝ) : 0 ≤ deriv crownBlend y * y := by
  rcases lt_or_ge (-1 / 12) y with h | h
  · rw [deriv_crownBlend_of_gt h, zero_mul]
  · exact mul_nonneg_of_nonpos_of_nonpos (deriv_crownBlend_nonpos y) (by linarith)

/-! ### The height in the cube -/

/-- The height in the cube of the points of the chart of height `y`: the height `1 / 3 + y / 3`
of the rectangle of the coupon above the height `-1 / 12`, and the height `y + 1 / 3` below the
height `-1 / 4`. -/
def crownHeight (y : ℝ) : ℝ :=
  1 / 3 + 1 / 3 * y + crownBlend y * (2 / 3 * y)

/-- The rate at which the height in the cube grows with the height of the chart. -/
def crownRise (y : ℝ) : ℝ :=
  1 / 3 + (deriv crownBlend y * (2 / 3 * y) + crownBlend y * (2 / 3))

/-- The height in the cube grows at least at the rate `1 / 3`. -/
theorem third_le_crownRise (y : ℝ) : 1 / 3 ≤ crownRise y := by
  have h1 := deriv_crownBlend_mul_nonneg y
  have h2 := crownBlend_nonneg y
  unfold crownRise
  nlinarith

/-- The rate `crownRise y` is positive. -/
theorem crownRise_pos (y : ℝ) : 0 < crownRise y :=
  lt_of_lt_of_le (by norm_num) (third_le_crownRise y)

/-- The derivative of the height in the cube. -/
theorem hasDerivAt_crownHeight (y : ℝ) : HasDerivAt crownHeight (crownRise y) y := by
  have h1 : HasDerivAt (fun y : ℝ => 1 / 3 + 1 / 3 * y) (1 / 3) y := by
    simpa using ((hasDerivAt_id y).const_mul (1 / 3 : ℝ)).const_add (1 / 3)
  have h2 : HasDerivAt (fun y : ℝ => 2 / 3 * y) (2 / 3) y := by
    simpa using (hasDerivAt_id y).const_mul (2 / 3 : ℝ)
  exact h1.add ((hasDerivAt_crownBlend y).mul h2)

/-- The height in the cube increases strictly with the height of the chart. -/
theorem strictMono_crownHeight : StrictMono crownHeight :=
  strictMono_of_deriv_pos fun y => by
    rw [(hasDerivAt_crownHeight y).deriv]
    exact crownRise_pos y

/-- The height is smooth. -/
theorem contDiff_crownHeight : ContDiff ℝ ∞ crownHeight := by
  unfold crownHeight
  exact (contDiff_const.add (contDiff_const.mul contDiff_id)).add
    (contDiff_crownBlend.mul (contDiff_const.mul contDiff_id))

/-- Above the height `-1 / 12` the height in the cube is that of the rectangle of the coupon. -/
theorem crownHeight_of_ge {y : ℝ} (h : -1 / 12 ≤ y) : crownHeight y = 1 / 3 + 1 / 3 * y := by
  rw [crownHeight, crownBlend_of_ge h, zero_mul, add_zero]

/-- Below the height `-1 / 4` the height in the cube is the height above the lower edge. -/
theorem crownHeight_of_le {y : ℝ} (h : y ≤ -1 / 4) : crownHeight y = y + 1 / 3 := by
  rw [crownHeight, crownBlend_of_le h]
  ring

/-- The lower edge of the band is on the bottom face. -/
theorem crownHeight_neg_third : crownHeight (-(1 / 3)) = 0 := by
  rw [crownHeight_of_le (by norm_num)]
  norm_num

/-- The bottom base of the coupon is at the height `1 / 3`. -/
theorem crownHeight_zero : crownHeight 0 = 1 / 3 := by
  rw [crownHeight_of_ge (by norm_num)]
  norm_num

/-- At and below the bottom base of the coupon the height is at most `1 / 3`. -/
theorem crownHeight_le_third {y : ℝ} (h : y ≤ 0) : crownHeight y ≤ 1 / 3 :=
  crownHeight_zero ▸ strictMono_crownHeight.monotone h

/-- Above the lower edge of the band the height is positive. -/
theorem crownHeight_pos {y : ℝ} (h : -(1 / 3) < y) : 0 < crownHeight y :=
  crownHeight_neg_third ▸ strictMono_crownHeight h

/-! ### The chart -/

/-- The rate at which the second coordinate in the cube grows with the first coordinate of the
chart. -/
def crownSlope (ε y : ℝ) : ℝ :=
  1 - 2 * ε + 2 * ε * crownBlend y

/-- The second coordinate in the cube grows with the first coordinate of the chart. -/
theorem crownSlope_pos {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) (y : ℝ) : 0 < crownSlope ε y := by
  have h2 := crownBlend_nonneg y
  unfold crownSlope
  nlinarith

/-- **The chart of the band below the standard coupon** with the margin `ε`: the rectangle of
the centre plane between the heights `1 / 3` and `2 / 3` whose second coordinate runs from `ε`
to `1 - ε`, continued downwards to the bottom face, where it is the map
`(q₁, q₂) ↦ (1 / 2, q₁, q₂ + 1 / 3)`. -/
def crownChart (ε : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, ε + (1 - 2 * ε) * q.1 + crownBlend q.2 * (2 * ε * q.1 - ε), crownHeight q.2)

/-- The second coordinate of a point of the chart is affine along the rows, with the slope of
the row. -/
theorem crownChart_snd_fst (ε : ℝ) (q : ℝ × ℝ) :
    (crownChart ε q).2.1 = ε * (1 - crownBlend q.2) + crownSlope ε q.2 * q.1 := by
  simp only [crownChart, crownSlope]
  ring

/-- The chart is smooth. -/
theorem contDiff_crownChart (ε : ℝ) : ContDiff ℝ ∞ (crownChart ε) := by
  have hb : ContDiff ℝ ∞ fun q : ℝ × ℝ => crownBlend q.2 := contDiff_crownBlend.comp contDiff_snd
  have hh : ContDiff ℝ ∞ fun q : ℝ × ℝ => crownHeight q.2 :=
    contDiff_crownHeight.comp contDiff_snd
  exact contDiff_const.prodMk
    (((contDiff_const.add (contDiff_const.mul contDiff_fst)).add
      (hb.mul ((contDiff_const.mul contDiff_fst).sub contDiff_const))).prodMk hh)

/-- Above the height `-1 / 12` the chart is the affine map of the rectangle of the coupon. -/
theorem crownChart_of_ge (ε : ℝ) {q : ℝ × ℝ} (h : -1 / 12 ≤ q.2) :
    crownChart ε q = flatPlaque (1 / 2, ε, 1 / 3) (1 - 2 * ε) (1 / 3) q := by
  simp only [crownChart, flatPlaque, crownBlend_of_ge h, crownHeight_of_ge h, zero_mul, add_zero]

/-- Below the height `-1 / 4` the chart is the vertical band over the centre line. -/
theorem crownChart_of_le (ε : ℝ) {q : ℝ × ℝ} (h : q.2 ≤ -1 / 4) :
    crownChart ε q = (1 / 2, q.1, q.2 + 1 / 3) := by
  simp only [crownChart, crownBlend_of_le h, crownHeight_of_le h, one_mul]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show ε + (1 - 2 * ε) * q.1 + (2 * ε * q.1 - ε) = q.1
  ring

/-- The derivative of the chart. -/
theorem fderiv_crownChart (ε : ℝ) (q u : ℝ × ℝ) :
    fderiv ℝ (crownChart ε) q u =
      (0, crownSlope ε q.2 * u.1 + deriv crownBlend q.2 * (2 * ε * q.1 - ε) * u.2,
        crownRise q.2 * u.2) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
  have hb : HasFDerivAt (fun q : ℝ × ℝ => crownBlend q.2)
      (deriv crownBlend q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hasDerivAt_crownBlend q.2).comp_hasFDerivAt q h2
  have hY := ((h1.const_mul (1 - 2 * ε)).const_add ε).add
    (hb.mul ((h1.const_mul (2 * ε)).sub_const ε))
  have hZ : HasFDerivAt (fun q : ℝ × ℝ => crownHeight q.2)
      (crownRise q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hasDerivAt_crownHeight q.2).comp_hasFDerivAt q h2
  have hK : HasFDerivAt (crownChart ε) _ q :=
    (hasFDerivAt_const (1 / 2 : ℝ) q).prodMk (hY.prodMk hZ)
  rw [hK.fderiv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, crownSlope]
    ring
  · simp

/-- The normal vector of the chart points in the first coordinate direction. -/
theorem chartNormal_crownChart (ε : ℝ) (q : ℝ × ℝ) :
    chartNormal (crownChart ε) q = (crownSlope ε q.2 * crownRise q.2, 0, 0) := by
  simp only [chartNormal, cross3, fderiv_crownChart]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

/-- The chart is an immersion of the plane. -/
theorem fderiv_crownChart_injective {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (crownChart ε) q) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  rw [fderiv_crownChart] at hu
  have e2 : crownRise q.2 * u.2 = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hu
  have hu2 : u.2 = 0 := (mul_eq_zero.1 e2).resolve_left (crownRise_pos q.2).ne'
  have e1 : crownSlope ε q.2 * u.1 + deriv crownBlend q.2 * (2 * ε * q.1 - ε) * u.2 = 0 :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hu
  rw [hu2, mul_zero, add_zero] at e1
  exact Prod.ext ((mul_eq_zero.1 e1).resolve_left (crownSlope_pos h0 h1 q.2).ne') hu2

/-- The chart is injective on the plane. -/
theorem crownChart_injective {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    Function.Injective (crownChart ε) := by
  intro q q' h
  have e2 : crownHeight q.2 = crownHeight q'.2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  have hq2 : q.2 = q'.2 := strictMono_crownHeight.injective e2
  have e1 : (crownChart ε q).2.1 = (crownChart ε q').2.1 := by rw [h]
  rw [crownChart_snd_fst, crownChart_snd_fst, ← hq2] at e1
  have hq1 : q.1 = q'.1 :=
    mul_left_cancel₀ (crownSlope_pos h0 h1 q.2).ne' (add_left_cancel e1)
  exact Prod.ext hq1 hq2

/-- The second coordinate of the points of the chart over the columns between `1 / 4` and
`3 / 4` lies strictly between `0` and `1`. -/
theorem crownChart_snd_fst_mem {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) {q : ℝ × ℝ}
    (hq : q.1 ∈ Icc (1 / 4 : ℝ) (3 / 4)) : (crownChart ε q).2.1 ∈ Ioo (0 : ℝ) 1 := by
  have hb0 := crownBlend_nonneg q.2
  have hb1 := crownBlend_le_one q.2
  obtain ⟨hq1, hq2⟩ := hq
  have e : (crownChart ε q).2.1 = (1 - crownBlend q.2) * (ε + (1 - 2 * ε) * q.1) +
      crownBlend q.2 * q.1 := by
    simp only [crownChart]
    ring
  rw [e]
  have h3 : 0 < ε + (1 - 2 * ε) * q.1 := by nlinarith
  have h4 : ε + (1 - 2 * ε) * q.1 < 1 := by nlinarith
  constructor
  · rcases eq_or_lt_of_le hb0 with hb | hb
    · rw [← hb]
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hb1) h3.le, mul_pos hb (show (0 : ℝ) < q.1 by linarith)]
  · rcases eq_or_lt_of_le hb0 with hb | hb
    · rw [← hb]
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 h4.le),
        mul_pos hb (show (0 : ℝ) < 1 - q.1 by linarith)]

end RibbonGraphB

end
