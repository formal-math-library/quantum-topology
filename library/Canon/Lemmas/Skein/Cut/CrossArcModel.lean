/-
The returning arc left at the boundary by the smoothing of the crossing of two consecutive ends,
as a stated tangle of the half-plane.
-/
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.QuantumTrace.SquareArc
import Canon.Lemmas.Skein.Cut.CrossPictures
import Canon.Lemmas.Skein.Wall.ChartStretch

/-!
# The returning arc of the crossing of two consecutive ends

When the heights of two consecutive ends of a stated tangle are exchanged, the two strands cross
once near the boundary, and one of the two smoothings of this crossing cuts off a returning arc:
it leaves the higher end, over the boundary point `(0, -1)` of the half-plane, runs along the
line `x₁ = -1`, turns back and returns along the line `x₁ = 1` to the lower end, over the
boundary point `(0, 1)`.  In the coordinates of the chart of the crossing the arc is the picture
`Skein.crossArc`: the vertical ribbon of half-width `1/4` over the curve

`τ ↦ (11/8 - smoothAbs τ / 16, twistCoord (smoothAbs τ) τ)`, `τ ∈ [-22, 22]`,

at the heights `smoothTransition (-3/8 - τ/16)`.  This file gives the model of this arc: the
stated tangle `Skein.KRel.crossArcTangle μ ν` of the half-plane whose image under the stretch
`(x₀, x₁) ↦ (crossArcStretch x₀, x₁)` is that ribbon, where
`crossArcStretch x = (14/5) x / √(1 + 4 x²)`.  The stretch leaves room between the arc, which
lies where `x₀ ≤ 21/16`, and the rest of the picture: it maps the points with `x₀ ≤ 2` onto a
region containing the arc and the points with `x₀ ≤ 3` into the region `x₀ < 7/5`.

## Main definitions and statements

* `Skein.KRel.crossArcStretch`, `Skein.KRel.crossArcPlane`: the stretch and the second
  coordinate of the curve.
* `Skein.KRel.crossArcTangle μ ν`: the model of the arc as a stated tangle of the half-plane,
  with the label `μ` on its higher end and the label `ν` on its lower end.
* `Skein.KRel.image_crossArcTangle`: its image under the stretch is the picture
  `Skein.crossArc`.
* `Skein.KRel.mem_crossArcTangle_ends`: its ends are `Skein.upperEnd` and `Skein.lowerEnd`.
* `Skein.KRel.isVerticalArc_crossArcTangle`: it is a vertical arc from the higher end to the
  lower end.
* `Skein.KRel.abs_le_of_mem_crossArcTangle`: it lies in the box of the standard pictures at the
  boundary.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace KRel

/-! ### The functions -/

/-- The stretch of the first coordinate of the half-plane: an increasing function with value
`0` at `0` and values less than `7/5`. -/
def crossArcStretch (x : ℝ) : ℝ :=
  14 / 5 * x / √(1 + 4 * x ^ 2)

/-- The inverse of the stretch on the interval `(-7/5, 7/5)`. -/
def crossArcStretchInv (y : ℝ) : ℝ :=
  5 * y / √(196 - 100 * y ^ 2)

/-- The second coordinate of the curve of the returning arc of the crossing, the point of
parameter `τ` of the arc `d = smoothAbs s` read in the chart of the crossing: an odd function
equal to `-1` for `τ ≤ -3/2` and to `1` for `τ ≥ 3/2`. -/
def crossArcPlane (τ : ℝ) : ℝ :=
  twistCoord (smoothAbs τ) τ

/-- The curve of the model of the returning arc of the crossing, from the point `(0, -1)` to the
point `(0, 1)`. -/
def crossArcCurve (t : ℝ) : EuclideanHalfSpace 2 :=
  HalfPlaneBand.pt (crossArcStretchInv (11 / 8 - smoothAbs (44 * t - 22) / 16))
    (crossArcPlane (44 * t - 22))

/-- The height of the middle line of the returning arc of the crossing along its curve. -/
def crossArcHeight (t : ℝ) : ℝ :=
  Real.smoothTransition (-(3 / 8) - (44 * t - 22) / 16)

/-! ### The stretch -/

/-- The stretch fixes `0`. -/
theorem crossArcStretch_zero : crossArcStretch 0 = 0 := by
  simp [crossArcStretch]

/-- The stretch is smooth. -/
theorem contDiff_crossArcStretch : ContDiff ℝ ∞ crossArcStretch := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ => 1 + 4 * x ^ 2 := by fun_prop
  exact (contDiff_const.mul contDiff_id).div (h1.sqrt fun x => by positivity)
    fun x => (Real.sqrt_pos.2 (by positivity)).ne'

/-- The derivative of the stretch is positive. -/
theorem deriv_crossArcStretch_pos (x : ℝ) : 0 < deriv crossArcStretch x := by
  have hQ : (0 : ℝ) < 1 + 4 * x ^ 2 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => 1 + 4 * y ^ 2) (8 * x) x := by
    have h := ((hasDerivAt_pow 2 x).const_mul 4).const_add 1
    have e : (4 : ℝ) * (((2 : ℕ) : ℝ) * x ^ (2 - 1)) = 8 * x := by
      norm_num
      ring
    rwa [e] at h
  have h2 := ((hasDerivAt_id x).const_mul (14 / 5 : ℝ)).div (h1.sqrt hQ.ne')
    (Real.sqrt_pos.2 hQ).ne'
  have h3 : deriv crossArcStretch x =
      (14 / 5 * 1 * √(1 + 4 * x ^ 2) - 14 / 5 * id x * (8 * x / (2 * √(1 + 4 * x ^ 2)))) /
        √(1 + 4 * x ^ 2) ^ 2 := h2.deriv
  rw [h3]
  generalize hDdef : √(1 + 4 * x ^ 2) = D
  have hD0 : 0 < D := hDdef ▸ Real.sqrt_pos.2 hQ
  have hD2 : D ^ 2 = 1 + 4 * x ^ 2 := hDdef ▸ Real.sq_sqrt hQ.le
  have e : 14 / 5 * 1 * D - 14 / 5 * id x * (8 * x / (2 * D)) = 14 / 5 / D := by
    simp only [id]
    field_simp
    linarith
  rw [e]
  positivity

/-- The values of the stretch are less than `7/5`. -/
theorem crossArcStretch_lt (x : ℝ) : crossArcStretch x < 7 / 5 := by
  have hQ : (0 : ℝ) < 1 + 4 * x ^ 2 := by positivity
  have h1 : 2 * x < √(1 + 4 * x ^ 2) := by
    rcases le_or_gt x 0 with h | h
    · exact lt_of_le_of_lt (by linarith) (Real.sqrt_pos.2 hQ)
    · exact (Real.lt_sqrt (by linarith)).2 (by nlinarith)
  rw [crossArcStretch, div_lt_iff₀ (Real.sqrt_pos.2 hQ)]
  linarith

/-- The stretch undoes its inverse on the interval `(-7/5, 7/5)`. -/
theorem crossArcStretch_crossArcStretchInv {y : ℝ} (hy : 100 * y ^ 2 < 196) :
    crossArcStretch (crossArcStretchInv y) = y := by
  have hD : 0 < 196 - 100 * y ^ 2 := by linarith
  rw [crossArcStretch, crossArcStretchInv]
  generalize hDdef : √(196 - 100 * y ^ 2) = D
  have hD0 : 0 < D := hDdef ▸ Real.sqrt_pos.2 hD
  have hD2 : D ^ 2 = 196 - 100 * y ^ 2 := hDdef ▸ Real.sq_sqrt hD.le
  have e : 1 + 4 * (5 * y / D) ^ 2 = (14 / D) ^ 2 := by
    field_simp
    linarith
  rw [e, Real.sqrt_sq (by positivity)]
  field_simp

/-- The inverse of the stretch is nonnegative at the nonnegative points. -/
theorem crossArcStretchInv_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ crossArcStretchInv y :=
  div_nonneg (by linarith) (Real.sqrt_nonneg _)

/-- The inverse of the stretch maps the interval `[0, 21/16]` into `[0, 2]`. -/
theorem crossArcStretchInv_le_two {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 21 / 16) :
    crossArcStretchInv y ≤ 2 := by
  have hD : 0 < 196 - 100 * y ^ 2 := by nlinarith
  rw [crossArcStretchInv, div_le_iff₀ (Real.sqrt_pos.2 hD)]
  have h1 : 5 * y / 2 ≤ √(196 - 100 * y ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

/-! ### The second coordinate of the curve -/

private theorem crossArcPlane_den_pos (τ : ℝ) : 0 < smoothAbs (smoothAbs τ) ^ 2 + τ ^ 2 := by
  have := smoothAbs_pos (smoothAbs τ)
  positivity

/-- The second coordinate of the curve in terms of the rounded absolute value. -/
theorem crossArcPlane_eq (τ : ℝ) :
    crossArcPlane τ = √2 * τ / √(smoothAbs (smoothAbs τ) ^ 2 + τ ^ 2) := by
  rw [crossArcPlane, twistCoord, sq, smoothAbs_mul_self (smoothAbs τ), sq]
  congr 2
  ring

/-- The second coordinate of the curve is a smooth function of the parameter. -/
theorem contDiff_crossArcPlane : ContDiff ℝ ∞ crossArcPlane := by
  have h1 : ContDiff ℝ ∞ fun τ : ℝ => smoothAbs (smoothAbs τ) ^ 2 + τ ^ 2 :=
    ((contDiff_smoothAbs.comp contDiff_smoothAbs).pow 2).add (contDiff_id.pow 2)
  have h2 : crossArcPlane = fun τ : ℝ => √2 * τ / √(smoothAbs (smoothAbs τ) ^ 2 + τ ^ 2) :=
    funext crossArcPlane_eq
  rw [h2]
  exact (contDiff_const.mul contDiff_id).div (h1.sqrt fun τ => (crossArcPlane_den_pos τ).ne')
    fun τ => (Real.sqrt_pos.2 (crossArcPlane_den_pos τ)).ne'

/-- The square of the second coordinate of the curve. -/
theorem crossArcPlane_sq (τ : ℝ) :
    crossArcPlane τ ^ 2 = 2 * τ ^ 2 / (smoothAbs (smoothAbs τ) ^ 2 + τ ^ 2) := by
  rw [crossArcPlane_eq, div_pow, mul_pow, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (crossArcPlane_den_pos τ).le]

/-- The second coordinate of the curve lies in `[-1, 1]`. -/
theorem crossArcPlane_sq_le_one (τ : ℝ) : crossArcPlane τ ^ 2 ≤ 1 := by
  rw [crossArcPlane_sq, div_le_one (crossArcPlane_den_pos τ)]
  have h1 : |τ| ≤ smoothAbs τ := abs_le_smoothAbs τ
  have h2 : |smoothAbs τ| ≤ smoothAbs (smoothAbs τ) := abs_le_smoothAbs _
  have h3 : τ ^ 2 ≤ smoothAbs (smoothAbs τ) ^ 2 :=
    sq_le_sq' (by linarith [neg_abs_le τ, le_abs_self (smoothAbs τ)])
      (by linarith [le_abs_self τ, le_abs_self (smoothAbs τ)])
  linarith

/-- The second coordinate of the curve is an odd function of the parameter. -/
theorem crossArcPlane_neg (τ : ℝ) : crossArcPlane (-τ) = -crossArcPlane τ := by
  rw [crossArcPlane_eq, crossArcPlane_eq, smoothAbs_neg, neg_sq, mul_neg, neg_div]

/-- The second coordinate of the curve is `1` for `τ ≥ 3/2`. -/
theorem crossArcPlane_of_ge {τ : ℝ} (h : 3 / 2 ≤ τ) : crossArcPlane τ = 1 := by
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have e : τ ^ 2 + τ ^ 2 = (√2 * τ) ^ 2 := by
    rw [mul_pow, h2]
    ring
  have h0 : 0 < √2 * τ := mul_pos (Real.sqrt_pos.2 (by norm_num)) (by linarith)
  rw [crossArcPlane_eq, HalfPlaneCrossing.smoothAbs_of_ge h, HalfPlaneCrossing.smoothAbs_of_ge h, e,
    Real.sqrt_sq h0.le, div_self h0.ne']

/-- The second coordinate of the curve is `-1` for `τ ≤ -3/2`. -/
theorem crossArcPlane_of_le {τ : ℝ} (h : τ ≤ -(3 / 2)) : crossArcPlane τ = -1 := by
  have h1 := crossArcPlane_neg (-τ)
  rw [neg_neg, crossArcPlane_of_ge (τ := -τ) (by linarith)] at h1
  exact h1

/-- The parameter of a point of the curve in terms of its second coordinate. -/
theorem crossArcPlane_mul_div (τ : ℝ) :
    crossArcPlane τ * smoothAbs (smoothAbs τ) / √(2 - crossArcPlane τ ^ 2) = τ := by
  have hM0 : 0 < smoothAbs (smoothAbs τ) := smoothAbs_pos _
  have hQ := crossArcPlane_den_pos τ
  have hq0 : 0 < √(smoothAbs (smoothAbs τ) ^ 2 + τ ^ 2) := Real.sqrt_pos.2 hQ
  have hq2 : √(smoothAbs (smoothAbs τ) ^ 2 + τ ^ 2) ^ 2 = smoothAbs (smoothAbs τ) ^ 2 + τ ^ 2 :=
    Real.sq_sqrt hQ.le
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have e : 2 - crossArcPlane τ ^ 2 =
      (√2 * smoothAbs (smoothAbs τ) / √(smoothAbs (smoothAbs τ) ^ 2 + τ ^ 2)) ^ 2 := by
    rw [crossArcPlane_sq, div_pow, mul_pow, h2, hq2]
    field_simp
    ring
  rw [e, Real.sqrt_sq (by positivity), crossArcPlane_eq]
  field_simp

/-! ### The curve -/

/-- For `|τ| ≤ 22` the rounded absolute value of `τ` is at most `22`, with equality only for
`|τ| = 22`. -/
private theorem smoothAbs_le_twentyTwo {τ : ℝ} (h : |τ| ≤ 22) :
    smoothAbs τ ≤ 22 ∧ (smoothAbs τ = 22 → |τ| = 22) := by
  rcases le_or_gt (3 / 2) |τ| with h1 | h1
  · rw [smoothAbs_eq_abs_of_le h1]
    exact ⟨h, id⟩
  · have := smoothAbs_le τ
    exact ⟨by linarith, fun h2 => by linarith⟩

private theorem abs_param_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : |44 * t - 22| ≤ 22 :=
  abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Along the curve the first coordinate, read in the chart of the crossing, stays in the
interval `[0, 21/16]`. -/
private theorem crossArc_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ 11 / 8 - smoothAbs (44 * t - 22) / 16 ∧
      11 / 8 - smoothAbs (44 * t - 22) / 16 ≤ 21 / 16 := by
  have h1 := (smoothAbs_le_twentyTwo (abs_param_le ht)).1
  have h2 := one_le_smoothAbs (44 * t - 22)
  constructor <;> linarith

private theorem crossArc_lt {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 21 / 16) : 100 * y ^ 2 < 196 := by
  nlinarith

/-- The first coordinate of the curve of the model. -/
theorem crossArcCurve_val_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (crossArcCurve t).val 0 = crossArcStretchInv (11 / 8 - smoothAbs (44 * t - 22) / 16) := by
  rw [crossArcCurve, HalfPlaneBand.pt_val_zero, max_eq_left]
  exact crossArcStretchInv_nonneg (crossArc_mem ht).1

/-- The second coordinate of the curve of the model. -/
theorem crossArcCurve_val_one (t : ℝ) : (crossArcCurve t).val 1 = crossArcPlane (44 * t - 22) :=
  HalfPlaneBand.pt_val_one _ _

/-- The first coordinate of the image of the curve of the model under the stretch. -/
theorem halfPlaneStretch_crossArcCurve_val_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (halfPlaneStretch crossArcStretch (crossArcCurve t)).val 0 =
      11 / 8 - smoothAbs (44 * t - 22) / 16 := by
  obtain ⟨h0, h1⟩ := crossArc_mem ht
  rw [halfPlaneStretch, halfPlanePt_val_zero]
  have e := crossArcCurve_val_zero ht
  rw [e, crossArcStretch_crossArcStretchInv (crossArc_lt h0 h1), max_eq_left h0]

/-- The curve of the model starts at the boundary point `(0, -1)`. -/
theorem crossArcCurve_zero : crossArcCurve 0 = HalfPlaneBand.pt 0 (-1) := by
  have e : (44 : ℝ) * 0 - 22 = -22 := by norm_num
  rw [crossArcCurve, e, crossArcPlane_of_le (by norm_num),
    HalfPlaneCrossing.smoothAbs_of_le_neg (by norm_num)]
  norm_num [crossArcStretchInv]

/-- The curve of the model ends at the boundary point `(0, 1)`. -/
theorem crossArcCurve_one : crossArcCurve 1 = HalfPlaneBand.pt 0 1 := by
  have e : (44 : ℝ) * 1 - 22 = 22 := by norm_num
  rw [crossArcCurve, e, crossArcPlane_of_ge (by norm_num),
    HalfPlaneCrossing.smoothAbs_of_ge (by norm_num)]
  norm_num [crossArcStretchInv]

/-- The middle line of the model starts at the height `1`. -/
theorem crossArcHeight_zero : crossArcHeight 0 = 1 := by
  rw [crossArcHeight]
  exact Real.smoothTransition.one_of_one_le (by norm_num)

/-- The middle line of the model ends at the height `0`. -/
theorem crossArcHeight_one : crossArcHeight 1 = 0 := by
  rw [crossArcHeight]
  exact Real.smoothTransition.zero_of_nonpos (by norm_num)

/-! ### The parameter as a function on the half-plane -/

/-- A function on the plane whose value at the point of parameter `t` of the image of the curve
of the model is `44 * t - 22`. -/
private def paramFun (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  v 1 * smoothAbs (22 - 16 * crossArcStretch (v 0)) / √(2 - v 1 ^ 2)

private theorem differentiableAt_paramFun {v : EuclideanSpace ℝ (Fin 2)} (hv : v 1 ^ 2 < 2) :
    DifferentiableAt ℝ paramFun v := by
  have h0 : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 2) => v 0) v :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt
  have h1 : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 2) => v 1) v :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt
  have hg : Differentiable ℝ crossArcStretch := contDiff_crossArcStretch.differentiable (by simp)
  have hs : Differentiable ℝ smoothAbs := contDiff_smoothAbs.differentiable (by simp)
  have h2 : DifferentiableAt ℝ
      (fun v : EuclideanSpace ℝ (Fin 2) => smoothAbs (22 - 16 * crossArcStretch (v 0))) v :=
    (hs _).comp v ((((hg _).comp v h0).const_mul 16).const_sub 22)
  have h3 : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 2) => 2 - v 1 ^ 2) v :=
    (h1.pow 2).const_sub 2
  have h4 : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 2) => √(2 - v 1 ^ 2)) v :=
    h3.sqrt (sub_pos.2 hv).ne'
  have h5 : √(2 - v 1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hv)).ne'
  unfold paramFun
  fun_prop (disch := assumption)

private theorem paramFun_crossArcCurve {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    paramFun (crossArcCurve t).val = 44 * t - 22 := by
  obtain ⟨h0, h1⟩ := crossArc_mem ht
  have e0 := crossArcCurve_val_zero ht
  have e1 := crossArcCurve_val_one t
  have e : 22 - 16 * (11 / 8 - smoothAbs (44 * t - 22) / 16) = smoothAbs (44 * t - 22) := by ring
  rw [paramFun, e0, e1, crossArcStretch_crossArcStretchInv (crossArc_lt h0 h1), e]
  exact crossArcPlane_mul_div _

/-- The curve of the model of the returning arc has no double point. -/
theorem injOn_crossArcCurve : InjOn crossArcCurve (Icc 0 1) := by
  intro t ht t' ht' e
  have h := paramFun_crossArcCurve ht
  rw [e, paramFun_crossArcCurve ht'] at h
  linarith

/-! ### The model of the returning arc as a stated tangle -/

/-- The vertical band over the curve of the model of the returning arc, with its heights and the
half-width `1/4`, is a boundary tangle of the thickened half-plane. -/
theorem isTangleParam_crossArcBand :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand crossArcCurve crossArcHeight (1 / 4)) := by
  have haff : ContDiff ℝ ∞ fun t : ℝ => 44 * t - 22 := by fun_prop
  have hy : ContDiff ℝ ∞ fun t : ℝ => 11 / 8 - smoothAbs (44 * t - 22) / 16 :=
    contDiff_const.sub ((contDiff_smoothAbs.comp haff).div_const 16)
  have hx : ContDiffOn ℝ ∞
      (fun t : ℝ => crossArcStretchInv (11 / 8 - smoothAbs (44 * t - 22) / 16)) (Icc 0 1) := by
    have hD : ∀ t ∈ Icc (0 : ℝ) 1,
        0 < 196 - 100 * (11 / 8 - smoothAbs (44 * t - 22) / 16) ^ 2 := fun t ht => by
      obtain ⟨h0, h1⟩ := crossArc_mem ht
      linarith [crossArc_lt h0 h1]
    have h1 : ContDiffOn ℝ ∞
        (fun t : ℝ => 196 - 100 * (11 / 8 - smoothAbs (44 * t - 22) / 16) ^ 2) (Icc 0 1) :=
      (contDiff_const.sub (contDiff_const.mul (hy.pow 2))).contDiffOn
    exact (contDiff_const.mul hy).contDiffOn.div (h1.sqrt fun t ht => (hD t ht).ne')
      fun t ht => (Real.sqrt_pos.2 (hD t ht)).ne'
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ crossArcCurve (Icc 0 1) :=
    HalfPlaneBand.contMDiffOn_pt hx (contDiff_crossArcPlane.comp haff).contDiffOn
      fun t ht => crossArcStretchInv_nonneg (crossArc_mem ht).1
  refine isTangleParam_verticalArc _ hsm (fun t ht => ?_) ?_ (by norm_num) injOn_crossArcCurve
    (fun t ht => ?_) ?_ ?_ (fun _ => ?_)
  · -- the parameter is a function on the half-plane, differentiable along the curve
    have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) crossArcCurve (Icc 0 1) t :=
      (hsm t ht).mdifferentiableWithinAt (by simp)
    have hu := uniqueDiffOn_Icc zero_lt_one t ht
    have hv : ((𝓡∂ 2) (crossArcCurve t)) 1 ^ 2 < 2 := by
      have h1 : ((𝓡∂ 2) (crossArcCurve t)) 1 = crossArcPlane (44 * t - 22) :=
        crossArcCurve_val_one t
      rw [h1]
      linarith [crossArcPlane_sq_le_one (44 * t - 22)]
    have hπ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ)
        (fun z : EuclideanHalfSpace 2 => paramFun z.val) (crossArcCurve t) :=
      (differentiableAt_paramFun hv).mdifferentiableAt.comp _
        ((ModelWithCorners.contMDiff (I := 𝓡∂ 2) (n := ∞) _).mdifferentiableAt (by simp))
    refine Manifold.mfderivWithin_ne_zero_of_comp (c := 44) hπ hd hu ?_ (by norm_num)
    have h1 : HasDerivAt (fun s : ℝ => 44 * s - 22) 44 t := by
      simpa using ((hasDerivAt_id t).const_mul 44).sub_const 22
    exact h1.hasDerivWithinAt.congr (fun s hs => paramFun_crossArcCurve hs)
      (paramFun_crossArcCurve ht)
  · exact (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (haff.div_const 16))).contDiffOn
  · obtain ⟨h0, h1⟩ := crossArc_mem ht
    have hD : 0 < √(196 - 100 * (11 / 8 - smoothAbs (44 * t - 22) / 16) ^ 2) :=
      Real.sqrt_pos.2 (by linarith [crossArc_lt h0 h1])
    rw [crossArcCurve, HalfPlaneBand.pt_mem_boundary_iff, crossArcStretchInv]
    constructor
    · intro h
      have h2 : 11 / 8 - smoothAbs (44 * t - 22) / 16 ≤ 0 := by
        by_contra hc
        exact absurd h (not_le.2 (div_pos (by linarith [not_le.1 hc]) hD))
      have h3 : smoothAbs (44 * t - 22) = 22 := by linarith
      have h4 := (smoothAbs_le_twentyTwo (abs_param_le ht)).2 h3
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 22) |>.1 h4 with h5 | h5
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (rfl | rfl)
      · rw [show (44 : ℝ) * 0 - 22 = -22 by norm_num,
          HalfPlaneCrossing.smoothAbs_of_le_neg (by norm_num)]
        norm_num
      · rw [show (44 : ℝ) * 1 - 22 = 22 by norm_num,
          HalfPlaneCrossing.smoothAbs_of_ge (by norm_num)]
        norm_num
  · rw [crossArcCurve_zero]
    exact HalfPlaneBand.pt_mem_boundary_iff.2 le_rfl
  · rw [crossArcCurve_one]
    exact HalfPlaneBand.pt_mem_boundary_iff.2 le_rfl
  · rw [crossArcHeight_zero, crossArcHeight_one]
    norm_num

variable {L : Type*}

/-- The model of the returning arc of the crossing of two consecutive ends as a stated tangle of
the half-plane, with the label `μ` on its higher end, over the boundary point `(0, -1)` at the
height `1`, and the label `ν` on its lower end, over the boundary point `(0, 1)` at the height
`0`. -/
def crossArcTangle (μ ν : L) : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  arcTangle isTangleParam_crossArcBand μ ν

/-- The image of the model of the returning arc under the stretch of the half-plane, with the
parameter of its curve: the vertical ribbon of half-width `1/4` over the curve
`τ ↦ (11/8 - smoothAbs τ / 16, crossArcPlane τ)`, `τ ∈ [-22, 22]`, at the heights
`smoothTransition (-3/8 - τ/16)`. -/
theorem image_crossArcTangle_bands (μ ν : L) :
    Prod.map (halfPlaneStretch crossArcStretch) id '' (crossArcTangle μ ν).1.1 =
      {p | ∃ τ ∈ Icc (-22 : ℝ) 22, p.1.val 0 = 11 / 8 - smoothAbs τ / 16 ∧
        p.1.val 1 = crossArcPlane τ ∧
        |p.2 - Real.smoothTransition (-(3 / 8) - τ / 16)| ≤ 1 / 4} := by
  rw [crossArcTangle, arcTangle_verticalBand_bands (by norm_num)]
  ext p
  constructor
  · rintro ⟨q, ⟨t, ht, e, hq⟩, rfl⟩
    refine ⟨44 * t - 22, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_, ?_, hq⟩
    · change (halfPlaneStretch crossArcStretch q.1).val 0 = _
      rw [e, halfPlaneStretch_crossArcCurve_val_zero ht]
    · change (halfPlaneStretch crossArcStretch q.1).val 1 = _
      rw [halfPlaneStretch_val_one, e, crossArcCurve_val_one]
  · rintro ⟨τ, hτ, h0, h1, h2⟩
    have ht : (τ + 22) / 44 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have e : 44 * ((τ + 22) / 44) - 22 = τ := by ring
    refine ⟨(crossArcCurve ((τ + 22) / 44), p.2), ⟨(τ + 22) / 44, ht, rfl, ?_⟩, ?_⟩
    · rw [crossArcHeight, e]
      exact h2
    · refine Prod.ext (halfPlane_ext ?_ ?_) rfl
      · change (halfPlaneStretch crossArcStretch (crossArcCurve ((τ + 22) / 44))).val 0 = _
        rw [halfPlaneStretch_crossArcCurve_val_zero ht, e, h0]
      · change (halfPlaneStretch crossArcStretch (crossArcCurve ((τ + 22) / 44))).val 1 = _
        rw [halfPlaneStretch_val_one, crossArcCurve_val_one, e, h1]

/-- **The image of the model of the returning arc under the stretch of the half-plane is the
arc `Skein.crossArc`** which the smoothing of the crossing of two consecutive ends leaves at the
boundary. -/
theorem image_crossArcTangle (μ ν : L) :
    Prod.map (halfPlaneStretch crossArcStretch) id '' (crossArcTangle μ ν).1.1 = crossArc := by
  rw [image_crossArcTangle_bands]
  ext p
  constructor
  · rintro ⟨τ, -, h0, h1, h2⟩
    exact ⟨τ, h0, h1, h2⟩
  · rintro ⟨τ, h0, h1, h2⟩
    refine ⟨τ, abs_le.1 ?_, h0, h1, h2⟩
    have h3 : 0 ≤ p.1.1 0 := p.1.2
    have h4 := abs_le_smoothAbs τ
    linarith

/-- A point of the closed half-plane is the boundary point `(0, b)` exactly when its coordinates
are `0` and `b`. -/
private theorem eq_pt_zero_iff (z : EuclideanHalfSpace 2) (b : ℝ) :
    z = HalfPlaneBand.pt 0 b ↔ z.val 0 = 0 ∧ z.val 1 = b := by
  constructor
  · rintro rfl
    exact ⟨by rw [HalfPlaneBand.pt_val_zero, max_self], HalfPlaneBand.pt_val_one 0 b⟩
  · rintro ⟨h0, h1⟩
    exact halfPlane_ext (by rw [h0, HalfPlaneBand.pt_val_zero, max_self])
      (by rw [h1, HalfPlaneBand.pt_val_one])

/-- The ends of the model of the returning arc with a given label: the higher end
`Skein.upperEnd` if the label is `μ`, and the lower end `Skein.lowerEnd` if the label is
`ν`. -/
theorem mem_crossArcTangle_ends (μ ν l : L) (p : EuclideanHalfSpace 2 × ℝ) :
    p ∈ (crossArcTangle μ ν).1.2 l ↔ p ∈ upperEnd ∧ μ = l ∨ p ∈ lowerEnd ∧ ν = l := by
  rw [crossArcTangle, mem_arcTangle_verticalBand_ends (by norm_num), crossArcCurve_zero,
    crossArcCurve_one, crossArcHeight_zero, crossArcHeight_one, eq_pt_zero_iff, eq_pt_zero_iff,
    sub_zero]
  exact ⟨fun h => h.imp (fun h => ⟨⟨h.2.1.1, h.2.1.2, h.2.2⟩, h.1⟩)
      fun h => ⟨⟨h.2.1.1, h.2.1.2, h.2.2⟩, h.1⟩,
    fun h => h.imp (fun h => ⟨h.2, ⟨h.1.1, h.1.2.1⟩, h.1.2.2⟩)
      fun h => ⟨h.2, ⟨h.1.1, h.1.2.1⟩, h.1.2.2⟩⟩

/-- The model of the returning arc is a vertical arc from its higher end to its lower end. -/
theorem isVerticalArc_crossArcTangle (μ ν : L) :
    (crossArcTangle μ ν).IsVerticalArc (HalfPlaneBand.pt 0 (-1), 1) (HalfPlaneBand.pt 0 1, 0)
      μ ν := by
  have h := isVerticalArc_arcTangle_verticalBand (by norm_num : (0 : ℝ) < 1 / 4)
    isTangleParam_crossArcBand injOn_crossArcCurve μ ν
  rwa [crossArcCurve_zero, crossArcCurve_one, crossArcHeight_zero, crossArcHeight_one] at h

/-- The model of the returning arc lies in the box of the standard pictures at the boundary. -/
theorem abs_le_of_mem_crossArcTangle (μ ν : L) {p : EuclideanHalfSpace 2 × ℝ}
    (hp : p ∈ (crossArcTangle μ ν).1.1) : (∀ k, |p.1.val k| ≤ 2) ∧ |p.2 - 1 / 2| ≤ 3 / 4 := by
  rw [crossArcTangle, arcTangle_verticalBand_bands (by norm_num)] at hp
  obtain ⟨t, ht, e, hp⟩ := hp
  obtain ⟨h0, h1⟩ := crossArc_mem ht
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · change |p.1.val 0| ≤ 2
      rw [e, crossArcCurve_val_zero ht, abs_of_nonneg (crossArcStretchInv_nonneg h0)]
      exact crossArcStretchInv_le_two h0 h1
    · change |p.1.val 1| ≤ 2
      rw [e, crossArcCurve_val_one]
      exact abs_le_of_sq_le_sq' (by nlinarith [crossArcPlane_sq_le_one (44 * t - 22)])
        (by norm_num) |> abs_le.2
  · have h3 := abs_le.1 hp
    have h4 := Real.smoothTransition.nonneg (-(3 / 8) - (44 * t - 22) / 16)
    have h5 := Real.smoothTransition.le_one (-(3 / 8) - (44 * t - 22) / 16)
    rw [crossArcHeight] at h3
    rw [abs_le]
    constructor <;> linarith [h3.1, h3.2]

end KRel

end Skein
