/-
The loop of the model bigon is a round circle in smooth coordinates of the plane.
-/
import Canon.Lemmas.SurfaceDiagram.BigonModel
import Canon.Lemmas.Analysis.SmoothReparam

/-!
# The loop of the model bigon

The loop enclosed by the two strands of the model bigon is the curve `softAbs x + roundedAbs y = 6`
of the plane, a square with rounded corners.  This file shows that it is the preimage of the unit
circle under a diffeomorphism of the plane.

The diffeomorphism is `Ξ (x, y) = (softRoot x * bigonLoopScale y / 6, y / 6)`.  Here `softRoot` is
the odd square root of `softAbs`, an increasing diffeomorphism of the line equal to `x / 2` near
the origin, and `bigonLoopScale` is the smooth positive function with
`bigonLoopScale y ^ 2 * (6 - roundedAbs y) = 36 - y²`, so that
`36 * ‖Ξ (x, y)‖² - 36 = bigonLoopScale y ^ 2 * (softAbs x + roundedAbs y - 6)`.

## Main definitions and results

* `Skein.SurfaceDiagram.deriv_softAbs_pos`: `softAbs` has positive derivative on the positive
  half-line.
* `Skein.SurfaceDiagram.softRoot`: the odd square root of `softAbs`, with `softRoot_sq`,
  `contDiff_softRoot`, `deriv_softRoot_pos`.
* `Skein.SurfaceDiagram.bigonLoopWeight`, `Skein.SurfaceDiagram.bigonLoopScale`: the functions of
  the height in the chart, with `bigonLoopScale_sq_mul`.
* `Skein.SurfaceDiagram.exists_loop_chart`: the chart of the loop.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

namespace SurfaceDiagram

/-! ### The derivative of the rounded absolute value -/

/-- `softAbs` vanishes at the origin. -/
theorem softAbs_zero : softAbs 0 = 0 := by
  rw [softAbs_of_abs_le_one (by simp)]
  ring

/-- `softAbs` is positive away from the origin. -/
theorem softAbs_pos {x : ℝ} (hx : x ≠ 0) : 0 < softAbs x := by
  rw [← softAbs_abs, ← softAbs_zero]
  exact softAbs_strictMonoOn (mem_Ici.2 le_rfl) (mem_Ici.2 (abs_nonneg x)) (abs_pos.2 hx)

/-- The derivative of `softAbs` on the positive half-line. -/
theorem hasDerivAt_softAbs {x : ℝ} (hx : 0 < x) :
    HasDerivAt softAbs
      ((1 - Real.smoothTransition ((x * x - 1) / 3)) * (x / 2) +
        Real.smoothTransition ((x * x - 1) / 3) +
        deriv Real.smoothTransition ((x * x - 1) / 3) * (2 * x / 3) * (x - x * x / 4)) x := by
  have hS : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((x * x - 1) / 3))
      ((x * x - 1) / 3) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have hq : HasDerivAt (fun x : ℝ => (x * x - 1) / 3) (2 * x / 3) x := by
    have h := (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).sub_const 1).div_const 3
    refine h.congr_deriv ?_
    ring
  have h1 : HasDerivAt (fun x : ℝ => Real.smoothTransition ((x * x - 1) / 3))
      (deriv Real.smoothTransition ((x * x - 1) / 3) * (2 * x / 3)) x :=
    HasDerivAt.comp x (h₂ := Real.smoothTransition) hS hq
  have h2 : HasDerivAt (fun x : ℝ => x * x / 4) (x / 2) x := by
    have h := ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 4
    refine h.congr_deriv ?_
    ring
  have h3 := ((h1.const_sub 1).mul h2).add (h1.mul (hasDerivAt_id' x))
  have h4 : softAbs =ᶠ[𝓝 x] fun x : ℝ =>
      (1 - Real.smoothTransition ((x * x - 1) / 3)) * (x * x / 4) +
        Real.smoothTransition ((x * x - 1) / 3) * x := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    unfold softAbs
    rw [abs_of_pos hy]
  refine (h3.congr_of_eventuallyEq h4).congr_deriv ?_
  ring

/-- `softAbs` has positive derivative on the positive half-line. -/
theorem deriv_softAbs_pos {x : ℝ} (hx : 0 < x) : 0 < deriv softAbs x := by
  rw [(hasDerivAt_softAbs hx).deriv]
  have hS0 := Real.smoothTransition.nonneg ((x * x - 1) / 3)
  have hS1 := Real.smoothTransition.le_one ((x * x - 1) / 3)
  have hd : 0 ≤ deriv Real.smoothTransition ((x * x - 1) / 3) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h1 : 0 < (1 - Real.smoothTransition ((x * x - 1) / 3)) * (x / 2) +
      Real.smoothTransition ((x * x - 1) / 3) := by
    rcases hS0.eq_or_lt with h | h
    · rw [← h]
      linarith
    · have h2 : 0 ≤ (1 - Real.smoothTransition ((x * x - 1) / 3)) * (x / 2) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
  have h2 : 0 ≤ deriv Real.smoothTransition ((x * x - 1) / 3) * (2 * x / 3) *
      (x - x * x / 4) := by
    rcases le_or_gt x 4 with h | h
    · exact mul_nonneg (mul_nonneg hd (by linarith)) (by nlinarith)
    · have h3 : Real.smoothTransition =ᶠ[𝓝 ((x * x - 1) / 3)] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (by nlinarith : (1 : ℝ) < (x * x - 1) / 3)] with z hz
        exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
      rw [h3.deriv_eq, deriv_const, zero_mul, zero_mul]
  linarith

/-! ### The odd square root of the rounded absolute value -/

/-- The quotient of `softAbs x` by the parabola `x² / 4`: a smooth positive even function, equal
to `1` for `|x| ≤ 1` and to `4 / |x|` for `|x| ≥ 2`. -/
def softRatio (x : ℝ) : ℝ :=
  1 - Real.smoothTransition ((x * x - 1) / 3) + Real.smoothTransition ((x * x - 1) / 3) * (4 / |x|)

/-- The odd square root of `softAbs`: a smooth increasing function of the line whose square is
`softAbs`, equal to `x / 2` for `|x| ≤ 1`. -/
def softRoot (x : ℝ) : ℝ :=
  x / 2 * Real.sqrt (softRatio x)

/-- Near the origin the quotient `softRatio` is `1`. -/
theorem softRatio_of_abs_le_one {x : ℝ} (h : |x| ≤ 1) : softRatio x = 1 := by
  have h1 : x * x ≤ 1 := by nlinarith [abs_le.1 h]
  unfold softRatio
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The quotient `softRatio` is positive. -/
theorem softRatio_pos (x : ℝ) : 0 < softRatio x := by
  have hS0 := Real.smoothTransition.nonneg ((x * x - 1) / 3)
  have hS1 := Real.smoothTransition.le_one ((x * x - 1) / 3)
  unfold softRatio
  rcases hS0.eq_or_lt with h | h
  · rw [← h]
    norm_num
  · have hx : x ≠ 0 := by
      rintro rfl
      rw [Real.smoothTransition.zero_of_nonpos (by norm_num)] at h
      exact lt_irrefl _ h
    have h1 : 0 < Real.smoothTransition ((x * x - 1) / 3) * (4 / |x|) :=
      mul_pos h (div_pos (by norm_num) (abs_pos.2 hx))
    linarith

/-- The quotient `softRatio` is an even function. -/
theorem softRatio_neg (x : ℝ) : softRatio (-x) = softRatio x := by
  unfold softRatio
  rw [neg_mul_neg, abs_neg]

/-- The quotient `softRatio` is smooth. -/
theorem contDiff_softRatio : ContDiff ℝ ∞ softRatio := by
  have hS : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition ((x * x - 1) / 3) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_id.mul contDiff_id).sub contDiff_const).div_const 3)
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have h1 : softRatio =ᶠ[𝓝 (0 : ℝ)] fun _ => 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with y hy
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
      exact softRatio_of_abs_le_one hy.le
    exact contDiffAt_const.congr_of_eventuallyEq h1
  · exact (contDiffAt_const.sub hS.contDiffAt).add
      (hS.contDiffAt.mul (contDiffAt_const.div (contDiffAt_abs hx) (abs_ne_zero.2 hx)))

/-- The odd square root of `softAbs` is smooth. -/
theorem contDiff_softRoot : ContDiff ℝ ∞ softRoot :=
  (contDiff_id.div_const 2).mul (contDiff_softRatio.sqrt fun x => (softRatio_pos x).ne')

/-- The square of `softRoot` is `softAbs`. -/
theorem softRoot_sq (x : ℝ) : softRoot x ^ 2 = softAbs x := by
  have h : x * x / 4 * (4 / |x|) = |x| := by
    by_cases hx : x = 0
    · subst hx
      simp
    · have h1 : |x| ≠ 0 := abs_ne_zero.2 hx
      rw [← abs_mul_abs_self x]
      field_simp
  unfold softRoot
  rw [mul_pow, Real.sq_sqrt (softRatio_pos x).le]
  unfold softRatio softAbs
  linear_combination Real.smoothTransition ((x * x - 1) / 3) * h

/-- `softRoot` is an odd function. -/
theorem softRoot_neg (x : ℝ) : softRoot (-x) = -softRoot x := by
  unfold softRoot
  rw [softRatio_neg]
  ring

/-- `softRoot` is positive on the positive half-line. -/
theorem softRoot_pos {x : ℝ} (hx : 0 < x) : 0 < softRoot x :=
  mul_pos (by linarith) (Real.sqrt_pos.2 (softRatio_pos x))

/-- On the positive half-line `softRoot` is the square root of `softAbs`. -/
theorem softRoot_eq_sqrt {x : ℝ} (hx : 0 < x) : softRoot x = Real.sqrt (softAbs x) := by
  rw [← softRoot_sq, Real.sqrt_sq (softRoot_pos hx).le]

/-- `softRoot` has positive derivative. -/
theorem deriv_softRoot_pos (x : ℝ) : 0 < deriv softRoot x := by
  have hpos : ∀ y : ℝ, 0 < y → 0 < deriv softRoot y := by
    intro y hy
    have h1 : softRoot =ᶠ[𝓝 y] fun y => Real.sqrt (softAbs y) := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      exact softRoot_eq_sqrt hz
    have h2 := (hasDerivAt_softAbs hy).sqrt (softAbs_pos hy.ne').ne'
    rw [h1.deriv_eq, h2.deriv, ← (hasDerivAt_softAbs hy).deriv]
    exact div_pos (deriv_softAbs_pos hy) (mul_pos two_pos (Real.sqrt_pos.2 (softAbs_pos hy.ne')))
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h1 : softRoot = fun y => -softRoot (-y) := by
      funext y
      rw [softRoot_neg, neg_neg]
    have h2 : deriv softRoot x = deriv (fun y => -softRoot (-y)) x :=
      congrArg (fun f => deriv f x) h1
    rw [h2, deriv.fun_neg, deriv_comp_neg, neg_neg]
    exact hpos (-x) (by linarith)
  · subst hx
    have h1 : softRoot =ᶠ[𝓝 (0 : ℝ)] fun y => y / 2 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with y hy
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
      unfold softRoot
      rw [softRatio_of_abs_le_one hy.le, Real.sqrt_one, mul_one]
    have h2 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) 0 := (hasDerivAt_id' (0 : ℝ)).div_const 2
    rw [h1.deriv_eq, h2.deriv]
    norm_num
  · exact hpos x hx

/-- `softRoot` tends to infinity at infinity. -/
theorem tendsto_softRoot_atTop : Tendsto softRoot atTop atTop := by
  refine Real.tendsto_sqrt_atTop.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have h1 : |x| = x := abs_of_nonneg (by linarith)
  rw [softRoot_eq_sqrt (by linarith), softAbs_of_two_le_abs (by rw [h1]; exact hx), h1]

/-- `softRoot` tends to minus infinity at minus infinity. -/
theorem tendsto_softRoot_atBot : Tendsto softRoot atBot atBot := by
  have h1 : Tendsto (fun x => -softRoot (-x)) atBot atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_softRoot_atTop.comp tendsto_neg_atBot_atTop)
  refine h1.congr fun x => ?_
  rw [softRoot_neg, neg_neg]

/-! ### The weight and the scale of the loop chart -/

/-- The weight of the loop chart: a smooth positive function of the height `y` with
`(36 - y²) * bigonLoopWeight y = 36 - roundedAbs y ^ 2`, equal to `1` for `y² ≥ 2`. -/
def bigonLoopWeight (y : ℝ) : ℝ :=
  1 - Real.smoothTransition (2 - y * y) / (36 - y * y)

/-- The horizontal scale of the loop chart at the height `y`: a smooth positive function with
`bigonLoopScale y ^ 2 * (6 - roundedAbs y) = 36 - y²`. -/
def bigonLoopScale (y : ℝ) : ℝ :=
  Real.sqrt ((6 + roundedAbs y) / bigonLoopWeight y)

/-- Away from the origin the weight is `1`. -/
theorem bigonLoopWeight_of_two_le {y : ℝ} (h : 2 ≤ y * y) : bigonLoopWeight y = 1 := by
  unfold bigonLoopWeight
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_div, sub_zero]

/-- The weight is positive. -/
theorem bigonLoopWeight_pos (y : ℝ) : 0 < bigonLoopWeight y := by
  rcases le_or_gt 2 (y * y) with h | h
  · rw [bigonLoopWeight_of_two_le h]
    exact one_pos
  · unfold bigonLoopWeight
    have h1 := Real.smoothTransition.le_one (2 - y * y)
    have h2 : Real.smoothTransition (2 - y * y) / (36 - y * y) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith

/-- The weight turns `36 - y²` into `36 - roundedAbs y ^ 2`. -/
theorem mul_bigonLoopWeight (y : ℝ) : (36 - y * y) * bigonLoopWeight y = 36 - roundedAbs y ^ 2 := by
  rw [roundedAbs_sq]
  rcases le_or_gt 2 (y * y) with h | h
  · rw [bigonLoopWeight_of_two_le h, Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · have h1 : (36 : ℝ) - y * y ≠ 0 := by linarith
    have h2 : (36 - y * y) * (Real.smoothTransition (2 - y * y) / (36 - y * y)) =
        Real.smoothTransition (2 - y * y) := by
      rw [mul_div_assoc']
      exact mul_div_cancel_left₀ _ h1
    unfold bigonLoopWeight
    rw [mul_sub, mul_one, h2]
    ring

/-- The weight is smooth. -/
theorem contDiff_bigonLoopWeight : ContDiff ℝ ∞ bigonLoopWeight := by
  have hS : ContDiff ℝ ∞ fun y : ℝ => Real.smoothTransition (2 - y * y) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id))
  rw [contDiff_iff_contDiffAt]
  intro y
  rcases lt_or_ge (y * y) 36 with h | h
  · exact contDiffAt_const.sub (hS.contDiffAt.div
      (contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_id)) (by linarith))
  · have h1 : bigonLoopWeight =ᶠ[𝓝 y] fun _ => 1 := by
      have h2 : IsOpen {z : ℝ | 2 < z * z} :=
        isOpen_lt continuous_const (continuous_id.mul continuous_id)
      filter_upwards [h2.mem_nhds (show 2 < y * y by linarith)] with z hz
      exact bigonLoopWeight_of_two_le (le_of_lt hz)
    exact contDiffAt_const.congr_of_eventuallyEq h1

/-- The quantity under the square root in `bigonLoopScale` is positive. -/
theorem bigonLoopScale_radicand_pos (y : ℝ) : 0 < (6 + roundedAbs y) / bigonLoopWeight y :=
  div_pos (by linarith [roundedAbs_pos y]) (bigonLoopWeight_pos y)

/-- The scale is positive. -/
theorem bigonLoopScale_pos (y : ℝ) : 0 < bigonLoopScale y :=
  Real.sqrt_pos.2 (bigonLoopScale_radicand_pos y)

/-- The scale is smooth. -/
theorem contDiff_bigonLoopScale : ContDiff ℝ ∞ bigonLoopScale :=
  ((contDiff_const.add contDiff_roundedAbs).div contDiff_bigonLoopWeight
    fun y => (bigonLoopWeight_pos y).ne').sqrt fun y => (bigonLoopScale_radicand_pos y).ne'

/-- The square of the scale turns `6 - roundedAbs y` into `36 - y²`. -/
theorem bigonLoopScale_sq_mul (y : ℝ) : bigonLoopScale y ^ 2 * (6 - roundedAbs y) = 36 - y * y := by
  have h := mul_bigonLoopWeight y
  have hw := (bigonLoopWeight_pos y).ne'
  unfold bigonLoopScale
  rw [Real.sq_sqrt (bigonLoopScale_radicand_pos y).le]
  field_simp
  linear_combination -h

/-! ### The chart -/

/-- **The loop of the model bigon is a round circle in smooth coordinates of the plane.**  There
is a diffeomorphism `Ξ` of the plane under which the loop of the model, the curve
`6 - softAbs x = roundedAbs y` with `|x| < 6`, is the preimage of the unit circle, and the
preimage of the closed unit disc lies in the square `|x| ≤ 6`, `|y| ≤ 6`. -/
theorem exists_loop_chart :
    ∃ Ξ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ ∞ Ξ ∧ ContDiff ℝ ∞ Ξ.symm ∧
      (∀ z, Ξ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
        |z 0| < 6 ∧ 6 - softAbs (z 0) = roundedAbs (z 1)) ∧
      ∀ z, Ξ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → |z 0| ≤ 6 ∧ |z 1| ≤ 6 := by
  set σ : ℝ ≃ₜ ℝ := SmoothReparam.homeomorph softRoot contDiff_softRoot deriv_softRoot_pos
    tendsto_softRoot_atTop tendsto_softRoot_atBot with hσ
  have hσs : ContDiff ℝ ∞ σ.symm := SmoothReparam.contDiff_homeomorph_symm _ _ _ _
  have hσa : ∀ x, σ x = softRoot x := fun x => rfl
  have hto : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) =>
      (!₂[softRoot (z 0) * bigonLoopScale (z 1) / 6, z 1 / 6] : EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simpa using ((contDiff_softRoot.comp (contDiff_plane_apply 0)).mul
        (contDiff_bigonLoopScale.comp (contDiff_plane_apply 1))).div_const 6
    · simpa using (contDiff_plane_apply 1).div_const 6
  have hinv : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) =>
      (!₂[σ.symm (6 * w 0 / bigonLoopScale (6 * w 1)), 6 * w 1] : EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · have h0 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) =>
          σ.symm (6 * w 0 / bigonLoopScale (6 * w 1)) :=
        hσs.comp ((contDiff_const.mul (contDiff_plane_apply 0)).div
          (contDiff_bigonLoopScale.comp (contDiff_const.mul (contDiff_plane_apply 1)))
          fun w => (bigonLoopScale_pos _).ne')
      simpa using h0
    · simpa using contDiff_const.mul (contDiff_plane_apply 1)
  let Ξ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z => !₂[softRoot (z 0) * bigonLoopScale (z 1) / 6, z 1 / 6]
      invFun := fun w => !₂[σ.symm (6 * w 0 / bigonLoopScale (6 * w 1)), 6 * w 1]
      left_inv := by
        intro z
        have h1 : 6 * (z 1 / 6) = z 1 := by ring
        have h2 : 6 * (softRoot (z 0) * bigonLoopScale (z 1) / 6) / bigonLoopScale (z 1) =
            softRoot (z 0) := by
          have := (bigonLoopScale_pos (z 1)).ne'
          field_simp
        ext i
        fin_cases i
        · change σ.symm (6 * (softRoot (z 0) * bigonLoopScale (z 1) / 6) /
            bigonLoopScale (6 * (z 1 / 6))) = z 0
          rw [h1, h2, ← hσa, σ.symm_apply_apply]
        · exact h1
      right_inv := by
        intro w
        have h1 : softRoot (σ.symm (6 * w 0 / bigonLoopScale (6 * w 1))) =
            6 * w 0 / bigonLoopScale (6 * w 1) := by
          rw [← hσa, σ.apply_symm_apply]
        ext i
        fin_cases i
        · change softRoot (σ.symm (6 * w 0 / bigonLoopScale (6 * w 1))) *
            bigonLoopScale (6 * w 1) / 6 = w 0
          rw [h1]
          have := (bigonLoopScale_pos (6 * w 1)).ne'
          field_simp
        · change 6 * w 1 / 6 = w 1
          ring
      continuous_toFun := hto.continuous
      continuous_invFun := hinv.continuous }
  have hΞ0 : ∀ z, Ξ z 0 = softRoot (z 0) * bigonLoopScale (z 1) / 6 := fun z => rfl
  have hΞ1 : ∀ z, Ξ z 1 = z 1 / 6 := fun z => rfl
  -- the squared norm of `Ξ z`, and its comparison with `1`
  have hnorm : ∀ z, ‖Ξ z‖ ^ 2 =
      (softAbs (z 0) * bigonLoopScale (z 1) ^ 2 + z 1 * z 1) / 36 := by
    intro z
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hΞ0, hΞ1, ← softRoot_sq]
    ring
  have hkey : ∀ z, ‖Ξ z‖ ^ 2 - 1 =
      bigonLoopScale (z 1) ^ 2 * (softAbs (z 0) - (6 - roundedAbs (z 1))) / 36 := by
    intro z
    rw [hnorm]
    linear_combination (1 / 36 : ℝ) * bigonLoopScale_sq_mul (z 1)
  have hsc : ∀ y, 0 < bigonLoopScale y ^ 2 := fun y => pow_pos (bigonLoopScale_pos y) 2
  -- a point with `softAbs x ≤ 5` has `|x| ≤ 5`
  have hx5 : ∀ x : ℝ, softAbs x ≤ 5 → |x| ≤ 5 := by
    intro x hx
    by_contra hcon
    rw [softAbs_of_two_le_abs (by linarith)] at hx
    exact hcon hx
  refine ⟨Ξ, hto, hinv, fun z => ?_, fun z hz => ?_⟩
  · rw [mem_sphere_zero_iff_norm]
    constructor
    · intro h
      have h0 := hkey z
      rw [h, one_pow, sub_self] at h0
      have h1 : bigonLoopScale (z 1) ^ 2 * (softAbs (z 0) - (6 - roundedAbs (z 1))) = 0 := by
        linarith
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 (hsc _).ne'
      · have h3 := hx5 (z 0) (by linarith [one_le_roundedAbs (z 1)])
        exact ⟨by linarith, by linarith⟩
    · rintro ⟨-, h⟩
      have h0 := hkey z
      rw [show softAbs (z 0) - (6 - roundedAbs (z 1)) = 0 by linarith, mul_zero, zero_div] at h0
      have h1 : ‖Ξ z‖ ^ 2 = 1 ^ 2 := by linarith
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h1
  · rw [mem_closedBall_zero_iff] at hz
    have h0 : ‖Ξ z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
    have h1 := hnorm z
    have h2 := hkey z
    have h3 : softAbs (z 0) ≤ 6 - roundedAbs (z 1) := by
      by_contra hcon
      have h4 : 0 < bigonLoopScale (z 1) ^ 2 * (softAbs (z 0) - (6 - roundedAbs (z 1))) :=
        mul_pos (hsc _) (by linarith)
      linarith
    have h4 := hx5 (z 0) (by linarith [one_le_roundedAbs (z 1)])
    have h5 : 0 ≤ softAbs (z 0) * bigonLoopScale (z 1) ^ 2 :=
      mul_nonneg (softAbs_nonneg _) (hsc _).le
    exact ⟨by linarith, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩

end SurfaceDiagram

end Skein
