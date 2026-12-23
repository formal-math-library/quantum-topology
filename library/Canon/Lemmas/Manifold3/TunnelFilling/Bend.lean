/-
Radial diffeomorphisms of an inner product space onto balls which preserve the unit sphere.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Bending a space onto a ball

For `1 < K` the map `v ↦ K v / √(v² + K² - 1)` of the line fixes `0` and `1`, increases strictly
and has values in `(-K, K)`.  It is the effect on the squared length of a radial diffeomorphism of
an inner product space onto the ball of squared radius `K`, which preserves the unit sphere.

## Main definitions

* `Manifold3.TunnelFilling.bendSq K`, `Manifold3.TunnelFilling.unbendSq K`: the maps of the line.
* `Manifold3.TunnelFilling.bend K`, `Manifold3.TunnelFilling.unbend K`: the radial maps.
-/

open scoped ContDiff

noncomputable section

namespace Manifold3.TunnelFilling

/-- The strictly increasing map `v ↦ K v / √(v² + K² - 1)` of the line onto `(-K, K)`. -/
def bendSq (K v : ℝ) : ℝ := K * v / √(v ^ 2 + (K ^ 2 - 1))

/-- The inverse `w ↦ w √((K² - 1) / (K² - w²))` of `bendSq K` on `(-K, K)`. -/
def unbendSq (K w : ℝ) : ℝ := w * √((K ^ 2 - 1) / (K ^ 2 - w ^ 2))

variable {K : ℝ}

/-- The denominator of the bend is positive. -/
theorem bend_denom_pos (hK : 1 < K) (v : ℝ) : 0 < v ^ 2 + (K ^ 2 - 1) := by
  nlinarith [sq_nonneg v]

/-- The squares of the values of the bend are less than `K²`. -/
theorem bendSq_sq_lt (hK : 1 < K) (v : ℝ) : bendSq K v ^ 2 < K ^ 2 := by
  rw [bendSq, div_pow, mul_pow, Real.sq_sqrt (bend_denom_pos hK v).le,
    div_lt_iff₀ (bend_denom_pos hK v)]
  exact mul_lt_mul_of_pos_left (by nlinarith) (by positivity)

/-- The bend has values less than `K`. -/
theorem bendSq_lt (hK : 1 < K) (v : ℝ) : bendSq K v < K :=
  (le_abs_self _).trans_lt (by
    simpa [abs_of_pos (one_pos.trans hK)] using sq_lt_sq.1 (bendSq_sq_lt hK v))

/-- The ratio which the inverse of the bend takes the root of, at a value of the bend. -/
theorem bend_ratio (hK : 1 < K) (v : ℝ) :
    (K ^ 2 - 1) / (K ^ 2 - bendSq K v ^ 2) = (v ^ 2 + (K ^ 2 - 1)) / K ^ 2 := by
  have hd := bend_denom_pos hK v
  have hK2 : 0 < K ^ 2 - 1 := by nlinarith
  have h : K ^ 2 - bendSq K v ^ 2 = K ^ 2 * (K ^ 2 - 1) / (v ^ 2 + (K ^ 2 - 1)) := by
    rw [bendSq, div_pow, mul_pow, Real.sq_sqrt hd.le, eq_div_iff hd.ne', sub_mul,
      div_mul_cancel₀ _ hd.ne']
    ring
  rw [h]
  field_simp

/-- The inverse undoes the bend. -/
theorem unbendSq_bendSq (hK : 1 < K) (v : ℝ) : unbendSq K (bendSq K v) = v := by
  have hd := bend_denom_pos hK v
  have hK2 : 0 < K ^ 2 - 1 := by nlinarith
  have h : (K ^ 2 - 1) / (K ^ 2 - bendSq K v ^ 2) = (v ^ 2 + (K ^ 2 - 1)) / K ^ 2 :=
    bend_ratio hK v
  rw [unbendSq, h, Real.sqrt_div hd.le, Real.sqrt_sq (by linarith), bendSq]
  field_simp

/-- The bend undoes its inverse. -/
theorem bendSq_unbendSq (hK : 1 < K) {w : ℝ} (hw : w ^ 2 < K ^ 2) :
    bendSq K (unbendSq K w) = w := by
  have hK2 : 0 < K ^ 2 - 1 := by nlinarith
  have hd : 0 < K ^ 2 - w ^ 2 := by linarith
  have h : unbendSq K w ^ 2 + (K ^ 2 - 1) = K ^ 2 * ((K ^ 2 - 1) / (K ^ 2 - w ^ 2)) := by
    rw [unbendSq, mul_pow, Real.sq_sqrt (by positivity), ← mul_right_inj' hd.ne', mul_add]
    field_simp
    ring
  have hs : (0 : ℝ) < √((K ^ 2 - 1) / (K ^ 2 - w ^ 2)) := by positivity
  rw [bendSq, h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith), unbendSq]
  field_simp

/-- The bend fixes `0`. -/
@[simp] theorem bendSq_zero (K : ℝ) : bendSq K 0 = 0 := by simp [bendSq]

/-- The bend fixes `1`. -/
theorem bendSq_one (hK : 1 < K) : bendSq K 1 = 1 := by
  rw [bendSq, show (1 : ℝ) ^ 2 + (K ^ 2 - 1) = K ^ 2 by ring, Real.sqrt_sq (by linarith), mul_one,
    div_self (by linarith)]

/-- The bend is smooth. -/
theorem contDiff_bendSq (hK : 1 < K) : ContDiff ℝ ∞ (bendSq K) :=
  (contDiff_const.mul contDiff_id).div
    (((contDiff_id.pow 2).add contDiff_const).sqrt fun v => (bend_denom_pos hK v).ne')
    fun v => (Real.sqrt_pos.2 (bend_denom_pos hK v)).ne'

/-- The derivative of the bend. -/
theorem hasDerivAt_bendSq (hK : 1 < K) (v : ℝ) :
    HasDerivAt (bendSq K)
      (K * (K ^ 2 - 1) / ((v ^ 2 + (K ^ 2 - 1)) * √(v ^ 2 + (K ^ 2 - 1)))) v := by
  have hd := bend_denom_pos hK v
  have hs := Real.sqrt_pos.2 hd
  have hn : HasDerivAt (fun v : ℝ => K * v) K v := hasDerivAt_const_mul K
  have h1 : HasDerivAt (fun v : ℝ => v ^ 2 + (K ^ 2 - 1)) (2 * v) v :=
    ((hasDerivAt_pow 2 v).add_const (K ^ 2 - 1)).congr_deriv (by norm_num)
  have h : HasDerivAt (bendSq K) _ v := hn.div (h1.sqrt hd.ne') hs.ne'
  refine h.congr_deriv ?_
  field_simp
  rw [Real.sq_sqrt hd.le]
  ring

/-- The bend has positive derivative. -/
theorem deriv_bendSq_pos (hK : 1 < K) (v : ℝ) : 0 < deriv (bendSq K) v := by
  have hd := bend_denom_pos hK v
  have hK2 : 0 < K ^ 2 - 1 := by nlinarith
  rw [(hasDerivAt_bendSq hK v).deriv]
  positivity

/-- The bend is strictly increasing. -/
theorem strictMono_bendSq (hK : 1 < K) : StrictMono (bendSq K) :=
  strictMono_of_deriv_pos (deriv_bendSq_pos hK)

/-- The bend preserves the signs. -/
theorem bendSq_nonneg_iff (hK : 1 < K) {v : ℝ} : 0 ≤ bendSq K v ↔ 0 ≤ v := by
  conv_lhs => rw [← bendSq_zero K]
  exact (strictMono_bendSq hK).le_iff_le

/-- The bend preserves the sides of `1`. -/
theorem one_le_bendSq_iff (hK : 1 < K) {v : ℝ} : 1 ≤ bendSq K v ↔ 1 ≤ v := by
  conv_lhs => rw [← bendSq_one hK]
  exact (strictMono_bendSq hK).le_iff_le

/-- The inverse of the bend is smooth on `(-K, K)`. -/
theorem contDiffAt_unbendSq (hK : 1 < K) {w : ℝ} (hw : w ^ 2 < K ^ 2) :
    ContDiffAt ℝ ∞ (unbendSq K) w := by
  have hd : 0 < K ^ 2 - w ^ 2 := by linarith
  have hK2 : 0 < K ^ 2 - 1 := by nlinarith
  exact contDiffAt_id.mul ((contDiffAt_const.div
    (contDiffAt_const.sub ((contDiffAt_id (E := ℝ)).pow 2)) hd.ne').sqrt (div_pos hK2 hd).ne')

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial map onto the open ball of squared radius `K` with `bendSq K` as its effect on
squared lengths. -/
def bend (K : ℝ) (x : E) : E := √(K / √((‖x‖ ^ 2) ^ 2 + (K ^ 2 - 1))) • x

/-- The inverse of `bend K`. -/
def unbend (K : ℝ) (y : E) : E := √(√((K ^ 2 - 1) / (K ^ 2 - (‖y‖ ^ 2) ^ 2))) • y

/-- The squared length of a bent vector. -/
theorem norm_bend_sq (hK : 1 < K) (x : E) : ‖bend K x‖ ^ 2 = bendSq K (‖x‖ ^ 2) := by
  rw [bend, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity), bendSq]
  ring

/-- The squared length of an unbent vector. -/
theorem norm_unbend_sq (K : ℝ) (y : E) : ‖unbend K y‖ ^ 2 = unbendSq K (‖y‖ ^ 2) := by
  rw [unbend, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Real.sqrt_nonneg _),
    unbendSq]
  ring

/-- The radial inverse undoes the bend. -/
theorem unbend_bend (hK : 1 < K) (x : E) : unbend K (bend K x) = x := by
  have h := norm_bend_sq hK x
  have hd := bend_denom_pos hK (‖x‖ ^ 2)
  have hK2 : 0 < K ^ 2 - 1 := by nlinarith
  have hq := bend_ratio hK (‖x‖ ^ 2)
  rw [unbend, h, hq, bend, smul_smul, Real.sqrt_div hd.le, Real.sqrt_sq (by linarith),
    ← Real.sqrt_mul (by positivity)]
  have h1 : √((‖x‖ ^ 2) ^ 2 + (K ^ 2 - 1)) / K * (K / √((‖x‖ ^ 2) ^ 2 + (K ^ 2 - 1))) = 1 := by
    field_simp
  rw [h1, Real.sqrt_one, one_smul]

/-- The bend undoes its radial inverse on the ball. -/
theorem bend_unbend (hK : 1 < K) {y : E} (hy : ‖y‖ ^ 2 < K) : bend K (unbend K y) = y := by
  have hK2 : 0 < K ^ 2 - 1 := by nlinarith
  have hd : 0 < K ^ 2 - (‖y‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖y‖]
  have h : unbendSq K (‖y‖ ^ 2) ^ 2 + (K ^ 2 - 1) =
      K ^ 2 * ((K ^ 2 - 1) / (K ^ 2 - (‖y‖ ^ 2) ^ 2)) := by
    rw [unbendSq, mul_pow, Real.sq_sqrt (by positivity), ← mul_right_inj' hd.ne', mul_add]
    field_simp
    ring
  rw [bend, norm_unbend_sq, h, unbend, smul_smul, Real.sqrt_mul (sq_nonneg K),
    Real.sqrt_sq (by linarith)]
  have hr : 0 < √((K ^ 2 - 1) / (K ^ 2 - (‖y‖ ^ 2) ^ 2)) := Real.sqrt_pos.2 (div_pos hK2 hd)
  have h1 : K / (K * √((K ^ 2 - 1) / (K ^ 2 - (‖y‖ ^ 2) ^ 2))) *
      √((K ^ 2 - 1) / (K ^ 2 - (‖y‖ ^ 2) ^ 2)) = 1 := by
    rw [div_mul_eq_mul_div, div_self (mul_pos (by linarith) hr).ne']
  rw [← Real.sqrt_mul (by positivity), h1, Real.sqrt_one, one_smul]

/-- A bent vector lies in the ball. -/
theorem norm_bend_sq_lt (hK : 1 < K) (x : E) : ‖bend K x‖ ^ 2 < K := by
  rw [norm_bend_sq hK]
  exact bendSq_lt hK _

/-- The radial bend is smooth. -/
theorem contDiff_bend (hK : 1 < K) : ContDiff ℝ ∞ (bend K : E → E) := by
  have h1 : ContDiff ℝ ∞ fun x : E => √((‖x‖ ^ 2) ^ 2 + (K ^ 2 - 1)) :=
    (((contDiff_norm_sq ℝ).pow 2).add contDiff_const).sqrt fun x => (bend_denom_pos hK _).ne'
  refine ((contDiff_const.div h1 fun x => (Real.sqrt_pos.2 (bend_denom_pos hK _)).ne').sqrt
    fun x => ?_).smul contDiff_id
  exact (div_pos (by linarith) (Real.sqrt_pos.2 (bend_denom_pos hK _))).ne'

/-- The radial inverse of the bend is smooth on the ball. -/
theorem contDiffAt_unbend (hK : 1 < K) {y : E} (hy : ‖y‖ ^ 2 < K) :
    ContDiffAt ℝ ∞ (unbend K : E → E) y := by
  have hK2 : 0 < K ^ 2 - 1 := by nlinarith
  have hd : 0 < K ^ 2 - (‖y‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖y‖]
  exact (((contDiffAt_const.div (contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.pow 2))
    hd.ne').sqrt (div_pos hK2 hd).ne').sqrt
      (Real.sqrt_pos.2 (div_pos hK2 hd)).ne').smul contDiffAt_id

end Manifold3.TunnelFilling
