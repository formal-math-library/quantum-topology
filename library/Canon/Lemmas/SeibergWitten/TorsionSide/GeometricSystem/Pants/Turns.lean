/-
Maps of the plane less two points to the circle with given turns around them.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CoreCoordinates
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# Turns around two points of the plane

The regions `‖z‖ < 1/2`, `‖z - 1‖ < 1/4` and `2 < ‖z‖` are punctured neighbourhoods of the ends of
the plane less `0` and `1`.  Two smooth maps to the circle have on them exactly the directions
`(z, 1, z)` and `(1, z - 1, z)`: their powers give every pair of turns around `0` and `1`.

## Main definitions

* `SeibergWitten.TorsionSide.Pants.direction`: the direction of a complex number.
* `SeibergWitten.TorsionSide.Pants.turnZero`, `SeibergWitten.TorsionSide.Pants.turnOne`: the maps.

## Main results

* `SeibergWitten.TorsionSide.Pants.contMDiffAt_turnZero`,
  `SeibergWitten.TorsionSide.Pants.contMDiffAt_turnOne`: they are smooth.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace SeibergWitten.TorsionSide.Pants

attribute [local instance] finrank_real_complex_fact'

/-- The direction of a complex number, `1` at zero. -/
def direction (z : ℂ) : Circle :=
  Circle.exp (Complex.arg z)

theorem norm_smul_direction (z : ℂ) : ‖z‖ • (direction z : ℂ) = z := by
  rw [direction, Circle.coe_exp, Complex.real_smul]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem direction_smul {r : ℝ} (hr : 0 < r) (u : Circle) : direction (r • (u : ℂ)) = u := by
  rw [direction, Complex.real_smul, Complex.arg_real_mul _ hr, Circle.exp_arg]

theorem direction_one : direction 1 = 1 := by
  simp [direction]

theorem direction_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    direction (z * w) = direction z * direction w := by
  conv_lhs => rw [← norm_smul_direction z, ← norm_smul_direction w, smul_mul_smul_comm,
    ← Circle.coe_mul]
  exact direction_smul (mul_pos (norm_pos_iff.2 hz) (norm_pos_iff.2 hw)) _

theorem direction_neg {z : ℂ} (hz : z ≠ 0) : direction (-z) = direction (-1) * direction z := by
  rw [← direction_mul (neg_ne_zero.2 one_ne_zero) hz, neg_one_mul]

/-- The direction is smooth away from zero. -/
theorem contMDiffAt_direction {z : ℂ} (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ direction z := by
  have hp : coreCoordinates (((1 : Circle), direction z), -Real.log ‖z‖) = (1, z) := by
    refine Prod.ext rfl ?_
    show Real.exp (- -Real.log ‖z‖) • (direction z : ℂ) = z
    rw [neg_neg, Real.exp_log (norm_pos_iff.2 hz), norm_smul_direction]
  have h := isLocalDiffeomorph_coreCoordinates (((1 : Circle), direction z), -Real.log ‖z‖)
  have hs := h.localInverse_contMDiffAt
  have hev := h.localInverse_eventuallyEq_right
  rw [hp] at hs hev
  have hpair : ContMDiffAt 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (fun v : ℂ => ((1 : Circle), v)) z :=
    contMDiffAt_const.prodMk contMDiffAt_id
  refine ((contMDiff_snd.contMDiffAt.comp _ contMDiff_fst.contMDiffAt).comp z
    (hs.comp z hpair)).congr_of_eventuallyEq ?_
  filter_upwards [(hpair.continuousAt.tendsto).eventually hev] with v hv
  have hv' : Real.exp (-(h.localInverse ((1 : Circle), v)).2) •
      ((h.localInverse ((1 : Circle), v)).1.2 : ℂ) = v := congrArg Prod.snd hv
  show direction v = _
  conv_lhs => rw [← hv']
  exact direction_smul (Real.exp_pos _) _

/-- Smooth, `1` for `a ≤ x` and `0` for `x ≤ b`, when `b < a`. -/
private def step (b a x : ℝ) : ℝ :=
  smoothTransition ((x - b) / (a - b))

private theorem contDiff_step (b a : ℝ) : ContDiff ℝ ∞ (step b a) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private theorem step_of_le {b a x : ℝ} (hab : b < a) (hx : x ≤ b) : step b a x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private theorem step_of_ge {b a x : ℝ} (hab : b < a) (hx : a ≤ x) : step b a x = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

private theorem step_nonneg (b a x : ℝ) : 0 ≤ step b a x :=
  smoothTransition.nonneg _

private theorem step_le_one (b a x : ℝ) : step b a x ≤ 1 :=
  smoothTransition.le_one _

private theorem contDiff_step_normSq (b a : ℝ) (c : ℂ) :
    ContDiff ℝ ∞ fun z : ℂ => step b a (Complex.normSq (z - c)) := by
  refine (contDiff_step b a).comp ?_
  simp only [Complex.normSq_eq_norm_sq]
  exact (contDiff_id.sub contDiff_const).norm_sq ℝ

/-! ### The turn around zero -/

/-- `z` deformed to `1` near `1`. -/
private def zeroArg (z : ℂ) : ℂ :=
  z + ((1 - step (1 / 16) (1 / 4) (Complex.normSq (z - 1)) : ℝ) : ℂ) * (1 - z)

private theorem zeroArg_ne_zero {z : ℂ} (h0 : z ≠ 0) : zeroArg z ≠ 0 := fun h => by
  set t := step (1 / 16) (1 / 4) (Complex.normSq (z - 1)) with ht
  have h' : (t : ℂ) * (z - 1) = -1 := by
    simp only [zeroArg, ← ht, Complex.ofReal_sub, Complex.ofReal_one] at h
    linear_combination h
  rcases le_or_gt (1 / 4 : ℝ) (Complex.normSq (z - 1)) with hz | hz
  · rw [ht, step_of_ge (by norm_num) hz, Complex.ofReal_one, one_mul] at h'
    exact h0 (by linear_combination h')
  · have hn := congrArg norm h'
    rw [norm_mul, Complex.norm_real, norm_neg, norm_one, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ t from step_nonneg _ _ _)] at hn
    rw [Complex.normSq_eq_norm_sq] at hz
    nlinarith [norm_nonneg (z - 1), show t ≤ 1 from step_le_one _ _ _]

/-- **The turn around `0`.** -/
def turnZero (z : ℂ) : Circle :=
  direction (zeroArg z)

theorem contMDiffAt_turnZero {z : ℂ} (h0 : z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ turnZero z := by
  refine (contMDiffAt_direction (zeroArg_ne_zero h0)).comp z ?_
  have h : ContDiff ℝ ∞ zeroArg := contDiff_id.add ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.sub (contDiff_step_normSq _ _ _))).mul (contDiff_const.sub contDiff_id))
  exact h.contMDiff.contMDiffAt

/-- Away from `1` it is the direction. -/
theorem turnZero_eq_direction {z : ℂ} (hz : 1 / 2 ≤ ‖z - 1‖) : turnZero z = direction z := by
  rw [turnZero, zeroArg, step_of_ge (by norm_num) ?_, sub_self, Complex.ofReal_zero, zero_mul,
    add_zero]
  rw [Complex.normSq_eq_norm_sq]
  nlinarith

/-- Near `1` it is `1`. -/
theorem turnZero_eq_one {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 4) : turnZero z = 1 := by
  rw [turnZero, zeroArg, step_of_le (by norm_num) ?_, sub_zero, Complex.ofReal_one, one_mul,
    add_sub_cancel, direction_one]
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (z - 1)]

/-! ### The turn around one -/

/-- `1 - z` deformed to `1` near zero and to `-z` far out. -/
private def oneArg (z : ℂ) : ℂ :=
  ((1 - step (9 / 4) 4 (Complex.normSq (z - 0)) : ℝ) : ℂ) -
    ((step (1 / 4) (9 / 16) (Complex.normSq (z - 0)) : ℝ) : ℂ) * z

private theorem oneArg_ne_zero {z : ℂ} (h1 : z ≠ 1) : oneArg z ≠ 0 := fun h => by
  simp only [oneArg, sub_zero] at h
  set s := step (9 / 4) 4 (Complex.normSq z) with hs
  set t := step (1 / 4) (9 / 16) (Complex.normSq z) with ht
  have h' : (t : ℂ) * z = ((1 - s : ℝ) : ℂ) := (sub_eq_zero.1 h).symm
  have hn := congrArg norm h'
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ t from step_nonneg _ _ _),
    abs_of_nonneg (sub_nonneg.2 (show s ≤ 1 from step_le_one _ _ _))] at hn
  have hsq : ‖z‖ ^ 2 = Complex.normSq z := (Complex.normSq_eq_norm_sq z).symm
  rcases le_or_gt (9 / 16 : ℝ) (Complex.normSq z) with hz | hz
  · rw [show t = 1 from step_of_ge (by norm_num) hz] at h' hn
    rcases le_or_gt (Complex.normSq z) (9 / 4 : ℝ) with hz' | hz'
    · rw [show s = 0 from step_of_le (by norm_num) hz'] at h'
      exact h1 (by simpa using h')
    · nlinarith [norm_nonneg z, show 0 ≤ s from step_nonneg _ _ _]
  · rw [show s = 0 from step_of_le (by norm_num) (by linarith)] at hn
    nlinarith [norm_nonneg z, show t ≤ 1 from step_le_one _ _ _]

/-- A half turn away from zero, `0` near zero. -/
private def halfTurn (z : ℂ) : ℝ :=
  π * step (1 / 4) (9 / 16) (Complex.normSq (z - 0))

private theorem exp_halfTurn {z : ℂ} (hz : 9 / 16 ≤ Complex.normSq z) :
    Circle.exp (halfTurn z) = direction (-1) := by
  rw [halfTurn, step_of_ge (by norm_num) (by simpa using hz), mul_one, direction,
    Complex.arg_neg_one]

/-- **The turn around `1`.** -/
def turnOne (z : ℂ) : Circle :=
  direction (oneArg z) * Circle.exp (halfTurn z)

theorem contMDiffAt_turnOne {z : ℂ} (h1 : z ≠ 1) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ turnOne z := by
  refine ((contMDiffAt_direction (oneArg_ne_zero h1)).comp z ?_).mul
    (contMDiff_circleExp.contMDiffAt.comp z
      (contDiff_const.mul (contDiff_step_normSq (1 / 4) (9 / 16) 0)).contMDiff.contMDiffAt)
  have h : ContDiff ℝ ∞ oneArg :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_step_normSq _ _ _))).sub
      ((Complex.ofRealCLM.contDiff.comp (contDiff_step_normSq _ _ _)).mul contDiff_id)
  exact h.contMDiff.contMDiffAt

/-- Near zero it is `1`. -/
theorem turnOne_eq_one {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : turnOne z = 1 := by
  have h : Complex.normSq (z - 0) ≤ 1 / 4 := by
    rw [sub_zero, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  rw [turnOne, halfTurn, oneArg, step_of_le (by norm_num) (h.trans (by norm_num)),
    step_of_le (by norm_num) h, sub_zero, Complex.ofReal_one, Complex.ofReal_zero, zero_mul,
    sub_zero, direction_one, mul_zero, Circle.exp_zero, mul_one]

/-- Near `1` it is the direction of `z - 1`. -/
theorem turnOne_eq_direction {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 4) (hz1 : z ≠ 1) :
    turnOne z = direction (z - 1) := by
  have hl := norm_sub_norm_le (1 : ℂ) z
  have hu := norm_add_le (z - 1) 1
  rw [norm_one, norm_sub_rev] at hl
  rw [sub_add_cancel, norm_one] at hu
  have hsq : 9 / 16 ≤ Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  rw [← neg_sub 1 z, direction_neg (sub_ne_zero.2 hz1.symm), turnOne, exp_halfTurn hsq, mul_comm]
  congr 2
  rw [oneArg, sub_zero, step_of_le (by norm_num) ?_, step_of_ge (by norm_num) ?_,
    sub_zero, Complex.ofReal_one, one_mul]
  · rw [Complex.normSq_eq_norm_sq]
    nlinarith
  · rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]

/-- Far out it is the direction. -/
theorem turnOne_eq_direction_far {z : ℂ} (hz : 2 ≤ ‖z‖) : turnOne z = direction z := by
  have h : 4 ≤ Complex.normSq (z - 0) := by
    rw [sub_zero, Complex.normSq_eq_norm_sq]
    nlinarith
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hz
    linarith
  rw [turnOne, exp_halfTurn (le_trans (by norm_num) (sub_zero z ▸ h)), oneArg,
    step_of_ge (by norm_num) h, step_of_ge (by norm_num) (le_trans (by norm_num) h), sub_self,
    Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_sub, direction_neg hz0, mul_comm,
    ← mul_assoc, ← direction_mul (by norm_num) (by norm_num)]
  simp [direction_one]

end SeibergWitten.TorsionSide.Pants

end
