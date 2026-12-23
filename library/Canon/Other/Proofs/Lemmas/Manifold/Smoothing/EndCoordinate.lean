import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Shell

/-!
# Coordinates at the ends of the round wall

The two parts of the round cylinder of radius three halves at distance more than two and less
than eleven fifths from the middle are punctured planes, the origin being at the far rim.

## Main definitions

* `Canon.Smoothing.endPoint`, `Canon.Smoothing.endCoord`: the coordinate and its inverse;
* `Canon.Smoothing.endRadius`: the modulus as a function of the first coordinate.

## Main results

* `Canon.Smoothing.endCoord_endPoint`, `Canon.Smoothing.endPoint_endCoord`.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The sign of an end. -/
def endSign (b : Bool) : ℝ := bif b then 1 else -1

/-- The modulus at a distance `t` from the middle. -/
def endRadius (t : ℝ) : ℝ := 1 / (5 * (t - 2)) - 1

/-- The point of an end with a given coordinate. -/
def endPoint (b : Bool) (z : ℂ) : E3 :=
  !₂[endSign b * (2 + 1 / (5 * (1 + ‖z‖))), 3 / 2 / ‖z‖ * z.re, 3 / 2 / ‖z‖ * z.im]

/-- The coordinate of a point of an end. -/
def endCoord (b : Bool) (x : E3) : ℂ :=
  (endRadius (endSign b * x 0) * (2 / 3)) • (⟨x 1, x 2⟩ : ℂ)

theorem endSign_mul_self (b : Bool) : endSign b * endSign b = 1 := by
  cases b <;> simp [endSign]

theorem endPoint_apply_zero (b : Bool) (z : ℂ) :
    endSign b * endPoint b z 0 = 2 + 1 / (5 * (1 + ‖z‖)) := by
  simp [endPoint, ← mul_assoc, endSign_mul_self]

theorem endRadius_two_add {u : ℝ} (hu : 0 ≤ u) : endRadius (2 + 1 / (5 * (1 + u))) = u := by
  rw [endRadius, add_sub_cancel_left]
  field_simp
  ring

theorem two_add_endRadius {t : ℝ} (ht : 2 < t) : 2 + 1 / (5 * (1 + endRadius t)) = t := by
  rw [endRadius, add_sub_cancel]
  field_simp
  ring

theorem endRadius_pos {t : ℝ} (h2 : 2 < t) (ht : t < 11 / 5) : 0 < endRadius t := by
  rw [endRadius, sub_pos, one_lt_div (by linarith)]
  linarith

theorem endRadius_le_iff {t c : ℝ} (h2 : 2 < t) (hc : 0 ≤ c) :
    endRadius t ≤ c ↔ 2 + 1 / (5 * (1 + c)) ≤ t := by
  have h : 0 < 5 * (1 + c) := by positivity
  rw [endRadius, sub_le_iff_le_add, div_le_iff₀ (by linarith), add_comm (2 : ℝ),
    ← le_sub_iff_add_le, div_le_iff₀ h]
  constructor <;> intro <;> linarith

theorem endSign_mul_apply_mem (b : Bool) {z : ℂ} (hz : z ≠ 0) :
    endSign b * endPoint b z 0 ∈ Ioo 2 (11 / 5) := by
  rw [endPoint_apply_zero]
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  refine ⟨by linarith [show 0 < 1 / (5 * (1 + ‖z‖)) by positivity], ?_⟩
  have : 1 / (5 * (1 + ‖z‖)) < 1 / 5 := by gcongr; linarith
  linarith

theorem abs_endPoint_apply_zero (b : Bool) {z : ℂ} (hz : z ≠ 0) :
    2 < |endPoint b z 0| ∧ |endPoint b z 0| < 11 / 5 := by
  obtain ⟨h1, h2⟩ := endSign_mul_apply_mem b hz
  have he : |endPoint b z 0| = endSign b * endPoint b z 0 := by
    rw [← abs_of_pos (lt_trans two_pos h1), abs_mul]
    cases b <;> simp [endSign]
  exact he ▸ ⟨h1, h2⟩

theorem cylinderRadius_endPoint (b : Bool) {z : ℂ} (hz : z ≠ 0) :
    cylinderRadius (endPoint b z) = 3 / 2 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [cylinderRadius_eq_norm, show (⟨endPoint b z 1, endPoint b z 2⟩ : ℂ) = (3 / 2 / ‖z‖) • z by
    apply Complex.ext <;> simp [endPoint], norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ hn.ne']

theorem endPoint_mem (b : Bool) {z : ℂ} (hz : z ≠ 0) : endPoint b z ∈ shellCylinder := by
  show 1 < cylinderRadius _ ∧ cylinderRadius _ < 2
  rw [cylinderRadius_endPoint b hz]
  norm_num

theorem shellAngle_endPoint (b : Bool) {z : ℂ} (hz : z ≠ 0) :
    shellAngle (endPoint b z) = Circle.exp (Complex.arg z) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [shellAngle, show (⟨endPoint b z 1, endPoint b z 2⟩ : ℂ) = ((3 / 2 / ‖z‖ : ℝ) : ℂ) * z by
    apply Complex.ext <;> simp [endPoint], Complex.arg_real_mul _ (by positivity)]

theorem endCoord_endPoint (b : Bool) {z : ℂ} (hz : z ≠ 0) : endCoord b (endPoint b z) = z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [endCoord, endPoint_apply_zero, endRadius_two_add hn.le]
  apply Complex.ext <;> simp [endPoint] <;> field_simp

theorem norm_endCoord (b : Bool) {x : E3} (hx : cylinderRadius x = 3 / 2)
    (h : endSign b * x 0 ∈ Ioo 2 (11 / 5)) :
    ‖endCoord b x‖ = endRadius (endSign b * x 0) := by
  rw [endCoord, norm_smul, ← cylinderRadius_eq_norm, hx,
    Real.norm_of_nonneg (by have := endRadius_pos h.1 h.2; positivity)]
  ring

theorem endPoint_endCoord (b : Bool) {x : E3} (hx : cylinderRadius x = 3 / 2)
    (h : endSign b * x 0 ∈ Ioo 2 (11 / 5)) : endPoint b (endCoord b x) = x := by
  have hc := endRadius_pos h.1 h.2
  ext i
  simp only [endPoint, norm_endCoord b hx h, two_add_endRadius h.1]
  fin_cases i
  · simp [← mul_assoc, endSign_mul_self]
  all_goals simp [endCoord]; field_simp

theorem endCoord_ne_zero (b : Bool) {x : E3} (hx : cylinderRadius x = 3 / 2)
    (h : endSign b * x 0 ∈ Ioo 2 (11 / 5)) : endCoord b x ≠ 0 :=
  norm_pos_iff.1 ((norm_endCoord b hx h).symm ▸ endRadius_pos h.1 h.2)

theorem contDiffAt_endPoint (b : Bool) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (endPoint b) z := by
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ hz
  have hn0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have h0 : 5 * (1 + ‖z‖) ≠ 0 := by positivity
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i <;> simp [endPoint]
  · exact contDiffAt_const.mul (contDiffAt_const.add
      ((contDiffAt_const.mul (contDiffAt_const.add hn)).inv h0 |>.congr_of_eventuallyEq
        (.of_forall fun w => by simp)))
  · exact (contDiffAt_const.div hn hn0).mul Complex.reCLM.contDiff.contDiffAt
  · exact (contDiffAt_const.div hn hn0).mul Complex.imCLM.contDiff.contDiffAt

theorem contDiffAt_endCoord (b : Bool) {x : E3} (h : 2 < endSign b * x 0) :
    ContDiffAt ℝ ∞ (endCoord b) x := by
  have hr : ContDiffAt ℝ ∞ (fun y : E3 => endRadius (endSign b * y 0)) x :=
    (ContDiffAt.div contDiffAt_const (by fun_prop) (by nlinarith)).sub contDiffAt_const
  exact (hr.mul contDiffAt_const).smul
    (Complex.equivRealProdCLM.symm.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ fun y : E3 => (y 1, y 2))).contDiffAt

end Canon.Smoothing
