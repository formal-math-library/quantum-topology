/-
The height function which makes the ribbons of the standard crossing thin.
-/
import Canon.Lemmas.Skein.Bridge.Squeeze
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The height of the thin ribbons

The standard crossing of two upright ribbons consists of the ribbon over the first axis about
the height `hill x` and the ribbon over the second axis about the height `-hill y`, both of
half-width `1 / 4`.  To make the two ribbons thinner, of half-width `w / 4`, without moving
their cores, the heights are changed by `z ↦ w z + (1 - w) H` where `H` equals `hill x` near
the upper ribbon, `-hill y` near the lower ribbon and `0` away from the middle of the picture.
This file contains such a change of heights: it is increasing in the height, with positive
derivative, it keeps the heights between `-3` and `3`, it is the multiplication by `w` about
the cores on the two ribbons, and it is the multiplication by `w` on the whole vertical line
over every point of the plane which is off the two middle strips.

## Main statement

* `Skein.Bridge.exists_thinHeight`
-/

open scoped ContDiff

noncomputable section

namespace Skein.Bridge

/-- A smooth step of the line: `0` on `(-∞, -1/2]` and `1` on `[-1/4, ∞)`. -/
private def step (z : ℝ) : ℝ :=
  Real.smoothTransition (4 * z + 2)

/-- A smooth bump of the line: `1` at `0` and `0` off `(-1/4, 1/4)`. -/
private def bump (y : ℝ) : ℝ :=
  Real.smoothTransition (1 - 16 * (y * y))

private theorem contDiff_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

private theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.mul contDiff_id)))

private theorem step_monotone : Monotone step := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

private theorem step_nonneg (z : ℝ) : 0 ≤ step z :=
  Real.smoothTransition.nonneg _

private theorem step_le_one (z : ℝ) : step z ≤ 1 :=
  Real.smoothTransition.le_one _

private theorem step_of_le {z : ℝ} (h : z ≤ -(1 / 2)) : step z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem step_of_ge {z : ℝ} (h : -(1 / 4) ≤ z) : step z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem bump_nonneg (y : ℝ) : 0 ≤ bump y :=
  Real.smoothTransition.nonneg _

private theorem bump_le_one (y : ℝ) : bump y ≤ 1 :=
  Real.smoothTransition.le_one _

private theorem bump_zero : bump 0 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

private theorem bump_of_le {y : ℝ} (h : 1 / 4 ≤ |y|) : bump y = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : 1 / 16 ≤ y * y := by
    have := abs_mul_abs_self y
    nlinarith [abs_nonneg y]
  linarith

/-- The lift of the heights: `hill x` near the upper ribbon of the standard crossing, `-hill y`
near the lower one, and `0` over the points of the plane off the two middle strips. -/
private def lift (x y z : ℝ) : ℝ :=
  hill x * bump y * step z - hill y * bump x * step (-z)

private theorem lift_monotone (x y : ℝ) : Monotone (lift x y) := fun _ _ h =>
  sub_le_sub
    (mul_le_mul_of_nonneg_left (step_monotone h) (mul_nonneg (hill_nonneg x) (bump_nonneg y)))
    (mul_le_mul_of_nonneg_left (step_monotone (neg_le_neg h))
      (mul_nonneg (hill_nonneg y) (bump_nonneg x)))

private theorem abs_lift_le (x y z : ℝ) : |lift x y z| ≤ 1 := by
  have h1 : 0 ≤ hill x * bump y * step z :=
    mul_nonneg (mul_nonneg (hill_nonneg x) (bump_nonneg y)) (step_nonneg z)
  have h2 : hill x * bump y * step z ≤ 1 :=
    mul_le_one₀ (mul_le_one₀ (hill_le_one x) (bump_nonneg y) (bump_le_one y)) (step_nonneg z)
      (step_le_one z)
  have h3 : 0 ≤ hill y * bump x * step (-z) :=
    mul_nonneg (mul_nonneg (hill_nonneg y) (bump_nonneg x)) (step_nonneg _)
  have h4 : hill y * bump x * step (-z) ≤ 1 :=
    mul_le_one₀ (mul_le_one₀ (hill_le_one y) (bump_nonneg x) (bump_le_one x)) (step_nonneg _)
      (step_le_one _)
  exact abs_le.2 ⟨by unfold lift; linarith, by unfold lift; linarith⟩

/-- Over the first axis, within `1 / 4` of the height `hill x`, the lift is `hill x`. -/
private theorem lift_over (x : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    lift x 0 (hill x + s / 4) = hill x := by
  have hs' := abs_le.1 hs
  have h1 : step (hill x + s / 4) = 1 := step_of_ge (by linarith [hill_nonneg x])
  have h2 : bump x * step (-(hill x + s / 4)) = 0 := by
    rcases le_or_gt (1 / 4) |x| with h | h
    · rw [bump_of_le h, zero_mul]
    · rw [step_of_le (by linarith [three_quarters_le_hill h.le]), mul_zero]
  unfold lift
  rw [h1, bump_zero, hill_zero, one_mul, h2]
  ring

/-- Over the second axis, within `1 / 4` of the height `-hill y`, the lift is `-hill y`. -/
private theorem lift_under (y : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    lift 0 y (-hill y + s / 4) = -hill y := by
  have hs' := abs_le.1 hs
  have h1 : step (-(-hill y + s / 4)) = 1 := step_of_ge (by linarith [hill_nonneg y])
  have h2 : bump y * step (-hill y + s / 4) = 0 := by
    rcases le_or_gt (1 / 4) |y| with h | h
    · rw [bump_of_le h, zero_mul]
    · rw [step_of_le (by linarith [three_quarters_le_hill h.le]), mul_zero]
  unfold lift
  rw [h1, bump_zero, hill_zero, one_mul, h2]
  ring

/-- Over a point of the plane off the two middle strips the lift vanishes. -/
private theorem lift_off {x y : ℝ} (h₁ : 1 ≤ |x| ∨ 1 / 4 ≤ |y|) (h₂ : 1 ≤ |y| ∨ 1 / 4 ≤ |x|)
    (z : ℝ) : lift x y z = 0 := by
  have e1 : hill x * bump y = 0 := by
    rcases h₁ with h | h
    · rw [hill_of_one_le h, zero_mul]
    · rw [bump_of_le h, mul_zero]
  have e2 : hill y * bump x = 0 := by
    rcases h₂ with h | h
    · rw [hill_of_one_le h, zero_mul]
    · rw [bump_of_le h, mul_zero]
  unfold lift
  rw [e1, e2, zero_mul, zero_mul, sub_zero]

/-- **The height of the thin ribbons.**  For `0 < w ≤ 1` there is a smooth function `ζ` of
space, increasing in the height with positive derivative, which keeps the heights between `-3`
and `3`, sends the point at the height `hill x + s / 4` over the point `x` of the first axis to
the height `hill x + w s / 4`, the point at the height `-hill y + s / 4` over the point `y` of
the second axis to the height `-hill y + w s / 4`, and which is the multiplication of the
heights by `w` over the points `(x, y)` of the plane with `1 ≤ |x|` or `1 / 4 ≤ |y|`, and
`1 ≤ |y|` or `1 / 4 ≤ |x|`. -/
theorem exists_thinHeight {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    ∃ ζ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ ζ ∧
      (∀ p, 0 < fderiv ℝ ζ p (EuclideanSpace.single 2 1)) ∧
      (∀ x y, StrictMono fun z => ζ !₂[x, y, z]) ∧
      (∀ p, |p 2| ≤ 3 → |ζ p| ≤ 3) ∧
      (∀ x s, |s| ≤ 1 → ζ !₂[x, 0, hill x + s / 4] = hill x + w * s / 4) ∧
      (∀ y s, |s| ≤ 1 → ζ !₂[0, y, -hill y + s / 4] = -hill y + w * s / 4) ∧
      ∀ x y z, (1 ≤ |x| ∨ 1 / 4 ≤ |y|) → (1 ≤ |y| ∨ 1 / 4 ≤ |x|) → ζ !₂[x, y, z] = w * z := by
  have hw0 : 0 ≤ 1 - w := by linarith
  set ζ : EuclideanSpace ℝ (Fin 3) → ℝ := fun p => w * p 2 + (1 - w) * lift (p 0) (p 1) (p 2)
    with hζ
  have hval : ∀ x y z : ℝ, ζ !₂[x, y, z] = w * z + (1 - w) * lift x y z := fun x y z => rfl
  have hmono : ∀ x y, Monotone fun z => (1 - w) * lift x y z := fun x y z z' h =>
    mul_le_mul_of_nonneg_left (lift_monotone x y h) hw0
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 := by fun_prop
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 := by fun_prop
  have hsm : ContDiff ℝ ∞ ζ :=
    (contDiff_const.mul h2).add (contDiff_const.mul
      ((((contDiff_hill.comp h0).mul (contDiff_bump.comp h1)).mul (contDiff_step.comp h2)).sub
        (((contDiff_hill.comp h1).mul (contDiff_bump.comp h0)).mul (contDiff_step.comp h2.neg))))
  refine ⟨ζ, hsm, fun p => ?_, fun x y => ?_, fun p hp => ?_, fun x s hs => ?_, fun y s hs => ?_,
    fun x y z h₁ h₂ => ?_⟩
  · -- the derivative along the vertical direction
    have hd : DifferentiableAt ℝ ζ p := (hsm.differentiable (by simp)) p
    rw [← hd.lineDeriv_eq_fderiv]
    have hline : (fun t : ℝ => ζ (p + t • EuclideanSpace.single 2 (1 : ℝ))) =
        fun t => w * (p 2 + t) + (1 - w) * lift (p 0) (p 1) (p 2 + t) := by
      funext t
      simp [hζ]
    have hm : DifferentiableAt ℝ (fun t : ℝ => (1 - w) * lift (p 0) (p 1) (p 2 + t)) 0 := by
      have : (fun t : ℝ => (1 - w) * lift (p 0) (p 1) (p 2 + t)) =
          fun t => ζ (p + t • EuclideanSpace.single 2 (1 : ℝ)) - w * (p 2 + t) := by
        funext t
        rw [congrFun hline t]
        ring
      rw [this]
      have hc : Differentiable ℝ fun t : ℝ => p + t • EuclideanSpace.single 2 (1 : ℝ) := by
        fun_prop
      exact (((hsm.differentiable (by simp)).comp hc) 0).sub (by fun_prop)
    have hder : HasDerivAt (fun t : ℝ => w * (p 2 + t) + (1 - w) * lift (p 0) (p 1) (p 2 + t))
        (w * 1 + deriv (fun t : ℝ => (1 - w) * lift (p 0) (p 1) (p 2 + t)) 0) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add (p 2)).const_mul w).add hm.hasDerivAt
    have hnn : 0 ≤ deriv (fun t : ℝ => (1 - w) * lift (p 0) (p 1) (p 2 + t)) 0 :=
      Monotone.deriv_nonneg fun t t' h => hmono (p 0) (p 1) (by linarith)
    change 0 < deriv (fun t : ℝ => ζ (p + t • EuclideanSpace.single 2 (1 : ℝ))) 0
    rw [hline, hder.deriv]
    linarith
  · intro z z' h
    change ζ !₂[x, y, z] < ζ !₂[x, y, z']
    rw [hval, hval]
    have := hmono x y h.le
    nlinarith
  · have hl := abs_le.1 (abs_lift_le (p 0) (p 1) (p 2))
    have hp' := abs_le.1 hp
    refine abs_le.2 ⟨?_, ?_⟩
    · change -3 ≤ w * p 2 + (1 - w) * lift (p 0) (p 1) (p 2)
      nlinarith
    · change w * p 2 + (1 - w) * lift (p 0) (p 1) (p 2) ≤ 3
      nlinarith
  · rw [hval, lift_over x hs]
    ring
  · rw [hval, lift_under y hs]
    ring
  · rw [hval, lift_off h₁ h₂, mul_zero, add_zero]

end Skein.Bridge
