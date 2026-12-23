/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TangleSkeleton.Ends

/-!
# The velocity along the circles of a tangle

A circle of a tangle `T` is run through by `t ↦ T.circ i (Circle.exp t)`. Starting from a point
`z = Circle.exp θ` of the circle instead, the curve `t ↦ T.circ i (z * Circle.exp t)` has at
`t = 0` the velocity of the first curve at `θ`. The file also computes this velocity for the
circle of the bead on a wire, `FramedTangle.beadOnWire`.

## Main statements

* `Tangle.deriv_circ_mul_exp`: the velocity at a point of a circle, started from that point.
* `FramedTangle.hasDerivAt_beadOnWire_circ`: the velocity of the bead at the point `z` is
  `(- Im z / 2, 2 Re z / 5, 3 Re z / 10)`.
-/

open Set
open scoped ContDiff

namespace Tangle

variable {X : TangleSkeleton}

/-- The velocity of a circle of a tangle at the point `Circle.exp θ`, for the parameter that
starts at this point, is the velocity of `t ↦ T.circ i (Circle.exp t)` at `θ`. -/
theorem deriv_circ_mul_exp (T : Tangle X) (i : Fin X.circles) (θ : ℝ) :
    deriv (fun t : ℝ => T.circ i (Circle.exp θ * Circle.exp t)) 0 =
      deriv (fun t : ℝ => T.circ i (Circle.exp t)) θ := by
  have h : (fun t : ℝ => T.circ i (Circle.exp θ * Circle.exp t)) =
      fun t => (fun u : ℝ => T.circ i (Circle.exp u)) (θ + t) := by
    funext t
    rw [← Circle.exp_add]
  have h' := deriv_comp_const_add (fun u : ℝ => T.circ i (Circle.exp u)) θ 0
  rw [add_zero] at h'
  rw [h]
  exact h'

/-- The velocity at a point of a circle of a tangle, for the parameter that starts at this
point, does not vanish. -/
theorem deriv_circ_mul_exp_ne_zero (T : Tangle X) (i : Fin X.circles) (z : Circle) :
    deriv (fun t : ℝ => T.circ i (z * Circle.exp t)) 0 ≠ 0 := by
  obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, Circle.exp θ = z := ⟨Complex.arg z, Circle.exp_arg z⟩
  rw [deriv_circ_mul_exp]
  exact T.circ_deriv_ne_zero i θ

end Tangle

namespace FramedTangle

/-- The circle of the bead on a wire, run through from its point `z`. -/
theorem beadOnWire_circ_mul_exp (i : Fin 1) (z : Circle) (t : ℝ) :
    beadOnWire.circ i (z * Circle.exp t) =
      !₂[1 + ((z : ℂ).re * Real.cos t - (z : ℂ).im * Real.sin t) / 2,
        2 * ((z : ℂ).re * Real.sin t + (z : ℂ).im * Real.cos t) / 5,
        1 / 2 + 3 * ((z : ℂ).re * Real.sin t + (z : ℂ).im * Real.cos t) / 10] := by
  have hre : ((z * Circle.exp t : Circle) : ℂ).re =
      (z : ℂ).re * Real.cos t - (z : ℂ).im * Real.sin t := by
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have him : ((z * Circle.exp t : Circle) : ℂ).im =
      (z : ℂ).re * Real.sin t + (z : ℂ).im * Real.cos t := by
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  show !₂[1 + ((z * Circle.exp t : Circle) : ℂ).re / 2,
      2 * ((z * Circle.exp t : Circle) : ℂ).im / 5,
      1 / 2 + 3 * ((z * Circle.exp t : Circle) : ℂ).im / 10] = _
  rw [hre, him]

/-- The velocity of the circle of the bead on a wire at its point `z`, for the parameter
`t ↦ z e^{it}`, is `(- Im z / 2, 2 Re z / 5, 3 Re z / 10)`. -/
theorem hasDerivAt_beadOnWire_circ (i : Fin 1) (z : Circle) :
    HasDerivAt (fun t : ℝ => beadOnWire.circ i (z * Circle.exp t))
      !₂[-(z : ℂ).im / 2, 2 * (z : ℂ).re / 5, 3 * (z : ℂ).re / 10] 0 := by
  have hre : HasDerivAt (fun t : ℝ => (z : ℂ).re * Real.cos t - (z : ℂ).im * Real.sin t)
      (-(z : ℂ).im) 0 := by
    have h := ((Real.hasDerivAt_cos 0).const_mul (z : ℂ).re).fun_sub
      ((Real.hasDerivAt_sin 0).const_mul (z : ℂ).im)
    simpa using h
  have him : HasDerivAt (fun t : ℝ => (z : ℂ).re * Real.sin t + (z : ℂ).im * Real.cos t)
      (z : ℂ).re 0 := by
    have h := ((Real.hasDerivAt_sin 0).const_mul (z : ℂ).re).fun_add
      ((Real.hasDerivAt_cos 0).const_mul (z : ℂ).im)
    simpa using h
  rw [show (fun t : ℝ => beadOnWire.circ i (z * Circle.exp t)) = fun t =>
    !₂[1 + ((z : ℂ).re * Real.cos t - (z : ℂ).im * Real.sin t) / 2,
      2 * ((z : ℂ).re * Real.sin t + (z : ℂ).im * Real.cos t) / 5,
      1 / 2 + 3 * ((z : ℂ).re * Real.sin t + (z : ℂ).im * Real.cos t) / 10] from
    funext (beadOnWire_circ_mul_exp i z)]
  exact EuclideanSurface.hasDerivAt_vec3 ((hre.div_const 2).const_add 1)
    ((him.const_mul 2).div_const 5) (((him.const_mul 3).div_const 10).const_add (1 / 2))

/-- The velocity of the wire of the bead on a wire is `(0, 0, 1)`. -/
theorem deriv_beadOnWire_arc (j : Fin 1) (s : ℝ) : deriv (beadOnWire.arc j) s = !₂[0, 0, 1] :=
  (EuclideanSurface.hasDerivAt_vec3 (hasDerivAt_const s (1 : ℝ)) (hasDerivAt_const s (0 : ℝ))
    (hasDerivAt_id' s)).deriv

end FramedTangle
