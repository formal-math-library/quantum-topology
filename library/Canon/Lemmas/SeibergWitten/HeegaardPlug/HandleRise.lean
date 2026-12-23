/-
Functions that increase along a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedFields

/-!
# Functions that increase along a handle

On the way from the field of a plug to an aligned field we need one function that increases along
the linear zero, along the handle, and along the bent lines in its neck.

## Main definition

* `SeibergWitten.HeegaardPlug.Handle.IsRise`: these functions.
-/

open Complex Manifold Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w d : ℝ}

/-- The function `h` increases along the handle, along a linear zero, and along all lines of the
shell that lead away from the axis, or to the plane `p 2 = 0`. With the differential of `e`
subtracted, the one-form of the handle is zero on the field near its zero. Off this ball, and in the
shell, the values of the one-forms of the handle and of the linear zero are at most `C` times the
speed of `h`. -/
structure Handle.IsRise (H : Handle w d) (l C₀ : ℝ) (h e : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r C : ℝ) : Prop where
  contDiff_rise : ContDiff ℝ ∞ h
  contDiff_gauge : ContDiff ℝ ∞ e
  rise_zero : h 0 = 0
  abs_rise_le (p : EuclideanSpace ℝ (Fin 3)) : |h p| ≤ 1
  rise_pos (p : EuclideanSpace ℝ (Fin 3)) (hp : p ≠ 0) :
    0 < fderiv ℝ h p (H.vector (H.field p) p) ∧ 0 < fderiv ℝ h p !₂[p 0, p 1, -2 * p 2]
  gauge_eq_zero (p : EuclideanSpace ℝ (Fin 3)) (hp : H.core ≤ ‖p‖) : e p = 0
  form_sub_eq (p : EuclideanSpace ℝ (Fin 3)) (hp : ‖p‖ ≤ r) (y : EuclideanSpace ℝ (Fin 3)) :
    H.form p (fun _ => y) - fderiv ℝ e p y = -(p 2 * (H.field p 0 * y 1 - H.field p 1 * y 0))
  abs_form_sub_le (p : EuclideanSpace ℝ (Fin 3)) (hp : r ≤ ‖p‖) (hp' : ‖p‖ ≤ H.core)
    (y : EuclideanSpace ℝ (Fin 3)) (hy : y = H.vector (H.field p) p ∨ y = !₂[p 0, p 1, -2 * p 2]) :
    |H.form p (fun _ => y) - fderiv ℝ e p y| + |p 2 * (p 0 * y 1 - p 1 * y 0)| ≤ C * fderiv ℝ h p y
  shell_le (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ H.shell l C₀) (y : EuclideanSpace ℝ (Fin 3))
    (hy : H.IsOutward l C₀ p y) :
    0 < fderiv ℝ h p y ∧ C₀ * ‖y‖ + |p 2 * (p 0 * y 1 - p 1 * y 0)| ≤ C * fderiv ℝ h p y

end SeibergWitten.HeegaardPlug
