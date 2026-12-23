import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Turning the legs of a block upwards

A shear after a turn by an eighth carries the four legs along the axes of the plane to four tubes
that all rise in the second coordinate, in the order south, west, north, east from left to right.
It keeps the third coordinate, so it keeps what lies over what.

## Main definitions

* `Canon.ChainMail.axisPoint`: a point of a straight leg by its three coordinates;
* `Canon.ChainMail.upturn`: the diffeomorphism of space.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace Canon.ChainMail

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The directions of the axes of the four legs: south, west, north, east. -/
def axisDirection : Fin 4 → ℝ × ℝ := ![(0, -1), (-1, 0), (0, 1), (1, 0)]

/-- The point at the distance `s` along the axis of a leg, `u` to the right of it and `v` up. -/
def axisPoint (k : Fin 4) (s u v : ℝ) : E3 :=
  !₂[s * (axisDirection k).1 + u * (axisDirection k).2,
    s * (axisDirection k).2 - u * (axisDirection k).1, v]

/-- A smooth function that is the absolute value outside `(-1/2, 1/2)`. -/
def smoothAbs (x : ℝ) : ℝ := x * (2 * smoothTransition (x + 1 / 2) - 1)

theorem smoothAbs_eq_abs {x : ℝ} (h : 1 / 2 ≤ |x|) : smoothAbs x = |x| := by
  rcases le_abs.1 h with h | h
  · rw [smoothAbs, smoothTransition.one_of_one_le (by linarith), abs_of_nonneg (by linarith)]
    ring
  · rw [smoothAbs, smoothTransition.zero_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring

theorem contDiff_smoothAbs : ContDiff ℝ ∞ smoothAbs := by
  unfold smoothAbs
  fun_prop

theorem abs_smoothAbs_le (x : ℝ) : |smoothAbs x| ≤ |x| := by
  rw [smoothAbs, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
    linarith [smoothTransition.nonneg (x + 1 / 2), smoothTransition.le_one (x + 1 / 2)]

/-- The turn by an eighth (doubling areas) followed by the shear that raises both sides. -/
def upturn (q : E3) : E3 :=
  !₂[q 0 + q 1, q 1 - q 0 + 3 * smoothAbs (q 0 + q 1), q 2]

/-- The inverse of `upturn`. -/
def upturnSymm (p : E3) : E3 :=
  !₂[(p 0 - (p 1 - 3 * smoothAbs (p 0))) / 2, (p 0 + (p 1 - 3 * smoothAbs (p 0))) / 2, p 2]

theorem upturnSymm_upturn (q : E3) : upturnSymm (upturn q) = q := by
  ext i
  fin_cases i <;> simp [upturn, upturnSymm] <;> ring

theorem upturn_upturnSymm (p : E3) : upturn (upturnSymm p) = p := by
  have h : (p 0 - (p 1 - 3 * smoothAbs (p 0))) / 2 + (p 0 + (p 1 - 3 * smoothAbs (p 0))) / 2 =
      p 0 := by ring
  ext i
  fin_cases i
  · simp [upturn, upturnSymm, h]
  · simp [upturn, upturnSymm, h]
    ring
  · simp [upturn, upturnSymm]

theorem contDiff_upturn : ContDiff ℝ ∞ upturn := by
  refine contDiff_euclidean.2 fun i => ?_
  have := contDiff_smoothAbs
  fin_cases i <;> simp [upturn] <;> fun_prop

theorem contDiff_upturnSymm : ContDiff ℝ ∞ upturnSymm := by
  refine contDiff_euclidean.2 fun i => ?_
  have := contDiff_smoothAbs
  fin_cases i <;> simp [upturnSymm] <;> fun_prop

theorem upturn_injective : Function.Injective upturn :=
  Function.LeftInverse.injective upturnSymm_upturn

/-- The slopes of the four legs turned upwards. -/
def legSlope : Fin 4 → ℝ := ![-1 / 2, -1 / 4, 1 / 4, 1 / 2]

/-- The horizontal width of the four legs turned upwards. -/
def legWidth : Fin 4 → ℝ := ![1, 1 / 2, 1 / 2, 1]

/-- The height to which a point of a straight leg is turned. -/
def legHeight : Fin 4 → ℝ → ℝ → ℝ :=
  ![fun s u => 2 * s + 4 * u, fun s u => 4 * s - 2 * u, fun s u => 4 * s + 2 * u,
    fun s u => 2 * s - 4 * u]

/-- Far enough out a straight leg becomes a leg with horizontal sections. -/
theorem upturn_axisPoint (k : Fin 4) {s u : ℝ} (h : 1 / 2 + |u| ≤ s) (v : ℝ) :
    upturn (axisPoint k s u v) =
      !₂[legSlope k * legHeight k s u + legWidth k * u, legHeight k s u, v] := by
  have hu := abs_le.1 (le_refl |u|)
  have key : ∀ x, 1 / 2 ≤ x → smoothAbs x = x ∧ smoothAbs (-x) = x := fun x hx => by
    have e : |x| = x := abs_of_nonneg (by linarith)
    exact ⟨by rw [smoothAbs_eq_abs (by rwa [e]), e],
      by rw [smoothAbs_eq_abs (by rwa [abs_neg, e]), abs_neg, e]⟩
  have h₁ := key (s + u) (by linarith)
  have h₂ := key (s - u) (by linarith)
  have e₀ : -u + -s = -(s + u) := by ring
  have e₁ : -s + u = -(s - u) := by ring
  ext i
  fin_cases k <;> fin_cases i <;>
    simp [upturn, axisPoint, axisDirection, legSlope, legWidth, legHeight] <;>
    first
      | ring1
      | (rw [e₀, h₁.2]; ring)
      | (rw [e₁, h₂.2]; ring)
      | (rw [add_comm u s, h₁.1]; ring)
      | (rw [show s + -u = s - u by ring, h₂.1]; ring)

end Canon.ChainMail

end
