/-
The image of the core of the band under the plumbing immersion is the figure-eight knot.
-/
import Canon.Lemmas.Skein.Punctured.CrossSqueeze
import Canon.Lemmas.Skein.Punctured.LineCrossings
import Canon.Lemmas.Skein.TwicePuncturedDisc.EightHeights
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingPlane

/-!
# The core of the band and the figure-eight knot

The plumbing immersion `Skein.TwicePuncturedDisc.Plumbing.planeMap` of the plane sends the core
line `v = 1/2` of the band, the lift of the curve of slope `(1, 0)` of the punctured torus, to
the figure-eight curve, and the height `Skein.TwicePuncturedDisc.Plumbing.planeHeight` is `1` at
the first passage through the double point and `0` at the second.  Hence the vertical band over
the image of this curve, with the heights of the immersion, threads like the figure-eight
knot `γ`.

## Main results

* `Skein.TwicePuncturedDisc.Plumbing.thread_verticalBand_core`: threading along the image of the
  core of the band.
-/

open scoped Manifold ContDiff
open Real Set Polynomial TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing

open Skein.Punctured

/-- The squeeze of the plane onto the cross is the identity on the core line of the band. -/
theorem squeeze_core (s : ℝ) : squeeze (5 / 76) (s, 1 / 2) = (s, 1 / 2) := by
  refine squeeze_eq_self (by norm_num) (by norm_num) (mem_cross_iff_exists.2 (Or.inr ⟨0, ?_⟩))
  norm_num

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- **The image of the core of the band is the figure-eight knot.**  Threading a polynomial
along the vertical band over the image of the core line of the band under the plumbing
immersion, at the heights of the immersion shifted by the midpoint of `level (m - r)` and
`level (m + r)` and with half the distance of these two numbers as half-height, gives the same
element of the skein module as threading it along the figure-eight knot `γ`. -/
theorem thread_verticalBand_core (m : ℝ) {r : ℝ} (hr : 0 < r) (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        (fun _ => verticalBand
          (fun s => toDisc ((planeMap ∘ squeeze (5 / 76)) (slopeLoop (1, 0) s)))
          (fun s => (planeHeight ∘ squeeze (5 / 76)) (slopeLoop (1, 0) s) +
            (level (m + r) + level (m - r)) / 2)
          ((level (m + r) - level (m - r)) / 2)) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p) fun _ => eightLoop := by
  have e1 : (fun s => toDisc ((planeMap ∘ squeeze (5 / 76)) (slopeLoop (1, 0) s))) =
      eightCurve := by
    funext s
    rw [Function.comp_apply, slopeLoop_one_zero, squeeze_core, planeMap_core]
    rfl
  have e2 : (fun s => (planeHeight ∘ squeeze (5 / 76)) (slopeLoop (1, 0) s) +
      (level (m + r) + level (m - r)) / 2) =
      fun s => lift (2 * π * s) + (level (m + r) + level (m - r)) / 2 := by
    funext s
    rw [Function.comp_apply, slopeLoop_one_zero, squeeze_core, planeHeight_core]
  rw [e1, e2]
  have h1 := abs_lt.1 (abs_level_lt (m + r))
  have h2 := abs_lt.1 (abs_level_lt (m - r))
  refine thread_verticalBand_eightCurve A ?_ (fun s => ?_)
    (half_pos (sub_pos.2 (strictMono_level (by linarith)))) (fun t t' ht ht' => ?_) p
  · exact (contDiff_lift.comp (contDiff_const.mul contDiff_id)).add contDiff_const
  · simp only [mul_add, mul_one, lift_add_two_pi]
  · rw [lift_of_le_cos (by rw [ht]; norm_num), lift_of_cos_le (by rw [ht']; norm_num)]
    linarith

end Skein.TwicePuncturedDisc.Plumbing
