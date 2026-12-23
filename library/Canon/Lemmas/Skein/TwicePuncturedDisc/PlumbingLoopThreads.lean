/-
Threading along the images of the two loops of the plumbing: the loops around the two holes.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingLoopStar
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingRay
import Canon.Lemmas.Skein.TwicePuncturedDisc.PolarLoop

/-!
# The images of the two loops of the plumbing

The plumbing immersion `Skein.TwicePuncturedDisc.Plumbing.planeMap` of the plane sends the lift
`Skein.TwicePuncturedDisc.Plumbing.loopY` of the curve of slope `(0, 1)` of the punctured torus to
a closed curve around the second hole of the twice-punctured disc, and the lift
`Skein.TwicePuncturedDisc.Plumbing.loopX` of the curve of slope `(1, 1)` to the mirror image of
this curve, which runs around the first hole.  The first image is star-shaped about the centre
`(2, 0)` of the second hole, so the vertical bands over the two images thread like the loops
`x₂` and `x₁` around the holes.

## Main results

* `Skein.TwicePuncturedDisc.Plumbing.thread_verticalBand_planeMap_of_star`: threading along the
  image of a closed curve of the plumbing which is star-shaped about the centre of a hole.
* `Skein.TwicePuncturedDisc.Plumbing.thread_verticalBand_loopY`,
  `Skein.TwicePuncturedDisc.Plumbing.thread_verticalBand_loopX`: threading along the images of
  the two lifts.
* `Skein.TwicePuncturedDisc.Plumbing.height_loopY_lt_height_loopX`: the band over the image of
  the first lift lies below the band over the image of the second.
-/

open scoped Manifold ContDiff
open Real Set Polynomial TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing

open Skein.Punctured

/-- A point of the plane is the point of its two coordinates. -/
theorem planeMap_eq_mk (q : ℝ × ℝ) : planeMap q = !₂[planeMap q 0, planeMap q 1] := rfl

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- **Threading along a star-shaped image.**  Let `c` be a smooth curve in the union of the band
and the strip whose image under the map of the plane is a closed curve of period `1`, and let
`(a, 0)` with `a = ±2` be the centre of one of the two holes.  Suppose that the image has positive
angular velocity about `(a, 0)`, that one ray from `(a, 0)` meets it once in a period, and that
each of its points is at distance at most `3` from `(a, 0)` or has a direction `(c, s)` from
`(a, 0)` with `16 s² > 1`.  Then threading a polynomial along a vertical band over the image is
threading it along the loop around the hole. -/
theorem thread_verticalBand_planeMap_of_star {a : ℝ} (ha : a = 2 ∨ a = -2) {c : ℝ → ℝ × ℝ}
    {h : ℝ → ℝ} {r t₀ : ℝ} (hc : ContDiff ℝ ∞ c) (hmem : ∀ s, c s ∈ band ∪ strip)
    (hper : ∀ s, planeMap (c (s + 1)) = planeMap (c s)) (hh : ContDiff ℝ ∞ h)
    (hhp : Function.Periodic h 1) (hr : 0 < r)
    (hstar : ∀ t, 0 < (planeMap (c t) 0 - a) * deriv (fun s => planeMap (c s) 1) t -
      planeMap (c t) 1 * deriv (fun s => planeMap (c s) 0) t)
    (hray : ∀ t, (planeMap (c t) 0 - a) * planeMap (c t₀) 1 =
        planeMap (c t) 1 * (planeMap (c t₀) 0 - a) →
      0 < (planeMap (c t) 0 - a) * (planeMap (c t₀) 0 - a) +
        planeMap (c t) 1 * planeMap (c t₀) 1 → ∃ k : ℤ, t = t₀ + k)
    (hfar : ∀ t, (planeMap (c t) 0 - a) ^ 2 + planeMap (c t) 1 ^ 2 ≤ 9 ∨
      (planeMap (c t) 0 - a) ^ 2 + planeMap (c t) 1 ^ 2 < 16 * planeMap (c t) 1 ^ 2)
    (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        (fun _ => verticalBand (fun s => toDisc (planeMap (c s))) h r) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        fun _ => verticalBand
          (fun t => toDisc !₂[a + 5 / 4 * cos (angle t), 5 / 4 * sin (angle t)])
            (fun _ => 0) (1 / 4) := by
  have hsm : ContDiff ℝ ∞ fun s => planeMap (c s) :=
    contDiff_iff_contDiffAt.2 fun s => (contDiffAt_planeMap (hmem s)).comp s hc.contDiffAt
  exact thread_verticalBand_eq_thread_circle A ha (x := fun s => planeMap (c s) 0)
    (y := fun s => planeMap (c s) 1) (contDiff_euclidean.1 hsm 0) (contDiff_euclidean.1 hsm 1) hh
    (fun s => by simp only [hper s]) (fun s => by simp only [hper s]) hhp hr
    (fun t => planeMap_mem_interior (hmem t)) hstar hray hfar p

/-! ### The image of the first lift -/

/-- **The image of the lift of the curve of slope `(0, 1)` is the loop around the second hole.**
Threading a polynomial along the vertical band over the image of the first lift under the
plumbing immersion, at the heights of the immersion shifted by the midpoint of `level (m - r)`
and `level (m + r)` and with half the distance of these two numbers as half-height, is threading
it along the loop `x₂`: the image is star-shaped about the centre `(2, 0)` of the second hole. -/
theorem thread_verticalBand_loopY (m : ℝ) {r : ℝ} (hr : 0 < r) (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        (fun _ => verticalBand
          (fun s => toDisc ((planeMap ∘ squeeze (5 / 76)) (loopY s)))
          (fun s => (planeHeight ∘ squeeze (5 / 76)) (loopY s) +
            (level (m + r) + level (m - r)) / 2)
          ((level (m + r) - level (m - r)) / 2)) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p) fun _ => secondLoop := by
  have e1 : (fun s => toDisc ((planeMap ∘ squeeze (5 / 76)) (loopY s))) =
      fun s => toDisc (planeMap (loopY s)) := by
    funext s
    rw [Function.comp_apply, squeeze_loopY]
  have e2 : (fun s => (planeHeight ∘ squeeze (5 / 76)) (loopY s) +
      (level (m + r) + level (m - r)) / 2) = fun _ => (level (m + r) + level (m - r)) / 2 := by
    funext s
    rw [Function.comp_apply, squeeze_loopY, planeHeight_loopY, zero_add]
  obtain ⟨t₀, hray⟩ := exists_ray_loopY
  rw [e1, e2]
  exact thread_verticalBand_planeMap_of_star A (Or.inl rfl) contDiff_loopY loopY_mem
    planeMap_loopY_add_one contDiff_const (fun _ => rfl)
    (half_pos (sub_pos.2 (strictMono_level (by linarith)))) star_loopY hray far_loopY p

/-! ### The image of the second lift -/

/-- The first coordinate of the image of the second lift. -/
theorem planeMap_loopX_zero (s : ℝ) : planeMap (loopX s) 0 = -planeMap (loopY (-s)) 0 := by
  rw [planeMap_loopX]
  rfl

/-- The second coordinate of the image of the second lift. -/
theorem planeMap_loopX_one (s : ℝ) : planeMap (loopX s) 1 = planeMap (loopY (-s)) 1 := by
  rw [planeMap_loopX]
  rfl

/-- **The image of the lift of the curve of slope `(1, 1)` is the loop around the first hole.**
Threading a polynomial along the vertical band over the image of the second lift under the
plumbing immersion, at the heights of the immersion shifted by the midpoint of `level (m - r)`
and `level (m + r)` and with half the distance of these two numbers as half-height, is threading
it along the loop `x₁`: the image of the second lift is the mirror image of that of the first,
hence star-shaped about the centre `(-2, 0)` of the first hole. -/
theorem thread_verticalBand_loopX (m : ℝ) {r : ℝ} (hr : 0 < r) (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        (fun _ => verticalBand
          (fun s => toDisc ((planeMap ∘ squeeze (5 / 76)) (loopX s)))
          (fun s => (planeHeight ∘ squeeze (5 / 76)) (loopX s) +
            (level (m + r) + level (m - r)) / 2)
          ((level (m + r) - level (m - r)) / 2)) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p) fun _ => firstLoop := by
  obtain ⟨t₀, hray⟩ := exists_ray_loopY
  have e1 : (fun s => toDisc ((planeMap ∘ squeeze (5 / 76)) (loopX s))) =
      fun s => toDisc (planeMap (loopX s)) := by
    funext s
    rw [Function.comp_apply, squeeze_loopX]
  have e2 : (fun s => (planeHeight ∘ squeeze (5 / 76)) (loopX s) +
      (level (m + r) + level (m - r)) / 2) =
      fun s => planeHeight (loopX s) + (level (m + r) + level (m - r)) / 2 := by
    funext s
    rw [Function.comp_apply, squeeze_loopX]
  have hx : (fun s => planeMap (loopX s) 0) = fun s => -planeMap (loopY (-s)) 0 :=
    funext planeMap_loopX_zero
  have hy : (fun s => planeMap (loopX s) 1) = fun s => planeMap (loopY (-s)) 1 :=
    funext planeMap_loopX_one
  have hdx : ∀ t, deriv (fun s => planeMap (loopX s) 0) t =
      deriv (fun s => planeMap (loopY s) 0) (-t) := by
    intro t
    rw [hx, deriv.fun_neg, deriv_comp_neg (fun s => planeMap (loopY s) 0), neg_neg]
  have hdy : ∀ t, deriv (fun s => planeMap (loopX s) 1) t =
      -deriv (fun s => planeMap (loopY s) 1) (-t) := by
    intro t
    rw [hy, deriv_comp_neg (fun s => planeMap (loopY s) 1)]
  rw [e1, e2]
  refine thread_verticalBand_planeMap_of_star A (Or.inr rfl) (t₀ := -t₀) contDiff_loopX loopX_mem
    planeMap_loopX_add_one (contDiff_planeHeight_loopX.add contDiff_const)
    (fun s => by simp only [planeHeight_loopX_add_one])
    (half_pos (sub_pos.2 (strictMono_level (by linarith)))) (fun t => ?_) (fun t h1 h2 => ?_)
    (fun t => ?_) p
  · rw [planeMap_loopX_zero, planeMap_loopX_one, hdx, hdy]
    linarith [star_loopY (-t)]
  · rw [planeMap_loopX_zero, planeMap_loopX_one, planeMap_loopX_zero, planeMap_loopX_one,
      neg_neg] at h1 h2
    obtain ⟨k, hk⟩ := hray (-t) (by linarith) (by linarith)
    refine ⟨-k, ?_⟩
    push_cast
    linarith
  · rw [planeMap_loopX_zero, planeMap_loopX_one]
    have e : (-planeMap (loopY (-t)) 0 - -2) ^ 2 = (planeMap (loopY (-t)) 0 - 2) ^ 2 := by ring
    rw [e]
    exact far_loopY (-t)

/-! ### The two bands -/

/-- **The band over the image of the first lift lies below the band over the image of the
second.**  The height of the immersion vanishes along the first lift and is nonnegative along the
second, so the levels `mY + rY < mX - rX` keep the two bands apart. -/
theorem height_loopY_lt_height_loopX {mX rX mY rY : ℝ} (hm : mY + rY < mX - rX) (s s' : ℝ) :
    (planeHeight ∘ squeeze (5 / 76)) (loopY s') + level (mY + rY) <
      (planeHeight ∘ squeeze (5 / 76)) (loopX s) + level (mX - rX) := by
  rw [Function.comp_apply, Function.comp_apply, squeeze_loopY, squeeze_loopX, planeHeight_loopY,
    zero_add]
  linarith [strictMono_level hm, planeHeight_loopX_nonneg s]

end Skein.TwicePuncturedDisc.Plumbing
