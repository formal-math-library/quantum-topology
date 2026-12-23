/-
One-forms that turn a family of parallel lines so that they follow a moving curve.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Guide
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Handle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The one-forms of guides

In `ℂ × ℝ` the lines in the direction of the second factor belong to the two-form `dx dy`. We add
the derivative of a one-form, such that the new lines follow a moving curve. On the curve this
one-form and its derivatives are given by the curve.

The curves that we need begin at the edge of a holomorphic disc and end at the line `0`.

## Main definitions

* `SeibergWitten.HeegaardPlug.curlField`: the field that belongs to a one-form.
* `SeibergWitten.HeegaardPlug.Guide`: a moving curve, and the one-form that turns the lines.
* `SeibergWitten.HeegaardPlug.IsEdge`: the edge of a holomorphic disc.
* `SeibergWitten.HeegaardPlug.edgeGuide`: the curve from an edge to a handle.
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The field that belongs to the two-form `dx dy + d (a dx + b dt)` with `(a, b) = f`. -/
def curlField (f : ℝ × ℂ × ℝ → ℝ × ℝ) (x : ℝ × ℂ × ℝ) : ℂ × ℝ :=
  let f' := fderiv ℝ f x
  (⟨(f' (0, I, 0)).2, (f' (0, 0, 1)).1 - (f' (0, 1, 0)).2⟩, 1 - (f' (0, I, 0)).1)

/-- At the time `s` the lines have to follow the curve of the points `(curve (s, t), t)`. -/
structure Guide where
  /-- The curve. -/
  curve : ℝ × ℝ → ℂ
  /-- The number to which the quarter turn takes `1`. -/
  turn : ℂ × ℝ → ℂ
  /-- The opposite of the sign of the field in the direction of the second factor. -/
  sign : ℝ
  /-- A period. -/
  period : ℝ

namespace Guide

variable (E : Guide)

/-- The vector of length one that makes the surface of the curve holomorphic. -/
def vector (x : ℝ × ℝ) : ℂ × ℝ :=
  let ν := E.turn (E.curve x, x.2)
  let a := fderiv ℝ E.curve x (1, 0)
  let b := fderiv ℝ E.curve x (0, 1)
  let v : ℂ × ℝ := (b + E.sign * quarterTurn ν a, 1 - E.sign * (conj a * b).im)
  (√(turnSq ν v))⁻¹ • v

/-- The change of the second component of the vector. -/
def change (x : ℝ × ℝ) : ℝ := fderiv ℝ (fun x => (E.vector x).2) x (0, 1)

/-- Half the change of the square of the length of the vector, if `a` is added to it. -/
def pairing (x : ℝ × ℝ) (a : ℂ × ℝ) : ℝ :=
  fderiv ℝ (turnSq (E.turn (E.curve x, x.2))) (E.vector x) a / 2

/-- Half the change of the square of the length of the vector in the direction `a`. -/
def slope (x : ℝ × ℝ) (a : ℂ) : ℝ :=
  fderiv ℝ (fun z => turnSq (E.turn (z, x.2)) (E.vector x)) (E.curve x) a / 2

/-- The derivative that the second component of the field must have in the directions `1` and `I`,
so that its length remains one. -/
def tilt (x : ℝ × ℝ) : ℂ :=
  let b := fderiv ℝ E.curve x (0, 1)
  let c := E.pairing x (b.im * I, 1)
  let r := -E.slope x 1 / c
  ⟨r, (E.pairing x (I, 0) * (E.change x - r * b.re) - E.slope x I) / c⟩

/-- A periodic function which is nearly the first coordinate of the distance from the curve. -/
def wave (x : ℝ × ℂ × ℝ) : ℝ :=
  E.period / (2 * π) * Real.sin (2 * π * (x.2.1 - E.curve (x.1, x.2.2)).re / E.period)

/-- The one-form that turns the lines: its parts along the first coordinate and the lines. -/
def form (x : ℝ × ℂ × ℝ) : ℝ × ℝ :=
  let y : ℝ × ℝ := (x.1, x.2.2)
  let v := E.vector y
  let r := (x.2.1 - E.curve y).im
  ((1 - v.2) * x.2.1.im - (E.tilt y).re * E.wave x * r - (E.tilt y).im * r ^ 2 / 2,
    v.1.re * x.2.1.im - (v.1.im + E.change y * (E.curve y).im) * E.wave x)

/-- The one-form, cut off where the imaginary part is larger than `r`. -/
def cutForm (r : ℝ → ℝ) (x : ℝ × ℂ × ℝ) : ℝ × ℝ :=
  Real.smoothTransition (2 - (x.2.1.im / r x.2.2) ^ 2) • E.form x

end Guide

/-- The edge of a holomorphic disc in the coordinates of a collar, in which the quarter turn takes
`1` to `ν (z, 0)`: `f (s, r)` is the point at the distance `r` from the edge. The derivatives are
bounded by the numbers `C`. -/
structure IsEdge (σ κ ℓ : ℝ) (C : ℕ → ℝ) (ν : ℂ × ℝ → ℂ) (f : ℝ × ℝ → ℂ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ f (univ ×ˢ Ioo (-ℓ) ℓ)
  im_eq_zero (s : ℝ) : (f (s, 0)).im = 0
  fderiv_apply (s r : ℝ) (hr : r ∈ Ico 0 ℓ) :
    fderiv ℝ f (s, r) (0, 1) = σ * quarterTurn (ν (f (s, r), 0)) (fderiv ℝ f (s, r) (1, 0))
  norm_le (s r : ℝ) (hr : r ∈ Ioo (-ℓ) ℓ) : ‖f (s, r)‖ ≤ C 0
  norm_iteratedFDeriv_le (k : ℕ) (s r : ℝ) (hr : r ∈ Ioo (-ℓ) ℓ) :
    ‖iteratedFDeriv ℝ (k + 1) f (s, r)‖ ≤ C (k + 1) * Real.exp (-κ * |s|)

/-- The curve that begins at the edge `f` of a disc. It is continued so that the lines have to turn
in the direction of the edge only, and brought to the line `0` in the neck. -/
def edgeCurve (σ μ d D : ℝ) (ν : ℂ × ℝ → ℂ) (f : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  let θ (s : ℝ) : ℝ := (f (s, 0)).re
  let c (t : ℝ) : ℝ := Real.smoothTransition (((D - t) / μ - 1) / (d - 2))
  let z : ℂ := c x.2 * θ x.1 + σ * deriv θ x.1 * ∫ t in x.2..D, c t * ν (θ x.1, t)
  z + Real.smoothTransition (2 - 16 * x.2 / μ) * (f (x.1, μ - x.2) - z)

/-- The curve from an edge to a handle, with the quarter turn behind the pages. -/
def edgeGuide (w σ μ d D : ℝ) (ν : ℂ × ℝ → ℂ) (h : ℝ → ℝ) (f : ℝ × ℝ → ℂ) : Guide where
  curve := edgeCurve σ μ d D (stripTurn μ ν h) f
  turn := stripTurn μ ν h
  sign := σ
  period := w

/-- The strips behind the pages, squeezed by `ν`, fit to the neck of the handle `H`. -/
structure IsNeck {w d : ℝ} (H : Handle w d) (μ D : ℝ) (ν : ℂ × ℝ → ℂ) : Prop where
  le : μ * (d + 2) ≤ D
  turn_eq (t : ℝ) (ht : t ∈ Icc μ (D - μ * (d + 1))) :
    ν (0, t / μ) = neckHeight H.stretch μ D t * I

end SeibergWitten.HeegaardPlug
