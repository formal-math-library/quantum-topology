/-
One-forms on the product of the time and a strip of lines that vanish on the surface of a curve.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeStrip

/-!
# One-forms relative to a moving curve

The surface of a moving curve is holomorphic for the field that follows the curve. We need one-forms
that vanish on this surface and whose derivatives are positive on all complex lines. Far from the
curve they do not depend on it.

## Main definitions

* `SeibergWitten.HeegaardPlug.fieldTurn`: the almost complex structure given by the field.
* `SeibergWitten.HeegaardPlug.IsPositiveForm`: one-forms whose derivative is positive.
* `SeibergWitten.HeegaardPlug.Guide.relativeForm`: a one-form that vanishes on the surface.
* `SeibergWitten.HeegaardPlug.IsSteepAt`: the growth that makes this one-form positive.
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The height `h` of the strips behind the pages, continued by a constant into the pages. -/
def collarHeight (μ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  h 0 + Real.smoothTransition (32 * t / μ - 1) * (h t - h 0)

/-- A function that falls from the pages to the handle. -/
def collarWeight (B μ d D : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  B * ∫ r in t..D, neckCut μ d D r * collarHeight μ h r

/-- The field `-σ V` gives an almost complex structure on the product of the time and the strip. It
takes the vector `v` to this one, up to a factor. -/
def fieldTurn (σ : ℝ) (ν : ℂ) (V v : ℂ × ℝ) : ℝ × ℂ × ℝ :=
  (σ * ((conj V.1 * quarterTurn ν v.1).im + V.2 * v.2),
    V.2 * quarterTurn ν v.1 - v.2 * quarterTurn ν V.1, (conj V.1 * v.1).im)

/-- The one-form `(a - y) dx + b dt + c ds` with `((a, b), c) = f` in the coordinates
`(s, x + i y, t)`. -/
def timeForm (f : ℝ × ℂ × ℝ → (ℝ × ℝ) × ℝ) (x v : ℝ × ℂ × ℝ) : ℝ :=
  ((f x).1.1 - x.2.1.im) * v.2.1.re + (f x).1.2 * v.2.2 + (f x).2 * v.1

/-- The derivative of this one-form. -/
def timeFormDeriv (f : ℝ × ℂ × ℝ → (ℝ × ℝ) × ℝ) (x u v : ℝ × ℂ × ℝ) : ℝ :=
  let f' := fderiv ℝ f x
  (conj u.2.1 * v.2.1).im + ((f' u).1.1 * v.2.1.re - (f' v).1.1 * u.2.1.re) +
    ((f' u).1.2 * v.2.2 - (f' v).1.2 * u.2.2) + ((f' u).2 * v.1 - (f' v).2 * u.1)

/-- The derivative of the one-form `f`, multiplied by functions of the time that change slowly, is
at least `m` on complex lines, and a little larger if `m` is positive. -/
def IsPositiveForm (σ m : ℝ) (ν : ℂ) (V : ℂ × ℝ) (f : ℝ × ℂ × ℝ → (ℝ × ℝ) × ℝ)
    (x : ℝ × ℂ × ℝ) : Prop :=
  ∃ ε > 0, ∀ c ∈ Icc (-1 : ℝ) 1, ∀ v : ℂ × ℝ, let w := fieldTurn σ ν V v
    m * (w.1 ^ 2 + ε * ‖v‖ ^ 2) ≤ timeFormDeriv f x (0, v) w + c * w.1 * timeForm f x (0, v)

/-- At the time `t` the function `p` grows fast, but not too fast. -/
structure IsSteepAt (C₀ C₁ η μ : ℝ) (ν : ℂ × ℝ → ℂ) (h p : ℝ → ℝ) (t : ℝ) : Prop where
  differentiableAt : DifferentiableAt ℝ p t
  le_deriv : C₁ ≤ deriv p t
  mul_sq_le (z : ℂ) (hz : |z.im| ≤ η * collarHeight μ h t) :
    8 * (ν (z, t)).im * p t ^ 2 ≤ deriv p t
  le_mul (ht : 0 < t) : C₁ ≤ μ * h t * deriv p t
  mul_le (ht : 0 < t) : μ ^ 2 * h t * deriv p t ≤ C₀

namespace Guide

variable (E : Guide)

/-- The field that follows the curve. -/
def field (η μ : ℝ) (h : ℝ → ℝ) (x : ℝ × ℂ × ℝ) : ℂ × ℝ :=
  if x.2.2 ≤ μ / 16 then (0, 1) else curlField (E.cutForm fun t => η * h t / 2) x

/-- A one-form that vanishes on the surface of the curve. If the imaginary part is larger than
`2 * r`, it does not depend on the curve. -/
def relativeForm (r p q : ℝ → ℝ) (x : ℝ × ℂ × ℝ) : (ℝ × ℝ) × ℝ :=
  let y : ℝ × ℝ := (x.1, x.2.2)
  let u := x.2.1 - E.curve y
  let χ := Real.smoothTransition (2 - (x.2.1.im / r x.2.2) ^ 2)
  let m := χ * (E.vector y).2 * u.im
  let a := χ * x.2.1.im - m
  let ξ' := fderiv ℝ E.curve y
  ((a, m * (ξ' (0, 1)).re), m * (ξ' (1, 0)).re + E.sign * (p x.2.2 * (x.2.1.im - a) ^ 2 -
    q x.2.2 * χ * (1 - Real.cos (2 * π * u.re / E.period))))

/-- This one-form for the curve from an edge to a handle. -/
def edgeRelativeForm (B η μ d D : ℝ) (h p : ℝ → ℝ) : ℝ × ℂ × ℝ → (ℝ × ℝ) × ℝ :=
  E.relativeForm (fun t => η * collarHeight μ h t / 2) p (collarWeight B μ d D h)

end Guide

end SeibergWitten.HeegaardPlug
