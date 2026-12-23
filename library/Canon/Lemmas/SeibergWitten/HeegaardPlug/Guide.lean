/-
Fields that turn a family of parallel lines so that they follow a moving curve.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Guides

In `ℂ × ℝ` the lines in the direction of the second factor have length one, and the quarter turn
about them takes the direction `1` to a number that depends on the point. We turn these lines so
that they follow a moving curve. The surface of the curve is holomorphic for the new field, and the
new field has length one along this surface, to second order.

In the end the curve is the line `0`. Before this it runs through a neck, in which the field may
change fast.

## Main definitions

* `SeibergWitten.HeegaardPlug.turnSq`: the square of a length.
* `SeibergWitten.HeegaardPlug.IsGuide`: moving curves, and the fields that follow them.
-/

open Complex Set
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The quarter turn of the plane that takes `1` to `ν`, at the vector `a`. -/
def quarterTurn (ν a : ℂ) : ℂ := a.re * ν - a.im / ν.im * (ν.re * ν + 1)

/-- The square of the length of the vector `u`, if the quarter turn takes `1` to `ν`. -/
def turnSq (ν : ℂ) (u : ℂ × ℝ) : ℝ := (conj u.1 * quarterTurn ν u.1).im + u.2 ^ 2

/-- The length of the vector `u`, up to a factor, if the quarter turn takes `1` to `h * I`. -/
def stripNorm (h : ℝ) (u : ℂ × ℝ) : ℝ := √h * |u.1.re| + |u.1.im| / √h + |u.2|

/-- The quarter turn behind the pages takes `1` to these numbers: first the circles are squeezed by
`ν`, then they have the height `h`. -/
def stripTurn (μ : ℝ) (ν : ℂ × ℝ → ℂ) (h : ℝ → ℝ) (p : ℂ × ℝ) : ℂ :=
  if p.2 < μ then ν (p.1, p.2 / μ) else h p.2 * I

/-- The height of the strips behind the pages, if the neck arrives at the time `D` and is stretched
by `S`. -/
def neckHeight (S : ℝ → ℝ) (μ D t : ℝ) : ℝ := μ ^ 2 * S ((D - t) / μ) ^ 2

/-- Up to the time `D`, the points whose imaginary part is less than `η` times the height `h`. -/
def guideStrip (η D : ℝ) (h : ℝ → ℝ) : Set (ℂ × ℝ) := {p | p.2 ∈ Ioo 0 D ∧ |p.1.im| < η * h p.2}

/-- At the time `s` the field `V` follows the curve of the points `(ξ (s, t), t)`. Its sign in the
direction of the lines is `-σ`. The curve begins in the page, at the time `-ℓ`, and ends on the line
`0`. Its neck has the length `μ * d`. The numbers are bounded by `K`, except in the neck. -/
structure IsGuide (σ K κ ℓ η μ d D : ℝ) (ν : ℂ × ℝ → ℂ) (h : ℝ → ℝ) (ξ : ℝ × ℝ → ℂ)
    (V : ℝ × ℂ × ℝ → ℂ × ℝ) : Prop where
  contDiffOn_curve : ContDiffOn ℝ ∞ ξ (univ ×ˢ Ioo (-ℓ) D)
  curve_eq_zero (s t : ℝ) (ht : t ∈ Ico (D - μ) D) : ξ (s, t) = 0
  exists_norm_le (k : ℕ) : ∃ C, ∀ s, ∀ t ∈ Ioo (-ℓ) D,
    ‖iteratedFDeriv ℝ k (fun x => fderiv ℝ ξ x (1, 0)) (s, t)‖ ≤ C * Real.exp (-κ * |s|)
  norm_curve_le (s t : ℝ) (ht : t ∈ Ico 0 D) :
    let ξ' x := fderiv ℝ ξ x (1, 0)
    |(ξ (s, t)).im| + |(ξ' (s, t)).im| ≤ K * μ * h t ∧
      ‖ξ' (s, t)‖ + ‖fderiv ℝ ξ' (s, t) (1, 0)‖ ≤ K * Real.exp (-κ * |s|) ∧
      ‖fderiv ℝ ξ (s, t) (0, 1)‖ + ‖fderiv ℝ ξ' (s, t) (0, 1)‖ ≤ if t ≤ D - μ * d then K else K / μ
  fderiv_apply (s t : ℝ) (ht : t ∈ Ioo (-μ) (μ / 16)) :
    fderiv ℝ ξ (s, t) (0, 1) = -σ * quarterTurn (ν (ξ (s, t), t)) (fderiv ℝ ξ (s, t) (1, 0))
  contDiffOn_field : ContDiffOn ℝ ∞ V (univ ×ˢ guideStrip η D h)
  divergence_eq_zero (s : ℝ) (p : ℂ × ℝ) (hp : p ∈ guideStrip η D h) :
    let V' := fderiv ℝ V (s, p)
    (V' (0, 1, 0)).1.re + (V' (0, I, 0)).1.im + (V' (0, 0, 1)).2 = 0
  exists_smul_eq (s t : ℝ) (ht : t ∈ Ioo 0 D) :
    let ξ' := fderiv ℝ ξ (s, t)
    ∃ c : ℝ, 0 < c ∧ c • V (s, ξ (s, t), t) =
      (ξ' (0, 1) + σ * quarterTurn (ν (ξ (s, t), t)) (ξ' (1, 0)),
        1 - σ * (conj (ξ' (1, 0)) * ξ' (0, 1)).im)
  turnSq_eq_one (s t : ℝ) (ht : t ∈ Ioo 0 D) :
    turnSq (ν (ξ (s, t), t)) (V (s, ξ (s, t), t)) = 1
  hasFDerivAt_turnSq (s t : ℝ) (ht : t ∈ Ioo 0 D) :
    HasFDerivAt (fun x => turnSq (ν x.2) (V x)) (0 : ℝ × ℂ × ℝ →L[ℝ] ℝ) (s, ξ (s, t), t)
  stripNorm_sub_le (s : ℝ) (p : ℂ × ℝ) (hp : p ∈ guideStrip η D h) :
    stripNorm (h p.2) (V (s, p) - (0, 1)) ≤ 1 / 16
  stripNorm_sub_le_sqrt (s : ℝ) (p : ℂ × ℝ) (hp : p ∈ guideStrip η D h) (ht : p.2 ≤ D - μ * d) :
    stripNorm (h p.2) (V (s, p) - (0, 1)) ≤ √μ
  stripNorm_sub_le_mul (s : ℝ) (p : ℂ × ℝ) (hp : p ∈ guideStrip (η / 2) D h)
    (ht : p.2 ≤ D - μ * d) : stripNorm (h p.2) (V (s, p) - (0, 1)) ≤ K * μ
  stripNorm_fderiv_le (s : ℝ) (p : ℂ × ℝ) (hp : p ∈ guideStrip (η / 2) D h) (x : ℝ) (u : ℂ × ℝ) :
    stripNorm (h p.2) (fderiv ℝ V (s, p) (x, u)) ≤
      K * |x| + (if p.2 ≤ D - μ * d then K else K / μ) * stripNorm (h p.2) u
  field_eq (s t : ℝ) (ht : t ∈ Ioo μ D) :
    let V' := fderiv ℝ V (s, ξ (s, t), t)
    (V (s, ξ (s, t), t)).1.im = 0 ∧ V' (0, 1, 0) = 0 ∧ (V' (0, I, 0)).1.re = 0
  abs_fderiv_le (s t : ℝ) (ht : t ∈ Ioo μ D) :
    let v (x : ℝ × ℝ) : ℝ := (V (x.1, ξ x, x.2)).2
    |fderiv ℝ (fun x => fderiv ℝ v x (0, 1)) (s, t) (1, 0)| ≤
      (if t ≤ D - μ * d then K else K / μ) * Real.exp (-κ * |s|)

end SeibergWitten.HeegaardPlug
