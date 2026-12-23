/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallPicture
import Canon.Lemmas.Skein.BigonWallOrder

/-!
# Fingers at a wall of the strip

The normal form of a trivial arc at a wall of the thickened strip `[0, 1] × ℝ × ℝ`: the band of
the arc is moved, beside the germ of the rest of the tangle, into a box at the wall which the
rest does not meet, and there to an explicit *finger*, which leaves the wall along a segment
orthogonal to the wall and comes back along another one.  In the box of the bigon the collar of
a finger is a turn between two legs (`Skein.Bigon.turn`).

This file has the vocabulary.

## Main definitions

* `Skein.Bigon.endPt a e`: the point `(y, h)` of the wall of the end `e` of the arcs `a`.
* `Skein.Bigon.wallBox e r K`: the box of depth `r` at the wall `x = e` over a set `K` of points
  of the wall.
* `Skein.Bigon.IsGapRect`: a rectangle of a wall is in a gap of the ends of the arcs on it.
* `Skein.Bigon.wallFinger e₀ e₁ xt d`: the finger from the point `e₁` of a wall to the point
  `e₀`, which turns at the depth `xt`.
* `Skein.Bigon.IsStrictFinger e r K φ`: the band `φ` is a finger in a box at a wall along which
  the second coordinate of the strip is strictly monotone.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.Bigon

variable {m : ℕ}

/-- The point `(y, h)` of the wall over which the end `e` of the arcs `a` lies: its second
coordinate and its height. -/
def endPt (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (e : Fin m × Bool) : ℝ × ℝ :=
  ((a e.1 (endParam e.2, 0)).1.2, (a e.1 (endParam e.2, 0)).2)

/-- The box of depth `r` at the wall `x = e` of the thickened strip over the set `K` of points
`(y, h)` of the wall. -/
def wallBox (e r : ℝ) (K : Set (ℝ × ℝ)) : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
  {p | |(p.1.1 : ℝ) - e| ≤ r ∧ (p.1.2, p.2) ∈ K}

/-- The rectangle `[y₀, y₁] × [h₀, h₁]` of the wall `x = e` is *in a gap* of the ends of the
arcs `a` on this wall: every end is below and before the rectangle, or above and after it. -/
def IsGapRect (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (e y₀ y₁ h₀ h₁ : ℝ) : Prop :=
  ∀ (j : Fin m) (b : Bool), ((a j (endParam b, 0)).1.1 : ℝ) = e →
    ((a j (endParam b, 0)).1.2 < y₀ ∧ (a j (endParam b, 0)).2 < h₀) ∨
      (y₁ < (a j (endParam b, 0)).1.2 ∧ h₁ < (a j (endParam b, 0)).2)

/-- The *finger* at a wall of the strip from the point `e₁ = (y₁, h₁)` of the wall (the end
`t = 0`) to the point `e₀` (the end `t = 1`): it leaves the wall along the segment orthogonal
to the wall through `e₁`, turns at the depth `xt` and comes back along the segment through
`e₀`.  With `τ = 2 - 4 t` its first coordinate is `xt + d τ²` and its point of the wall is
`e₀ + smoothTransition ((τ + 1) / 2) • (e₁ - e₀)`.  Its transversals are vertical, of speed
`1`.  It ends on the wall `x = e` when `xt + 4 d = e`. -/
def wallFinger (e₀ e₁ : ℝ × ℝ) (xt d : ℝ) (p : ℝ × ℝ) : (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
  ((projIcc 0 1 zero_le_one (xt + d * (2 - 4 * p.1) ^ 2),
    (e₀ + Real.smoothTransition ((3 - 4 * p.1) / 2) • (e₁ - e₀)).1),
    (e₀ + Real.smoothTransition ((3 - 4 * p.1) / 2) • (e₁ - e₀)).2 + p.2)

/-- The band `φ` is a *strict finger* in the box of depth `r` at the wall `x = e` over `K`:
it is smooth on the strip over `[0, 1]`, its transversals are vertical and upward, its core
lies in the box and meets the wall exactly at its two ends, the second coordinate is strictly
monotone along the core (decreasing at the right wall `e = 1`, increasing at the left wall
`e = 0`), and the end `t = 1` is the lower one. -/
structure IsStrictFinger (e r : ℝ) (K : Set (ℝ × ℝ)) (φ : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    Prop where
  /-- The band is smooth on the strip over `[0, 1]`. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ φ
    (Icc (0 : ℝ) 1 ×ˢ univ)
  /-- The transversals are vertical. -/
  vertical : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, (φ (t, s)).1 = (φ (t, 0)).1
  /-- The transversals are run through upwards. -/
  upward : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv (fun s => (φ (t, s)).2) 0
  /-- The core lies in the box. -/
  mem_wallBox : ∀ t ∈ Icc (0 : ℝ) 1, φ (t, 0) ∈ wallBox e r K
  /-- The core meets the wall exactly at its two ends. -/
  fst_eq_iff : ∀ t ∈ Icc (0 : ℝ) 1, (((φ (t, 0)).1.1 : ℝ) = e ↔ t = 0 ∨ t = 1)
  /-- The second coordinate is strictly monotone along the core. -/
  deriv_neg : ∀ t ∈ Icc (0 : ℝ) 1,
    (2 * e - 1) * derivWithin (fun t => (φ (t, 0)).1.2) (Icc 0 1) t < 0
  /-- The end `t = 1` is the lower one. -/
  height_lt : (φ (1, 0)).2 < (φ (0, 0)).2

end Skein.Bigon
