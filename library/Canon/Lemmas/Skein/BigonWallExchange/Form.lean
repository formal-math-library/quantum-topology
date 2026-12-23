/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallPicture
import Canon.Lemmas.Skein.BigonWallOrder
import Canon.Lemmas.Skein.BigonRules.Transversal

/-!
# The normal form of an exchange of states at a wall of the strip

The members of an exchange of states at a wall of the thickened strip `[0, 1] × ℝ × ℝ` are, up
to isotopy, the tangles of two germs: the first has two ends more, on the wall of the exchange,
and the second is the first with its two legs to these ends cut and closed by a turn.  This
file has the vocabulary of the normal form of such a pair.

## Main definitions

* `Skein.Bigon.wallX r`: the first coordinate of the right (`r = true`) or the left wall.
* `Skein.Bigon.segPt e x`: the point at the level `x` of the segment orthogonal to the walls
  through the point `e = (y, h)`.
* `Skein.Bigon.stripTurnPt e₀ e₁ ξ m τ`: the turn of the strip from the segment over `e₀` to the
  segment over `e₁` with the turning level `ξ`.
* `Skein.Bigon.exchangeZone r e₀ e₁ ξ m`: the two segments and the turn, from the level of the
  feet of the turn to the wall.
* `Skein.Bigon.IsWallExchangeForm`: the normal form of a pair of germs.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

/-- The first coordinate of the wall: `1` for the right wall (`r = true`), `0` for the left. -/
def wallX (r : Bool) : ℝ :=
  cond r 1 0

/-- The point of the thickened strip at the level `x` of the segment orthogonal to the walls
through the point `e = (y, h)`. -/
def segPt (e : ℝ × ℝ) (x : ℝ) : (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
  stripPt x e.1 e.2

/-- The point of the parameter `τ` of the *turn of the strip* from the segment over `e₀` to the
segment over `e₁`, with the turning level `ξ`: for `τ ≤ -1` a point of the first segment, for
`1 ≤ τ` a point of the second, at the level `ξ + m τ²`. -/
def stripTurnPt (e₀ e₁ : ℝ × ℝ) (ξ m τ : ℝ) : (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
  segPt (e₀ + Real.smoothTransition ((τ + 1) / 2) • (e₁ - e₀)) (ξ + m * τ ^ 2)

/-- The zone of the picture of an exchange in normal form: the points of the two segments over
`e₀`, `e₁` and of the turn between them, from the level `ξ + m` of the feet of the turn to the
wall. -/
def exchangeZone (r : Bool) (e₀ e₁ : ℝ × ℝ) (ξ m : ℝ) : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
  {p | cond r (ξ + m ≤ (p.1.1 : ℝ)) ((p.1.1 : ℝ) ≤ ξ + m) ∧
    (p = segPt e₀ p.1.1 ∨ p = segPt e₁ p.1.1 ∨ p ∈ range (stripTurnPt e₀ e₁ ξ m))}

/-- **The normal form of an exchange at a wall, for germs.**  The germ `(c₁, a₁)` is straight
near the walls; its arcs `jl`, `ju` end, with their ends `el`, `eu`, at the points `e₀`, `e₁`
of the wall `r`, `e₀` the lower one.  The germ `(c₃, a₃)` has the same ends, except for these
two, with identically the same arcs up to the distance `ε` from the ends, and the same
transversals through the points outside the zone of the picture; in the zone the cores of
`(c₁, a₁)` are the two straight legs, and those of `(c₃, a₃)` are the turn of the strip from
the leg over `e₀` to the leg over `e₁` with its turning level `ξ` (feet at the level `ξ + m`,
in the zone of the straight legs), with vertical transversals run through upwards.  The other
ends on the wall `r` are in order, and each of them is below and before the two, or above and
after them. -/
structure IsWallExchangeForm (r : Bool) {n₁ m₁ n₃ m₃ : ℕ}
    (c₁ : Fin n₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (a₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (c₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (a₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (ju jl : Fin m₁) (eu el : Bool)
    (e₀ e₁ : ℝ × ℝ) (ξ m ε : ℝ) : Prop where
  /-- The first system of bands is a germ of a tangle of the strip. -/
  germ₁ : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c₁ a₁
  /-- The second system of bands is a germ of a tangle of the strip. -/
  germ₃ : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c₃ a₃
  /-- The first germ is straight near the walls. -/
  straight : IsStraightEnded c₁ a₁
  /-- The lower end of the picture. -/
  lower : a₁ jl (Skein.endParam el, 0) = segPt e₀ (wallX r)
  /-- The upper end of the picture. -/
  upper : a₁ ju (Skein.endParam eu, 0) = segPt e₁ (wallX r)
  /-- The end over `e₀` is the lower one. -/
  height_lt : e₀.2 < e₁.2
  /-- The positive order of the two ends: at the right wall the higher end has the larger
  second coordinate, at the left wall the smaller one. -/
  positive : cond r (e₀.1 < e₁.1) (e₁.1 < e₀.1)
  /-- The turn lies in the zone of the straight legs, its tip towards the wall. -/
  level : cond r (m < 0 ∧ 5 / 6 < ξ + m ∧ ξ < 1) (0 < m ∧ ξ + m < 1 / 6 ∧ 0 < ξ)
  /-- The distance from the ends up to which the two germs have the same arcs. -/
  pos : 0 < ε
  /-- Every end of `a₃` is identically an end of `a₁`. -/
  ends₃ : SameEndGerms a₁ a₃ ε
  /-- Every end of `a₁`, except the two of the picture, is identically an end of `a₃`. -/
  ends₁ : ∀ (j : Fin m₁) (e : Bool), (j, e) ≠ (ju, eu) → (j, e) ≠ (jl, el) →
    ∃ (j' : Fin m₃) (e' : Bool), ∀ τ ∈ Icc (0 : ℝ) ε, ∀ s : ℝ,
      a₁ j (endAt e τ, s) = a₃ j' (endAt e' τ, s)
  /-- A transversal of the first germ through a point outside the zone, off the walls, is a
  transversal of the second. -/
  trans₁ : ∀ f, IsTransversal c₁ a₁ f → f 0 ∉ exchangeZone r e₀ e₁ ξ m →
    (f 0).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) → IsTransversal c₃ a₃ f
  /-- A transversal of the second germ through a point outside the zone, off the walls, is a
  transversal of the first. -/
  trans₃ : ∀ f, IsTransversal c₃ a₃ f → f 0 ∉ exchangeZone r e₀ e₁ ξ m →
    (f 0).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) → IsTransversal c₁ a₁ f
  /-- In the zone the cores of the first germ are the two legs. -/
  core₁ : ∀ f, IsTransversal c₁ a₁ f → f 0 ∈ exchangeZone r e₀ e₁ ξ m →
    f 0 = segPt e₀ (f 0).1.1 ∨ f 0 = segPt e₁ (f 0).1.1
  /-- In the zone the cores of the second germ are points of the turn. -/
  core₃ : ∀ f, IsTransversal c₃ a₃ f → f 0 ∈ exchangeZone r e₀ e₁ ξ m →
    f 0 ∈ range (stripTurnPt e₀ e₁ ξ m)
  /-- The turn is made of cores of the second germ, with vertical transversals run through
  upwards. -/
  turnCore : ∀ τ ∈ Icc (-1 : ℝ) 1, ∃ f, IsTransversal c₃ a₃ f ∧
    f 0 = stripTurnPt e₀ e₁ ξ m τ ∧ (∀ t, (f t).1 = (f 0).1) ∧ 0 < deriv (fun t => (f t).2) 0
  /-- The ends of the second germ on the wall are in order. -/
  ordered : IsWallOrdered a₃ (wallX r)
  /-- Each end of the second germ on the wall is below and before the two ends of the picture,
  or above and after them. -/
  gap : ∀ (j : Fin m₃) (b : Bool), ((a₃ j (Skein.endParam b, 0)).1.1 : ℝ) = wallX r →
    ((a₃ j (Skein.endParam b, 0)).2 < e₀.2 ∧ (a₃ j (Skein.endParam b, 0)).1.2 < min e₀.1 e₁.1) ∨
      (e₁.2 < (a₃ j (Skein.endParam b, 0)).2 ∧ max e₀.1 e₁.1 < (a₃ j (Skein.endParam b, 0)).1.2)

end Skein.Bigon
