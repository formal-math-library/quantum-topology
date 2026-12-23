/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.Form

/-!
# The zone of the picture of an exchange in the box

The collar of a pair of germs in the normal form of an exchange at a wall of the strip
(`Skein.Bigon.IsWallExchangeForm`) is read in the unit box near the face of this wall.  This
file has the two sets of the box in which it is read.

## Main definitions

* `Skein.Bigon.legLevels r`: the levels of the box near the face of the wall `r` at which the
  collar of a germ straight near the walls is made of legs.
* `Skein.Bigon.exchangeBoxZone r e₀ e₁ z₀ d`: the legs over `e₀`, `e₁` and the turn between
  them, from the level of the feet of the turn to the face of the wall `r`.
-/

open Set

noncomputable section

namespace Skein.Bigon

/-- The levels of the box near the face of the wall `r` at which the collar of a germ straight
near the walls is made of legs: from `11/18` to the top for the right wall, from the bottom to
`7/18` for the left wall. -/
def legLevels (r : Bool) : Set ℝ :=
  cond r (Icc (11 / 18) 1) (Icc 0 (7 / 18))

/-- The zone of the picture of an exchange in the box: the points of the legs over `e₀`, `e₁`
and of the turn between them with the turning level `z₀`, from the level `z₀ + d` of the feet of
the turn to the face of the wall `r`. -/
def exchangeBoxZone (r : Bool) (e₀ e₁ : ℝ × ℝ) (z₀ d : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | cond r (z₀ + d ≤ x.2.2) (x.2.2 ≤ z₀ + d) ∧ (x ∈ legs [e₀, e₁] ∨ x ∈ turn e₀ e₁ z₀ d)}

end Skein.Bigon
