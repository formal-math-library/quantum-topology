/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RibbonSurgery.Defs
import Canon.Lemmas.Skein.Wall.WallNear

/-!
# The parameters of the four ports of a crossing

The two ribbons of a crossing of a tangle are lengthwise pieces of bands of the tangle, so that
their points have parameters on the cores of the tangle.  What the construction of the four
strips which leave the crossing (`Skein.RibbonSurgery.IsRibbonCut`) uses of the tangle is a
statement about these parameters alone, on the line of the real numbers.  This file fixes it.

## Main definitions

* `Skein.RibbonSurgery.portParam τ ε lam d r`: the parameter of the point at the signed distance
  `r` from the centre of the crossing on the ribbon through the port `d`.
* `Skein.RibbonSurgery.ribbonParams k τ ε lam x`: the parameters of the component `x` which are
  points of the two ribbons.
* `Skein.RibbonSurgery.IsPortLine k τ ε lam`: the parameters of the two ribbons of a crossing,
  read from its four ports, are parameters of an embedded crossing.
-/

open Set

noncomputable section

namespace Skein

namespace RibbonSurgery

open KRel

variable {n m : ℕ}

/-- The parameter of the point of the ribbon through the port `d` at the signed distance `r`
from the centre of the crossing, the port being at the distance `9/4`: the parameter `τ d` of
the port, moved by `lam d * (r - 9/4)` in the direction `ε d`. -/
def portParam (τ ε lam : Fin 4 → ℝ) (d : Fin 4) (r : ℝ) : ℝ :=
  τ d + ε d * (lam d * (r - 9 / 4))

/-- The parameters of the component `x` which are points of the ribbons of the crossing: those
which are the same point of the tangle as a parameter of a ribbon at a distance at most `3` from
the centre. -/
def ribbonParams (k : Fin 4 → Fin n ⊕ Fin m) (τ ε lam : Fin 4 → ℝ) (x : Fin n ⊕ Fin m) :
    Set ℝ :=
  {s | ∃ d, ∃ r ∈ Icc (-3 : ℝ) 3, SameParam x (k d) s (portParam τ ε lam d r)}

/-- The parameters of the two ribbons of a crossing, read from its four ports.  The port `d` lies
on the component `k d`, at the parameter `τ d`, and the ribbon leaves the crossing there in the
direction `ε d = ±1` of the parameters, at the speed `1 / lam d`.  The ports `d` and `d + 2` are
the two ends of one ribbon; a ribbon on an arc does not reach the ends of the arc; and two
points of the ribbons at distances at most `3` from the centre have parameters which are the same
point of the tangle only if they are the same point of one ribbon. -/
structure IsPortLine (k : Fin 4 → Fin n ⊕ Fin m) (τ ε lam : Fin 4 → ℝ) : Prop where
  /-- The directions are signs. -/
  abs_eps : ∀ d, |ε d| = 1
  /-- The inverse speeds are positive. -/
  lam_pos : ∀ d, 0 < lam d
  /-- Opposite ports lie on the same component. -/
  k_add : ∀ d, k (d + 2) = k d
  /-- Opposite ports have opposite directions. -/
  eps_add : ∀ d, ε (d + 2) = -ε d
  /-- Opposite ports have the same speed. -/
  lam_add : ∀ d, lam (d + 2) = lam d
  /-- Opposite ports are the two ends of one ribbon. -/
  tau_add : ∀ d, τ (d + 2) = τ d - 9 / 2 * (ε d * lam d)
  /-- A ribbon on an arc does not reach the ends of the arc. -/
  mem_Ioo : ∀ d j, k d = Sum.inr j → ∀ r ∈ Icc (-3 : ℝ) 3, portParam τ ε lam d r ∈ Ioo (0 : ℝ) 1
  /-- Parameters of the ribbons are the same point of the tangle only if they are the same point
  of one ribbon. -/
  inj : ∀ d d' r r', r ∈ Icc (-3 : ℝ) 3 → r' ∈ Icc (-3 : ℝ) 3 →
    SameParam (k d) (k d') (portParam τ ε lam d r) (portParam τ ε lam d' r') →
    (d = d' ∧ r = r') ∨ (d' = d + 2 ∧ r' = -r)

end RibbonSurgery

end Skein
