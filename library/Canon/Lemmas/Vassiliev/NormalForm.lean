/-
Windows of a singular curve in normal form.
-/
import Canon.Lemmas.PLAlexander.Plane
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Windows of a singular curve in normal form

The smooth side of the singular Alexander theorem: a closed curve in `ℝ³` with `k` transverse
double points is in normal form when, near the double points, its two branches run in two fixed
independent horizontal directions, counterclockwise around the vertical axis, and the rest of
the curve stays away from them in the projection.

## Main definitions

* `Vassiliev.dot2`: the horizontal inner product.
* `Vassiliev.NearMod r a t`: the parameter `t` is within `r` of `a` on the circle.
* `Vassiliev.IsWindowed κ a b up η μ x y`: the curve `κ` with the double points at the
  parameters `a l`, `b l` has windows of half-width `4η`.
* `Vassiliev.IsBumpSystem ζ a η`: bump functions of the windows of the parameters `a l`.
-/

open scoped ContDiff

namespace Vassiliev

open PolyLink

variable {k : ℕ}

/-- The horizontal inner product of two vectors of `ℝ³`. -/
def dot2 (p q : R3) : ℝ := p 0 * q 0 + p 1 * q 1

/-- The parameter `t` is within `r` of the parameter `a` on the circle `ℝ / 2πℤ`. -/
def NearMod (r a t : ℝ) : Prop := ∃ m : ℤ, |t - a - m * (2 * Real.pi)| ≤ r

/-- **Windows of a singular curve in normal form**.  The closed
curve `κ` with double points at the parameters `a l`, `b l`: the `2k` windows of half-width
`4η` around the parameters are pairwise disjoint; on the windows of `a l` and `b l` the
velocity of the curve is, in its horizontal coordinates with respect to the covectors `x l`,
`y l`, within `1/8` of `(1, 0)` and of `(0, 1)`; the covectors are oriented by `up l`; on the
windows the curve runs counterclockwise around the axis, at the rate `μ` at least; and the
projection of the piece of half-width `2η` around `a l` keeps the distance `μ` from the
projections of the points outside the windows of half-width `3η` of `a l` and `b l`. -/
structure IsWindowed (κ : ℝ → R3) (a b : Fin k → ℝ) (up : Fin k → Bool) (η μ : ℝ)
    (x y : Fin k → R3) : Prop where
  /-- The curve is smooth. -/
  contDiff : ContDiff ℝ ∞ κ
  /-- The curve is closed. -/
  periodic : ∀ t, κ (t + 2 * Real.pi) = κ t
  /-- The half-width is positive. -/
  eta_pos : 0 < η
  /-- The rate is positive. -/
  mu_pos : 0 < μ
  /-- A window does not meet its translates. -/
  eta_le : 8 * η ≤ Real.pi
  /-- The windows of the first parameters are disjoint. -/
  sep_aa : ∀ l l', l ≠ l' → ∀ t, NearMod (4 * η) (a l) t → ¬ NearMod (4 * η) (a l') t
  /-- The windows of the second parameters are disjoint. -/
  sep_bb : ∀ l l', l ≠ l' → ∀ t, NearMod (4 * η) (b l) t → ¬ NearMod (4 * η) (b l') t
  /-- The windows of the first parameters are disjoint from those of the second ones. -/
  sep_ab : ∀ l l' t, NearMod (4 * η) (a l) t → ¬ NearMod (4 * η) (b l') t
  /-- The two parameters of a chord are mapped to one point. -/
  double : ∀ l, κ (a l) = κ (b l)
  /-- The velocity on the window of `a l`. -/
  cone_a : ∀ l t, |t - a l| ≤ 4 * η →
    |dot2 (x l) (deriv κ t) - 1| ≤ 1 / 8 ∧ |dot2 (y l) (deriv κ t)| ≤ 1 / 8
  /-- The velocity on the window of `b l`. -/
  cone_b : ∀ l t, |t - b l| ≤ 4 * η →
    |dot2 (y l) (deriv κ t) - 1| ≤ 1 / 8 ∧ |dot2 (x l) (deriv κ t)| ≤ 1 / 8
  /-- The orientation of the pair of covectors. -/
  up_iff : ∀ l, 0 < (if up l then 1 else -1 : ℝ) * cross2 (x l) (y l)
  /-- The curve runs counterclockwise on the window of `a l`. -/
  pos_a : ∀ l t, |t - a l| ≤ 4 * η → μ ≤ cross2 (κ t) (deriv κ t)
  /-- The curve runs counterclockwise on the window of `b l`. -/
  pos_b : ∀ l t, |t - b l| ≤ 4 * η → μ ≤ cross2 (κ t) (deriv κ t)
  /-- The projection of the piece around `a l` is far from the rest of the projection. -/
  sep : ∀ l t t', |t - a l| ≤ 2 * η → ¬ NearMod (3 * η) (a l) t' → ¬ NearMod (3 * η) (b l) t' →
    μ ≤ |κ t 0 - κ t' 0| + |κ t 1 - κ t' 1|
  /-- The double points are at pairwise different angles. -/
  angle : ∀ l l', l ≠ l' → cross2 (κ (a l)) (κ (a l')) ≠ 0

/-- **Bumps of the lenses.**  The functions `ζ l` are smooth and periodic with values in
`[0, 1]`, `ζ l` is `1` at `a l` and vanishes outside the window of half-width `η` of `a l`. -/
structure IsBumpSystem (ζ : Fin k → ℝ → ℝ) (a : Fin k → ℝ) (η : ℝ) : Prop where
  /-- The bumps are smooth. -/
  contDiff : ∀ l, ContDiff ℝ ∞ (ζ l)
  /-- The bumps are periodic. -/
  periodic : ∀ l t, ζ l (t + 2 * Real.pi) = ζ l t
  /-- A bump is `1` at its parameter. -/
  center : ∀ l, ζ l (a l) = 1
  /-- The bumps take values in the unit interval. -/
  mem_Icc : ∀ l t, ζ l t ∈ Set.Icc (0 : ℝ) 1
  /-- A bump vanishes outside its window. -/
  support : ∀ l t, ζ l t ≠ 0 → NearMod η (a l) t

end Vassiliev
