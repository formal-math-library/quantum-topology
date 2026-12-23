/-
Arcs of lifted curves of the once-punctured torus between the walls.
-/
import Canon.Lemmas.Skein.Punctured.Basic

/-!
# Arcs between the walls

The walls `x ∈ ℤ` and `y ∈ ℤ` cut a lifted curve which crosses them transversally into arcs, each
inside one closed unit square.  This file fixes the vocabulary for curves in normal position
(no arc returns to the wall it left), with the wall points at the parameters `k / N`, for the
kinds of their arcs, and for the boundary of the unit square.

## Main definitions

* `Skein.Punctured.IsVert`, `Skein.Punctured.IsHoriz`: the point of a parameter lies on a
  vertical wall, on a horizontal wall.
* `Skein.Punctured.IsNormal`: normal position with `N` wall points at the parameters `k / N`.
* `Skein.Punctured.IsVV`, `IsHH`, `IsAlpha`, `IsBeta`: the kinds of arcs: from a vertical wall
  to a vertical wall, from a horizontal wall to a horizontal wall, round a corner `(0, 0)` or
  `(1, 1)` of the square, round a corner `(1, 0)` or `(0, 1)`.
* `Skein.Punctured.arcCount`, `Skein.Punctured.pointCount`: numbers of arcs and of wall points
  of a kind in one period.
* `Skein.Punctured.cellOf`: the lower left corner of the unit square of a point.
* `Skein.Punctured.perimPoint`: the boundary of the unit square, run through counterclockwise.
-/

noncomputable section

namespace Skein.Punctured

/-- The point `c s` lies on a vertical wall `x ∈ ℤ`. -/
def IsVert (c : ℝ → ℝ × ℝ) (s : ℝ) : Prop :=
  ∃ m : ℤ, (c s).1 = m

/-- The point `c s` lies on a horizontal wall `y ∈ ℤ`. -/
def IsHoriz (c : ℝ → ℝ × ℝ) (s : ℝ) : Prop :=
  ∃ m : ℤ, (c s).2 = m

/-- The lifted simple closed curve `c`, advancing by `w`, is in **normal position** with `N`
wall points: it crosses the walls transversally, exactly at the parameters `k / N`, and has no
returning arc. -/
def IsNormal (N : ℕ) (c : ℝ → ℝ × ℝ) (w : ℤ × ℤ) : Prop :=
  0 < N ∧ IsPLoop c w ∧ IsTransverse c ∧ (∀ s, IsWall c s ↔ ∃ k : ℤ, s = k / N) ∧ ¬ HasReturn c

/-- The arc of `c` between the wall parameters `a` and `b` joins two vertical walls. -/
def IsVV (c : ℝ → ℝ × ℝ) (a b : ℝ) : Prop :=
  IsVert c a ∧ IsVert c b

/-- The arc of `c` between the wall parameters `a` and `b` joins two horizontal walls. -/
def IsHH (c : ℝ → ℝ × ℝ) (a b : ℝ) : Prop :=
  IsHoriz c a ∧ IsHoriz c b

/-- The arc of `c` between the wall parameters `a` and `b` joins a vertical and a horizontal
wall round a corner `(0, 0)` or `(1, 1)` of its unit square: seen from the point on the vertical
wall, the point on the horizontal wall lies to the right and below, or to the left and above. -/
def IsAlpha (c : ℝ → ℝ × ℝ) (a b : ℝ) : Prop :=
  (IsVert c a ∧ IsHoriz c b ∧ 0 < ((c b).1 - (c a).1) * ((c a).2 - (c b).2)) ∨
    (IsHoriz c a ∧ IsVert c b ∧ 0 < ((c a).1 - (c b).1) * ((c b).2 - (c a).2))

/-- The arc of `c` between the wall parameters `a` and `b` joins a vertical and a horizontal
wall round a corner `(1, 0)` or `(0, 1)` of its unit square: seen from the point on the vertical
wall, the point on the horizontal wall lies to the left and below, or to the right and above. -/
def IsBeta (c : ℝ → ℝ × ℝ) (a b : ℝ) : Prop :=
  (IsVert c a ∧ IsHoriz c b ∧ ((c b).1 - (c a).1) * ((c a).2 - (c b).2) < 0) ∨
    (IsHoriz c a ∧ IsVert c b ∧ ((c a).1 - (c b).1) * ((c b).2 - (c a).2) < 0)

open Classical in
/-- The number of the arcs of kind `P` among the `N` arcs from `k / N` to `(k + 1) / N`,
`0 ≤ k < N`. -/
def arcCount (N : ℕ) (P : ℝ → ℝ → Prop) : ℕ :=
  ((Finset.range N).filter fun k : ℕ => P ((k : ℝ) / N) (((k : ℝ) + 1) / N)).card

open Classical in
/-- The number of the parameters `k / N`, `0 ≤ k < N`, with the property `P`. -/
def pointCount (N : ℕ) (P : ℝ → Prop) : ℕ :=
  ((Finset.range N).filter fun k : ℕ => P ((k : ℝ) / N)).card

/-- The lower left corner of the unit square `[m, m + 1] × [j, j + 1]`, with `m` and `j`
integers, which contains the point `p`. -/
def cellOf (p : ℝ × ℝ) : ℝ × ℝ :=
  ((⌊p.1⌋ : ℝ), (⌊p.2⌋ : ℝ))

/-- The boundary of the unit square `[0, 1] × [0, 1]`, run through counterclockwise from the
corner `(0, 0)` at unit speed: the bottom side for `0 ≤ t ≤ 1`, the right side for `1 ≤ t ≤ 2`,
the top side for `2 ≤ t ≤ 3`, the left side for `3 ≤ t ≤ 4`; periodic of period `4`. -/
def perimPoint (t : ℝ) : ℝ × ℝ :=
  if t - 4 * ⌊t / 4⌋ ≤ 1 then (t - 4 * ⌊t / 4⌋, 0)
  else if t - 4 * ⌊t / 4⌋ ≤ 2 then (1, t - 4 * ⌊t / 4⌋ - 1)
  else if t - 4 * ⌊t / 4⌋ ≤ 3 then (3 - (t - 4 * ⌊t / 4⌋), 1)
  else (0, 4 - (t - 4 * ⌊t / 4⌋))

end Skein.Punctured
