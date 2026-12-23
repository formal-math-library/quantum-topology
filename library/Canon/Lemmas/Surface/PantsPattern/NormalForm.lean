/-
Taut colourings of a pair of pants: the normal form.
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Order.Lattice
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Function.Basic

/-!
# Taut colourings of a pair of pants

A pair of pants with one vertex on each of its three boundary curves `γ j`, `j : Fin 3`, is
cut into five triangles by six inner edges: the *front* edges `a j` and the *back* edges
`a' j`, where `a j` and `a' j` join the vertex of `γ j` to the vertex of `γ (j + 1)`.  The
triangles are the front triangle with the sides `a 0`, `a 1`, `a 2`, the back triangle with the
sides `a' 0`, `a' 1`, `a' 2`, and the three hole triangles with the sides `γ j`, `a j`, `a' j`.
Around the vertex of `γ j` the four inner edge ends are met in the order `a j`, `a (j - 1)`,
`a' (j - 1)`, `a' j`, from one end of `γ j` to the other, and five corners lie between them:
the first corner of the hole triangle `j`, a corner of the front triangle, the apex of the
hole triangle `j - 1`, a corner of the back triangle and the second corner of the hole
triangle `j`.

A system of disjoint arcs which are normal in the triangles is described by its numbers of
points on the edges.  This file is the arithmetic of these numbers, with no topology: the
numbers on `γ j` are `β j + β (j + 1)` with `β j ≥ 0` (for a system without arcs returning
to the curve they started from, `β j` is the number of arcs from `γ j` to `γ (j - 1)`), the
numbers on the inner edges are two functions `a a' : Fin 3 → ℤ`, and the numbers of arcs
around the five corners at a vertex are half the integers `holeCorner`, `frontCorner`,
`farCorner`.  The colouring is *taut* if at no vertex all five corners carry an arc, that is,
if no arc runs around a vertex from its boundary curve back to it.

The taut colourings are exactly the pairs `(frontNumber β o, backNumber β o)`, for
`o : Fin 3 → ℤ`: the integer `o j` records the position of the vertex of `γ j` among the end
points of the arcs on `γ j`.  Pushing the strand nearest to the vertex of `γ j` across that
vertex, from the first end of `γ j` to the second, replaces `o j` by `o j + 1`.

## Main definitions

* `Surface.PantsPattern.arcNumber`: the function `|v + clamp u| + dist (u, [0, μ])` of which
  all the edge numbers of the normal form are values.
* `Surface.PantsPattern.frontNumber`, `Surface.PantsPattern.backNumber`: the normal form.
* `Surface.PantsPattern.holeCorner`, `Surface.PantsPattern.frontCorner`,
  `Surface.PantsPattern.farCorner`: twice the numbers of arcs around the corners.
* `Surface.PantsPattern.IsTautColouring`: the taut colourings of the pair of pants.
* `Surface.PantsPattern.slideFront`, `Surface.PantsPattern.slideBack`: the colouring after the
  slide of the strand nearest to a vertex.

## Main statements

* `Surface.PantsPattern.isTautColouring_frontNumber_backNumber`: the normal form is a taut
  colouring.
* `Surface.PantsPattern.IsTautColouring.exists_frontNumber_backNumber`: every taut colouring
  is a normal form.
* `Surface.PantsPattern.frontNumber_update_add_one`,
  `Surface.PantsPattern.backNumber_update_add_one`: the slide at the vertex `j` adds one to
  `o j`; `frontNumber_update_sub_one`, `backNumber_update_sub_one`: the slide in the other
  direction.
* `Surface.PantsPattern.add_le_frontNumber`, `Surface.PantsPattern.add_le_backNumber` and
  their mirror images: the lower bounds of the edge numbers in terms of `o`, with equality
  when the first hole corners vanish (`forall_holeCorner_frontNumber_eq_zero_iff`,
  `frontNumber_eq_add`, `backNumber_eq_add`) or the second ones
  (`forall_holeCorner_backNumber_eq_zero_iff`, `frontNumber_eq_neg_add`,
  `backNumber_eq_neg_add`).
-/

namespace Surface

namespace PantsPattern

/-! ### The arc number -/

/-- The *arc number* `|v + clamp u| + dist (u, [0, μ])`, where `clamp u = max 0 (min u μ)` is
the point of the interval `[0, μ]` nearest to `u`.  With `u = o j`, `v = o (j + 1)` and
`μ = β (j + 1)` it is the number of points of the normal form with the offsets `o` on the
front edge `a j` of a pair of pants. -/
def arcNumber (u v μ : ℤ) : ℤ :=
  max (v + max 0 (min u μ)) (-(v + max 0 (min u μ))) + max (max (-u) (u - μ)) 0

/-- The three shapes of the arc number, according to the position of `u` relative to the
interval `[0, μ]`. -/
theorem arcNumber_cases (u v : ℤ) {μ : ℤ} (hμ : 0 ≤ μ) :
    u < 0 ∧ arcNumber u v μ = max v (-v) - u ∨
      0 ≤ u ∧ u ≤ μ ∧ arcNumber u v μ = max (v + u) (-(v + u)) ∨
        μ < u ∧ arcNumber u v μ = max (v + μ) (-(v + μ)) + (u - μ) := by
  unfold arcNumber
  omega

/-- The arc number has the parity of `u + v`. -/
theorem arcNumber_emod_two (u v : ℤ) {μ : ℤ} (hμ : 0 ≤ μ) :
    arcNumber u v μ % 2 = (u + v) % 2 := by
  unfold arcNumber
  omega

/-- The arc number is at least `u + v`. -/
theorem add_le_arcNumber (u v : ℤ) {μ : ℤ} (hμ : 0 ≤ μ) : u + v ≤ arcNumber u v μ := by
  unfold arcNumber
  omega

/-- The arc number is at least `-(u + v)`. -/
theorem neg_add_le_arcNumber (u v : ℤ) {μ : ℤ} (hμ : 0 ≤ μ) : -(u + v) ≤ arcNumber u v μ := by
  unfold arcNumber
  omega

/-- The arc number of two nonnegative integers is their sum. -/
theorem arcNumber_eq_add {u v μ : ℤ} (hμ : 0 ≤ μ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    arcNumber u v μ = u + v := by
  unfold arcNumber
  omega

/-- The arc number of two nonpositive integers is minus their sum. -/
theorem arcNumber_eq_neg_add {u v μ : ℤ} (hμ : 0 ≤ μ) (hu : u ≤ 0) (hv : v ≤ 0) :
    arcNumber u v μ = -(u + v) := by
  unfold arcNumber
  omega

/-- Adding one to the first argument changes the arc number by one: it goes down exactly as
long as `u` is below the threshold `max 0 (min (-v) μ)`. -/
theorem arcNumber_add_one_left (u v : ℤ) {μ : ℤ} (hμ : 0 ≤ μ) :
    arcNumber (u + 1) v μ = arcNumber u v μ + if u < max 0 (min (-v) μ) then -1 else 1 := by
  have h1 := arcNumber_cases u v hμ
  have h2 := arcNumber_cases (u + 1) v hμ
  omega

/-- Adding one to the second argument changes the arc number by one: it goes down exactly as
long as `v + max 0 (min u μ)` is negative. -/
theorem arcNumber_add_one_right (u v : ℤ) {μ : ℤ} (hμ : 0 ≤ μ) :
    arcNumber u (v + 1) μ = arcNumber u v μ + if v + max 0 (min u μ) < 0 then -1 else 1 := by
  have h1 := arcNumber_cases u v hμ
  have h2 := arcNumber_cases u (v + 1) hμ
  omega

/-- The arc number and the arc number of the mirror image `(-u - b, -v - b')`: this is the
formula for twice the first corner number of a hole triangle of the normal form. -/
theorem arcNumber_add_sub_arcNumber_neg (u v : ℤ) {b b' : ℤ} (hb : 0 ≤ b) (hb' : 0 ≤ b') :
    arcNumber u v b' + (b + b') - arcNumber (-u - b) (-v - b') b' =
      2 * max 0 (min (max 0 (min (-v) b') - u) (b + b')) := by
  have h1 := arcNumber_cases u v hb'
  have h2 := arcNumber_cases (-u - b) (-v - b') hb'
  omega

/-- The arc number and the arc number of the mirror image add up to at least `b + b'`: the
apex corner number of a hole triangle of the normal form is nonnegative. -/
theorem le_arcNumber_add_arcNumber_neg (u v : ℤ) {b b' : ℤ} (hb : 0 ≤ b) (hb' : 0 ≤ b') :
    b + b' ≤ arcNumber u v b' + arcNumber (-u - b) (-v - b') b' := by
  have h1 := arcNumber_cases u v hb'
  have h2 := arcNumber_cases (-u - b) (-v - b') hb'
  omega

/-- When `v + max 0 (min u b')` is negative, the apex corner number of a hole triangle of the
normal form is positive exactly when `v` is below the threshold `-max 0 (min (u + b + b') b')`. -/
theorem lt_arcNumber_add_arcNumber_neg_iff (u v : ℤ) {b b' : ℤ} (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (h : v + max 0 (min u b') < 0) :
    b + b' < arcNumber u v b' + arcNumber (-u - b) (-v - b') b' ↔
      v < -max 0 (min (u + b + b') b') := by
  have h1 := arcNumber_cases u v hb'
  have h2 := arcNumber_cases (-u - b) (-v - b') hb'
  omega

/-- The arc number of `u`, `v` is at least `|v| - u`, and larger exactly when `u` is above the
threshold `max 0 (min (-v) μ)`. -/
private theorem abs_sub_le_arcNumber (u v : ℤ) {μ : ℤ} (hμ : 0 ≤ μ) :
    max v (-v) - u ≤ arcNumber u v μ ∧
      (max v (-v) - u < arcNumber u v μ ↔ max 0 (min (-v) μ) < u) := by
  rcases arcNumber_cases u v hμ with ⟨h1, e1⟩ | ⟨h1, h1', e1⟩ | ⟨h1, e1⟩ <;> omega

/-- The arc number of `w`, `u` is `|w| + u` plus twice the negative part of
`u + max 0 (min w μ)`. -/
private theorem arcNumber_eq_abs_add (w u : ℤ) {μ : ℤ} (hμ : 0 ≤ μ) :
    arcNumber w u μ = max w (-w) + u + 2 * max 0 (-(u + max 0 (min w μ))) := by
  rcases arcNumber_cases w u hμ with ⟨h1, e1⟩ | ⟨h1, h1', e1⟩ | ⟨h1, e1⟩ <;> omega

/-- The arc number of `v`, `w` is at most `|v| + |w|`, and smaller only for positive `v` and
negative `w`. -/
private theorem arcNumber_le_abs_add_abs (v w : ℤ) {μ : ℤ} (hμ : 0 ≤ μ) :
    arcNumber v w μ ≤ max v (-v) + max w (-w) ∧
      (arcNumber v w μ < max v (-v) + max w (-w) → 0 < v ∧ w < 0) := by
  rcases arcNumber_cases v w hμ with ⟨h1, e1⟩ | ⟨h1, h1', e1⟩ | ⟨h1, e1⟩ <;> omega

/-- The triangle inequality of the three arc numbers around a cycle `u`, `v`, `w`: the corner
numbers of the front triangle of the normal form are nonnegative. -/
theorem arcNumber_le_add (u v w : ℤ) {b b' b'' : ℤ} (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (hb'' : 0 ≤ b'') : arcNumber v w b'' ≤ arcNumber u v b' + arcNumber w u b := by
  have s1 := (abs_sub_le_arcNumber u v hb').1
  have s2 := arcNumber_eq_abs_add w u hb
  have s3 := (arcNumber_le_abs_add_abs v w hb'').1
  have h : 0 ≤ max 0 (-(u + max 0 (min w b))) := le_max_left _ _
  generalize max 0 (-(u + max 0 (min w b))) = m at s2 h
  generalize max v (-v) = av at s1 s2 s3
  generalize max w (-w) = aw at s2 s3
  omega

/-- When `u` is below the threshold `max 0 (min (-v) b')`, the triangle inequality of the arc
numbers is strict exactly when `u + max 0 (min w b)` is negative. -/
theorem arcNumber_lt_add_iff_of_lt (u v w : ℤ) {b b' b'' : ℤ} (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (hb'' : 0 ≤ b'') (h : u < max 0 (min (-v) b')) :
    arcNumber v w b'' < arcNumber u v b' + arcNumber w u b ↔ u + max 0 (min w b) < 0 := by
  obtain ⟨s1, s1'⟩ := abs_sub_le_arcNumber u v hb'
  have s2 := arcNumber_eq_abs_add w u hb
  obtain ⟨s3, s3'⟩ := arcNumber_le_abs_add_abs v w hb''
  have e1 : arcNumber u v b' = max v (-v) - u := by omega
  constructor
  · intro hlt
    by_contra hn
    have hm : max 0 (-(u + max 0 (min w b))) = 0 := by omega
    rw [hm] at s2
    have h3 := s3' (by omega)
    omega
  · intro hneg
    have hm : 0 < max 0 (-(u + max 0 (min w b))) := by omega
    generalize max 0 (-(u + max 0 (min w b))) = m at s2 hm
    generalize max v (-v) = av at s1 s2 s3 e1
    generalize max w (-w) = aw at s2 s3
    omega

/-- When `u + max 0 (min w b)` is positive, the triangle inequality of the arc numbers is
strict exactly when `u` is above the threshold `max 0 (min (-v) b')`. -/
theorem arcNumber_lt_add_iff_of_pos (u v w : ℤ) {b b' b'' : ℤ} (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (hb'' : 0 ≤ b'') (h : 0 < u + max 0 (min w b)) :
    arcNumber v w b'' < arcNumber u v b' + arcNumber w u b ↔ max 0 (min (-v) b') < u := by
  obtain ⟨s1, s1'⟩ := abs_sub_le_arcNumber u v hb'
  have s2 := arcNumber_eq_abs_add w u hb
  obtain ⟨s3, s3'⟩ := arcNumber_le_abs_add_abs v w hb''
  have hm : max 0 (-(u + max 0 (min w b))) = 0 := by omega
  rw [hm] at s2
  rw [← s1']
  constructor
  · intro hlt
    by_contra hn
    have h3 := s3' (by omega)
    exact hn (s1'.2 (by omega))
  · intro h1
    generalize max v (-v) = av at s1 s2 s3 h1
    generalize max w (-w) = aw at s2 s3
    omega

/-! ### Colourings of a pair of pants -/

/-- In `Fin 3`, `j + 1 + 1 = j + 2`. -/
private theorem add_one_add_one (j : Fin 3) : j + 1 + 1 = j + 2 := by revert j; decide

/-- In `Fin 3`, `j + 1 + 2 = j`. -/
private theorem add_one_add_two (j : Fin 3) : j + 1 + 2 = j := by revert j; decide

/-- In `Fin 3`, `j + 2 + 1 = j`. -/
private theorem add_two_add_one (j : Fin 3) : j + 2 + 1 = j := by revert j; decide

/-- In `Fin 3`, `j + 2 + 2 = j + 1`. -/
private theorem add_two_add_two (j : Fin 3) : j + 2 + 2 = j + 1 := by revert j; decide

/-- In `Fin 3`, `j + 1 ≠ j`. -/
private theorem add_one_ne (j : Fin 3) : j + 1 ≠ j := by revert j; decide

/-- In `Fin 3`, `j + 2 ≠ j`. -/
private theorem add_two_ne (j : Fin 3) : j + 2 ≠ j := by revert j; decide

/-- In `Fin 3`, `j + 1 ≠ j + 2`. -/
private theorem add_one_ne_add_two (j : Fin 3) : j + 1 ≠ j + 2 := by revert j; decide

/-- The three elements of `Fin 3` are `j`, `j + 1` and `j + 2`. -/
private theorem eq_or_eq_add (i j : Fin 3) : i = j ∨ i = j + 1 ∨ i = j + 2 := by
  revert i j; decide

variable (β : Fin 3 → ℤ)

/-- The numbers of points of the normal form with the offsets `o` on the front edges `a j` of
a pair of pants whose boundary curves carry `β j + β (j + 1)` points. -/
def frontNumber (o : Fin 3 → ℤ) (j : Fin 3) : ℤ :=
  arcNumber (o j) (o (j + 1)) (β (j + 1))

/-- The offsets of the mirror image of the normal form with the offsets `o`: the reflection
which exchanges the front and the back of the pair of pants, and the two ends of every
boundary curve. -/
def mirrorOffset (o : Fin 3 → ℤ) (j : Fin 3) : ℤ :=
  -o j - β j

/-- The numbers of points of the normal form with the offsets `o` on the back edges `a' j`:
the front numbers of the mirror image. -/
def backNumber (o : Fin 3 → ℤ) : Fin 3 → ℤ :=
  frontNumber β (mirrorOffset β o)

/-- Twice the number of arcs around the first corner of the hole triangle `j`, between the
boundary curve `γ j` and the front edge `a j`, for the numbers `a`, `a'` of points on the front
and back edges.  With `a` and `a'` exchanged it is twice the number of arcs around the second
corner, between the back edge `a' j` and `γ j`. -/
def holeCorner (a a' : Fin 3 → ℤ) (j : Fin 3) : ℤ :=
  a j + (β j + β (j + 1)) - a' j

/-- Twice the number of arcs around the corner of the front triangle at the vertex of `γ j`,
between the front edges `a j` and `a (j - 1)`; for the back edges, the same for the back
triangle. -/
def frontCorner (a : Fin 3 → ℤ) (j : Fin 3) : ℤ :=
  a j + a (j + 2) - a (j + 1)

/-- Twice the number of arcs around the apex of the hole triangle `j - 1`, the corner between
the edges `a (j - 1)` and `a' (j - 1)` at the vertex of `γ j`. -/
def farCorner (a a' : Fin 3 → ℤ) (j : Fin 3) : ℤ :=
  a (j + 2) + a' (j + 2) - (β (j + 2) + β j)

/-- The numbers `a`, `a'` of points on the front and back edges are a *taut colouring* of the
pair of pants whose boundary curves carry `β j + β (j + 1)` points: the corner numbers of the
five triangles are nonnegative integers, and at no vertex all five corners carry an arc. -/
structure IsTautColouring (a a' : Fin 3 → ℤ) : Prop where
  hole_nonneg : ∀ j, 0 ≤ holeCorner β a a' j
  hole_nonneg' : ∀ j, 0 ≤ holeCorner β a' a j
  far_nonneg : ∀ j, 0 ≤ farCorner β a a' j
  front_nonneg : ∀ j, 0 ≤ frontCorner a j
  back_nonneg : ∀ j, 0 ≤ frontCorner a' j
  hole_even : ∀ j, Even (holeCorner β a a' j)
  front_even : ∀ j, Even (frontCorner a j)
  back_even : ∀ j, Even (frontCorner a' j)
  taut : ∀ j, ¬(0 < holeCorner β a a' j ∧ 0 < frontCorner a j ∧ 0 < farCorner β a a' j ∧
    0 < frontCorner a' j ∧ 0 < holeCorner β a' a j)

/-- The numbers of points on the front edges after the slide at the vertex of `γ j`: the
strand nearest to the vertex which crosses the first end of `γ j` is pushed across the vertex.
It runs around the first corners at the vertex as long as they carry arcs; the edge ends which
it crossed lose a point and the other edge ends at the vertex win one. -/
def slideFront (a a' : Fin 3 → ℤ) (j i : Fin 3) : ℤ :=
  if i = j then a j + if 0 < holeCorner β a a' j then -1 else 1
  else if i = j + 2 then
    a (j + 2) + if 0 < holeCorner β a a' j ∧ 0 < frontCorner a j then -1 else 1
  else a i

/-- The numbers of points on the back edges after the slide at the vertex of `γ j`. -/
def slideBack (a a' : Fin 3 → ℤ) (j i : Fin 3) : ℤ :=
  if i = j then
    a' j + if 0 < holeCorner β a a' j ∧ 0 < frontCorner a j ∧ 0 < farCorner β a a' j ∧
      0 < frontCorner a' j then -1 else 1
  else if i = j + 2 then
    a' (j + 2) + if 0 < holeCorner β a a' j ∧ 0 < frontCorner a j ∧ 0 < farCorner β a a' j
      then -1 else 1
  else a' i

variable {β}

/-! ### The corners of the normal form -/

section NormalForm

variable (o : Fin 3 → ℤ) (j : Fin 3)

/-- The front number of the normal form on the edge `a (j + 1)`. -/
private theorem frontNumber_add_one :
    frontNumber β o (j + 1) = arcNumber (o (j + 1)) (o (j + 2)) (β (j + 2)) := by
  rw [frontNumber, add_one_add_one]

/-- The front number of the normal form on the edge `a (j + 2)`. -/
private theorem frontNumber_add_two :
    frontNumber β o (j + 2) = arcNumber (o (j + 2)) (o j) (β j) := by
  rw [frontNumber, add_two_add_one]

/-- The back number of the normal form on the edge `a' j`. -/
private theorem backNumber_self :
    backNumber β o j = arcNumber (-o j - β j) (-o (j + 1) - β (j + 1)) (β (j + 1)) := rfl

/-- The back number of the normal form on the edge `a' (j + 1)`. -/
private theorem backNumber_add_one :
    backNumber β o (j + 1) =
      arcNumber (-o (j + 1) - β (j + 1)) (-o (j + 2) - β (j + 2)) (β (j + 2)) := by
  rw [backNumber, frontNumber_add_one]; rfl

/-- The back number of the normal form on the edge `a' (j + 2)`. -/
private theorem backNumber_add_two :
    backNumber β o (j + 2) = arcNumber (-o (j + 2) - β (j + 2)) (-o j - β j) (β j) := by
  rw [backNumber, frontNumber_add_two]; rfl

/-- The mirror image of the mirror image is the normal form itself. -/
theorem mirrorOffset_mirrorOffset : mirrorOffset β (mirrorOffset β o) = o := by
  funext i
  simp [mirrorOffset]

/-- The back numbers of the mirror image are the front numbers. -/
theorem backNumber_mirrorOffset : backNumber β (mirrorOffset β o) = frontNumber β o := by
  rw [backNumber, mirrorOffset_mirrorOffset]

/-- The mirror image of the offsets with `o j` lowered by one: the mirror image with its
value at `j` raised by one. -/
private theorem mirrorOffset_update_sub_one :
    mirrorOffset β (Function.update o j (o j - 1)) =
      Function.update (mirrorOffset β o) j (mirrorOffset β o j + 1) := by
  funext i
  by_cases h : i = j
  · subst h
    simp only [mirrorOffset, Function.update_self]
    ring
  · simp only [mirrorOffset, Function.update_of_ne h]

variable (hβ : ∀ j, 0 ≤ β j)
include hβ

/-- Twice the first corner number of the hole triangle `j` of the normal form. -/
theorem holeCorner_frontNumber_backNumber :
    holeCorner β (frontNumber β o) (backNumber β o) j =
      2 * max 0 (min (max 0 (min (-o (j + 1)) (β (j + 1))) - o j) (β j + β (j + 1))) := by
  rw [holeCorner, backNumber_self, frontNumber]
  exact arcNumber_add_sub_arcNumber_neg (o j) (o (j + 1)) (hβ j) (hβ (j + 1))

/-- Twice the second corner number of the hole triangle `j` of the normal form. -/
theorem holeCorner_backNumber_frontNumber :
    holeCorner β (backNumber β o) (frontNumber β o) j =
      2 * (β j + β (j + 1)) -
        2 * max 0 (min (max 0 (min (-o (j + 1)) (β (j + 1))) - o j) (β j + β (j + 1))) := by
  have h := holeCorner_frontNumber_backNumber o j hβ
  rw [holeCorner] at h ⊢
  omega

/-- Below the first threshold, the front corner of the normal form at the vertex `j` carries
an arc exactly below the second threshold. -/
private theorem frontCorner_frontNumber_pos_iff
    (h : o j < max 0 (min (-o (j + 1)) (β (j + 1)))) :
    0 < frontCorner (frontNumber β o) j ↔ o j + max 0 (min (o (j + 2)) (β j)) < 0 := by
  rw [frontCorner, frontNumber_add_one, frontNumber_add_two, frontNumber]
  have := arcNumber_lt_add_iff_of_lt (o j) (o (j + 1)) (o (j + 2)) (hβ j) (hβ (j + 1))
    (hβ (j + 2)) h
  omega

/-- Below the second threshold, the apex corner of the normal form at the vertex `j` carries
an arc exactly below the third threshold. -/
private theorem farCorner_frontNumber_backNumber_pos_iff
    (h : o j + max 0 (min (o (j + 2)) (β j)) < 0) :
    0 < farCorner β (frontNumber β o) (backNumber β o) j ↔
      0 < -o j - β j + max 0 (min (-o (j + 2) - β (j + 2)) (β j)) := by
  rw [farCorner, frontNumber_add_two, backNumber_add_two]
  have := lt_arcNumber_add_arcNumber_neg_iff (o (j + 2)) (o j) (hβ (j + 2)) (hβ j) h
  have := hβ j
  omega

/-- Below the third threshold, the back corner of the normal form at the vertex `j` carries an
arc exactly below the fourth threshold. -/
private theorem frontCorner_backNumber_pos_iff
    (h : 0 < -o j - β j + max 0 (min (-o (j + 2) - β (j + 2)) (β j))) :
    0 < frontCorner (backNumber β o) j ↔
      max 0 (min (o (j + 1) + β (j + 1)) (β (j + 1))) < -o j - β j := by
  rw [frontCorner, backNumber_add_one, backNumber_add_two, backNumber_self]
  have := arcNumber_lt_add_iff_of_pos (-o j - β j) (-o (j + 1) - β (j + 1))
    (-o (j + 2) - β (j + 2)) (hβ j) (hβ (j + 1)) (hβ (j + 2)) h
  have e : -(-o (j + 1) - β (j + 1)) = o (j + 1) + β (j + 1) := by ring
  rw [e] at this
  omega

variable (hn : ∀ j, 0 < β j + β (j + 1))
include hn

/-- The first corner of the hole triangle `j` of the normal form carries an arc exactly when
`o j` is below the first threshold. -/
theorem holeCorner_frontNumber_backNumber_pos_iff :
    0 < holeCorner β (frontNumber β o) (backNumber β o) j ↔
      o j < max 0 (min (-o (j + 1)) (β (j + 1))) := by
  rw [holeCorner_frontNumber_backNumber o j hβ]
  have := hn j
  omega

/-- The second corner of the hole triangle `j` of the normal form carries an arc exactly when
`o j` is above the last threshold. -/
theorem holeCorner_backNumber_frontNumber_pos_iff :
    0 < holeCorner β (backNumber β o) (frontNumber β o) j ↔
      max 0 (min (-o (j + 1)) (β (j + 1))) - (β j + β (j + 1)) < o j := by
  rw [holeCorner_backNumber_frontNumber o j hβ]
  have := hn j
  omega

/-- The first two corners of the normal form at the vertex `j` carry arcs exactly when `o j`
is below the second threshold. -/
theorem holeCorner_pos_and_frontCorner_pos_iff :
    0 < holeCorner β (frontNumber β o) (backNumber β o) j ∧
        0 < frontCorner (frontNumber β o) j ↔
      o j + max 0 (min (o (j + 2)) (β j)) < 0 := by
  have h1 := holeCorner_frontNumber_backNumber_pos_iff o j hβ hn
  have h2 := frontCorner_frontNumber_pos_iff o j hβ
  have := hβ j
  have := hβ (j + 1)
  constructor
  · rintro ⟨h, h'⟩
    exact (h2 (h1.1 h)).1 h'
  · intro h
    have h3 : o j < max 0 (min (-o (j + 1)) (β (j + 1))) := by omega
    exact ⟨h1.2 h3, (h2 h3).2 h⟩

/-- The first three corners of the normal form at the vertex `j` carry arcs exactly when `o j`
is below the third threshold. -/
theorem holeCorner_pos_and_farCorner_pos_iff :
    0 < holeCorner β (frontNumber β o) (backNumber β o) j ∧
        0 < frontCorner (frontNumber β o) j ∧
          0 < farCorner β (frontNumber β o) (backNumber β o) j ↔
      0 < -o j - β j + max 0 (min (-o (j + 2) - β (j + 2)) (β j)) := by
  have h1 := holeCorner_pos_and_frontCorner_pos_iff o j hβ hn
  have h2 := farCorner_frontNumber_backNumber_pos_iff o j hβ
  have := hβ j
  have := hβ (j + 2)
  constructor
  · rintro ⟨h, h', h''⟩
    exact (h2 (h1.1 ⟨h, h'⟩)).1 h''
  · intro h
    have h3 : o j + max 0 (min (o (j + 2)) (β j)) < 0 := by omega
    exact ⟨(h1.2 h3).1, (h1.2 h3).2, (h2 h3).2 h⟩

/-- The first four corners of the normal form at the vertex `j` carry arcs exactly when `o j`
is below the fourth threshold. -/
theorem holeCorner_pos_and_backCorner_pos_iff :
    0 < holeCorner β (frontNumber β o) (backNumber β o) j ∧
        0 < frontCorner (frontNumber β o) j ∧
          0 < farCorner β (frontNumber β o) (backNumber β o) j ∧
            0 < frontCorner (backNumber β o) j ↔
      max 0 (min (o (j + 1) + β (j + 1)) (β (j + 1))) < -o j - β j := by
  have h1 := holeCorner_pos_and_farCorner_pos_iff o j hβ hn
  have h2 := frontCorner_backNumber_pos_iff o j hβ
  have := hβ j
  have := hβ (j + 2)
  constructor
  · rintro ⟨h, h', h'', h'''⟩
    exact (h2 (h1.1 ⟨h, h', h''⟩)).1 h'''
  · intro h
    have h3 : 0 < -o j - β j + max 0 (min (-o (j + 2) - β (j + 2)) (β j)) := by omega
    exact ⟨(h1.2 h3).1, (h1.2 h3).2.1, (h1.2 h3).2.2, (h2 h3).2 h⟩

omit o j in
/-- **The normal form is a taut colouring.**  For nonnegative `β` with positive numbers
`β j + β (j + 1)` of points on the boundary curves, and any offsets `o`, the front and back
numbers of the normal form are a taut colouring of the pair of pants. -/
theorem isTautColouring_frontNumber_backNumber (o : Fin 3 → ℤ) :
    IsTautColouring β (frontNumber β o) (backNumber β o) where
  hole_nonneg j := by
    rw [holeCorner_frontNumber_backNumber o j hβ]
    omega
  hole_nonneg' j := by
    rw [holeCorner_backNumber_frontNumber o j hβ]
    have := hn j
    omega
  far_nonneg j := by
    rw [farCorner, frontNumber_add_two, backNumber_add_two]
    have := le_arcNumber_add_arcNumber_neg (o (j + 2)) (o j) (hβ (j + 2)) (hβ j)
    omega
  front_nonneg j := by
    rw [frontCorner, frontNumber_add_one, frontNumber_add_two, frontNumber]
    have := arcNumber_le_add (o j) (o (j + 1)) (o (j + 2)) (hβ j) (hβ (j + 1)) (hβ (j + 2))
    omega
  back_nonneg j := by
    rw [frontCorner, backNumber_add_one, backNumber_add_two, backNumber_self]
    have := arcNumber_le_add (-o j - β j) (-o (j + 1) - β (j + 1)) (-o (j + 2) - β (j + 2))
      (hβ j) (hβ (j + 1)) (hβ (j + 2))
    omega
  hole_even j := by
    rw [Int.even_iff, holeCorner, backNumber_self, frontNumber]
    have := arcNumber_emod_two (o j) (o (j + 1)) (hβ (j + 1))
    have := arcNumber_emod_two (-o j - β j) (-o (j + 1) - β (j + 1)) (hβ (j + 1))
    omega
  front_even j := by
    rw [Int.even_iff, frontCorner, frontNumber_add_one, frontNumber_add_two, frontNumber]
    have := arcNumber_emod_two (o j) (o (j + 1)) (hβ (j + 1))
    have := arcNumber_emod_two (o (j + 1)) (o (j + 2)) (hβ (j + 2))
    have := arcNumber_emod_two (o (j + 2)) (o j) (hβ j)
    omega
  back_even j := by
    rw [Int.even_iff, frontCorner, backNumber_add_one, backNumber_add_two, backNumber_self]
    have := arcNumber_emod_two (-o j - β j) (-o (j + 1) - β (j + 1)) (hβ (j + 1))
    have := arcNumber_emod_two (-o (j + 1) - β (j + 1)) (-o (j + 2) - β (j + 2)) (hβ (j + 2))
    have := arcNumber_emod_two (-o (j + 2) - β (j + 2)) (-o j - β j) (hβ j)
    omega
  taut j := by
    rintro ⟨h0, h1, h2, h3, h4⟩
    have p4 := (holeCorner_pos_and_backCorner_pos_iff o j hβ hn).1 ⟨h0, h1, h2, h3⟩
    have p5 := (holeCorner_backNumber_frontNumber_pos_iff o j hβ hn).1 h4
    have := hβ j
    have := hβ (j + 1)
    omega

/-! ### The slide on the normal form -/

/-- **The slide adds one to the offset: front edges.**  The front numbers of the normal form
with `o j` raised by one are those of the normal form with the offsets `o` after the slide at
the vertex `j`. -/
theorem frontNumber_update_add_one :
    frontNumber β (Function.update o j (o j + 1)) =
      slideFront β (frontNumber β o) (backNumber β o) j := by
  funext i
  rcases eq_or_eq_add i j with rfl | rfl | rfl
  · rw [slideFront, if_pos rfl, frontNumber, Function.update_self,
      Function.update_of_ne (add_one_ne i), arcNumber_add_one_left _ _ (hβ (i + 1)), frontNumber]
    simp only [holeCorner_frontNumber_backNumber_pos_iff o i hβ hn]
  · rw [slideFront, if_neg (add_one_ne j), if_neg (add_one_ne_add_two j), frontNumber_add_one,
      frontNumber_add_one, Function.update_of_ne (add_one_ne j),
      Function.update_of_ne (add_two_ne j)]
  · rw [slideFront, if_neg (add_two_ne j), if_pos rfl, frontNumber_add_two,
      frontNumber_add_two, Function.update_self, Function.update_of_ne (add_two_ne j),
      arcNumber_add_one_right _ _ (hβ j)]
    simp only [holeCorner_pos_and_frontCorner_pos_iff o j hβ hn]

/-- **The slide adds one to the offset: back edges.**  The back numbers of the normal form
with `o j` raised by one are those of the normal form with the offsets `o` after the slide at
the vertex `j`. -/
theorem backNumber_update_add_one :
    backNumber β (Function.update o j (o j + 1)) =
      slideBack β (frontNumber β o) (backNumber β o) j := by
  funext i
  rcases eq_or_eq_add i j with rfl | rfl | rfl
  · rw [slideBack, if_pos rfl, backNumber_self, backNumber_self, Function.update_self,
      Function.update_of_ne (add_one_ne i)]
    have key := arcNumber_add_one_left (-o i - β i - 1) (-o (i + 1) - β (i + 1)) (hβ (i + 1))
    have e1 : -o i - β i - 1 + 1 = -o i - β i := by ring
    have e2 : -(o i + 1) - β i = -o i - β i - 1 := by ring
    have e3 : -(-o (i + 1) - β (i + 1)) = o (i + 1) + β (i + 1) := by ring
    rw [e1, e3] at key
    rw [e2]
    have p4 := holeCorner_pos_and_backCorner_pos_iff o i hβ hn
    split_ifs at key ⊢ <;> omega
  · rw [slideBack, if_neg (add_one_ne j), if_neg (add_one_ne_add_two j), backNumber_add_one,
      backNumber_add_one, Function.update_of_ne (add_one_ne j),
      Function.update_of_ne (add_two_ne j)]
  · rw [slideBack, if_neg (add_two_ne j), if_pos rfl, backNumber_add_two,
      backNumber_add_two, Function.update_self, Function.update_of_ne (add_two_ne j)]
    have key := arcNumber_add_one_right (-o (j + 2) - β (j + 2)) (-o j - β j - 1) (hβ j)
    have e1 : -o j - β j - 1 + 1 = -o j - β j := by ring
    have e2 : -(o j + 1) - β j = -o j - β j - 1 := by ring
    rw [e1] at key
    rw [e2]
    have p3 := holeCorner_pos_and_farCorner_pos_iff o j hβ hn
    split_ifs at key ⊢ <;> omega

/-- **The slide in the other direction lowers the offset: front edges.**  The front numbers of
the normal form with `o j` lowered by one are obtained from the normal form with the offsets
`o` by the slide at the vertex `j` with the front and the back exchanged, that is, by the slide
of the strand nearest to the vertex which crosses the second end of the boundary curve. -/
theorem frontNumber_update_sub_one :
    frontNumber β (Function.update o j (o j - 1)) =
      slideBack β (backNumber β o) (frontNumber β o) j := by
  have h := backNumber_update_add_one (mirrorOffset β o) j hβ hn
  rwa [← mirrorOffset_update_sub_one, backNumber_mirrorOffset, backNumber_mirrorOffset] at h

/-- **The slide in the other direction lowers the offset: back edges.** -/
theorem backNumber_update_sub_one :
    backNumber β (Function.update o j (o j - 1)) =
      slideFront β (backNumber β o) (frontNumber β o) j := by
  have h := frontNumber_update_add_one (mirrorOffset β o) j hβ hn
  rwa [← mirrorOffset_update_sub_one, backNumber_mirrorOffset] at h

end NormalForm

/-! ### Every taut colouring is a normal form -/

section Exhaustion

/-- The conditions of a taut colouring on the nine numbers `β j`, `a j`, `a' j`, written out
for the indices `j`, `j + 1`, `j + 2`: the form in which linear arithmetic decides them. -/
private def IsTautKernel (b0 b1 b2 x0 x1 x2 y0 y1 y2 : ℤ) : Prop :=
  (0 ≤ x0 + (b0 + b1) - y0 ∧ 0 ≤ x1 + (b1 + b2) - y1 ∧ 0 ≤ x2 + (b2 + b0) - y2) ∧
  (0 ≤ y0 + (b0 + b1) - x0 ∧ 0 ≤ y1 + (b1 + b2) - x1 ∧ 0 ≤ y2 + (b2 + b0) - x2) ∧
  (0 ≤ x2 + y2 - (b2 + b0) ∧ 0 ≤ x0 + y0 - (b0 + b1) ∧ 0 ≤ x1 + y1 - (b1 + b2)) ∧
  (0 ≤ x0 + x2 - x1 ∧ 0 ≤ x1 + x0 - x2 ∧ 0 ≤ x2 + x1 - x0) ∧
  (0 ≤ y0 + y2 - y1 ∧ 0 ≤ y1 + y0 - y2 ∧ 0 ≤ y2 + y1 - y0) ∧
  ((x0 + (b0 + b1) - y0) % 2 = 0 ∧ (x1 + (b1 + b2) - y1) % 2 = 0 ∧
    (x2 + (b2 + b0) - y2) % 2 = 0) ∧
  ((x0 + x2 - x1) % 2 = 0 ∧ (y0 + y2 - y1) % 2 = 0) ∧
  ¬(0 < x0 + (b0 + b1) - y0 ∧ 0 < x0 + x2 - x1 ∧ 0 < x2 + y2 - (b2 + b0) ∧
    0 < y0 + y2 - y1 ∧ 0 < y0 + (b0 + b1) - x0) ∧
  ¬(0 < x1 + (b1 + b2) - y1 ∧ 0 < x1 + x0 - x2 ∧ 0 < x0 + y0 - (b0 + b1) ∧
    0 < y1 + y0 - y2 ∧ 0 < y1 + (b1 + b2) - x1) ∧
  ¬(0 < x2 + (b2 + b0) - y2 ∧ 0 < x2 + x1 - x0 ∧ 0 < x1 + y1 - (b1 + b2) ∧
    0 < y2 + y1 - y0 ∧ 0 < y2 + (b2 + b0) - x2)

section Kernel

variable {b0 b1 b2 x0 x1 x2 y0 y1 y2 : ℤ}

/-- The slide of a strand which runs around no corner keeps the conditions of a taut
colouring. -/
private theorem kernel_slide_zero (k : IsTautKernel b0 b1 b2 x0 x1 x2 y0 y1 y2)
    (h0 : ¬0 < x0 + (b0 + b1) - y0) :
    IsTautKernel b0 b1 b2 (x0 + 1) x1 (x2 + 1) (y0 + 1) y1 (y2 + 1) := by
  unfold IsTautKernel at k ⊢
  omega

/-- The slide of a strand which runs around one corner keeps the conditions of a taut
colouring. -/
private theorem kernel_slide_one (k : IsTautKernel b0 b1 b2 x0 x1 x2 y0 y1 y2)
    (h0 : 0 < x0 + (b0 + b1) - y0) (h1 : ¬0 < x0 + x2 - x1) :
    IsTautKernel b0 b1 b2 (x0 - 1) x1 (x2 + 1) (y0 + 1) y1 (y2 + 1) := by
  unfold IsTautKernel at k ⊢
  omega

/-- The slide of a strand which runs around two corners keeps the conditions of a taut
colouring. -/
private theorem kernel_slide_two (k : IsTautKernel b0 b1 b2 x0 x1 x2 y0 y1 y2)
    (h0 : 0 < x0 + (b0 + b1) - y0) (h1 : 0 < x0 + x2 - x1) (h2 : ¬0 < x2 + y2 - (b2 + b0)) :
    IsTautKernel b0 b1 b2 (x0 - 1) x1 (x2 - 1) (y0 + 1) y1 (y2 + 1) := by
  unfold IsTautKernel at k ⊢
  omega

/-- The slide of a strand which runs around three corners keeps the conditions of a taut
colouring. -/
private theorem kernel_slide_three (k : IsTautKernel b0 b1 b2 x0 x1 x2 y0 y1 y2)
    (h0 : 0 < x0 + (b0 + b1) - y0) (h1 : 0 < x0 + x2 - x1) (h2 : 0 < x2 + y2 - (b2 + b0))
    (h3 : ¬0 < y0 + y2 - y1) :
    IsTautKernel b0 b1 b2 (x0 - 1) x1 (x2 - 1) (y0 + 1) y1 (y2 - 1) := by
  unfold IsTautKernel at k ⊢
  omega

/-- The slide of a strand which runs around four corners keeps the conditions of a taut
colouring. -/
private theorem kernel_slide_four (k : IsTautKernel b0 b1 b2 x0 x1 x2 y0 y1 y2)
    (h0 : 0 < x0 + (b0 + b1) - y0) (h1 : 0 < x0 + x2 - x1) (h2 : 0 < x2 + y2 - (b2 + b0))
    (h3 : 0 < y0 + y2 - y1) :
    IsTautKernel b0 b1 b2 (x0 - 1) x1 (x2 - 1) (y0 - 1) y1 (y2 - 1) := by
  unfold IsTautKernel at k ⊢
  omega

end Kernel

variable {a a' : Fin 3 → ℤ}

/-- The conditions of a taut colouring, written out at the indices `j`, `j + 1`, `j + 2`. -/
private theorem IsTautColouring.kernel (h : IsTautColouring β a a') (j : Fin 3) :
    IsTautKernel (β j) (β (j + 1)) (β (j + 2)) (a j) (a (j + 1)) (a (j + 2))
      (a' j) (a' (j + 1)) (a' (j + 2)) := by
  have h1 := h.hole_nonneg j
  have h2 := h.hole_nonneg (j + 1)
  have h3 := h.hole_nonneg (j + 2)
  have h4 := h.hole_nonneg' j
  have h5 := h.hole_nonneg' (j + 1)
  have h6 := h.hole_nonneg' (j + 2)
  have h7 := h.far_nonneg j
  have h8 := h.far_nonneg (j + 1)
  have h9 := h.far_nonneg (j + 2)
  have h10 := h.front_nonneg j
  have h11 := h.front_nonneg (j + 1)
  have h12 := h.front_nonneg (j + 2)
  have h13 := h.back_nonneg j
  have h14 := h.back_nonneg (j + 1)
  have h15 := h.back_nonneg (j + 2)
  have h16 := h.hole_even j
  have h17 := h.hole_even (j + 1)
  have h18 := h.hole_even (j + 2)
  have h19 := h.front_even j
  have h20 := h.back_even j
  have h21 := h.taut j
  have h22 := h.taut (j + 1)
  have h23 := h.taut (j + 2)
  simp only [holeCorner, frontCorner, farCorner, add_one_add_one, add_one_add_two,
    add_two_add_one, add_two_add_two] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  simp only [holeCorner, frontCorner, add_one_add_one, add_one_add_two,
    add_two_add_one, add_two_add_two, Int.even_iff] at h13 h14 h15 h16 h17 h18 h19 h20
  simp only [holeCorner, frontCorner, farCorner, add_one_add_one, add_one_add_two,
    add_two_add_one, add_two_add_two] at h21 h22 h23
  exact ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, ⟨h7, h8, h9⟩, ⟨h10, h11, h12⟩, ⟨h13, h14, h15⟩,
    ⟨h16, h17, h18⟩, ⟨h19, h20⟩, h21, h22, h23⟩

/-- The conditions written out at the indices `j`, `j + 1`, `j + 2` make a taut colouring. -/
private theorem isTautColouring_of_kernel (j : Fin 3)
    (h : IsTautKernel (β j) (β (j + 1)) (β (j + 2)) (a j) (a (j + 1)) (a (j + 2))
      (a' j) (a' (j + 1)) (a' (j + 2))) : IsTautColouring β a a' := by
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, ⟨h7, h8, h9⟩, ⟨h10, h11, h12⟩, ⟨h13, h14, h15⟩,
    ⟨h16, h17, h18⟩, ⟨h19, h20⟩, h21, h22, h23⟩ := h
  constructor <;> intro i <;> rcases eq_or_eq_add i j with rfl | rfl | rfl <;>
    simp only [holeCorner, frontCorner, farCorner, add_one_add_one, add_one_add_two,
      add_two_add_one, add_two_add_two, Int.even_iff] <;> first | with_reducible assumption | omega

/-- The five cases of the slide at the vertex `j`, by the number of corners around which the
strand runs: the numbers of points after the slide. -/
private theorem slide_cases (β a a' : Fin 3 → ℤ) (j : Fin 3) :
    slideFront β a a' j (j + 1) = a (j + 1) ∧ slideBack β a a' j (j + 1) = a' (j + 1) ∧
      (¬0 < holeCorner β a a' j ∧ slideFront β a a' j j = a j + 1 ∧
          slideFront β a a' j (j + 2) = a (j + 2) + 1 ∧
          slideBack β a a' j (j + 2) = a' (j + 2) + 1 ∧ slideBack β a a' j j = a' j + 1 ∨
        0 < holeCorner β a a' j ∧ ¬0 < frontCorner a j ∧ slideFront β a a' j j = a j - 1 ∧
          slideFront β a a' j (j + 2) = a (j + 2) + 1 ∧
          slideBack β a a' j (j + 2) = a' (j + 2) + 1 ∧ slideBack β a a' j j = a' j + 1 ∨
        0 < holeCorner β a a' j ∧ 0 < frontCorner a j ∧ ¬0 < farCorner β a a' j ∧
          slideFront β a a' j j = a j - 1 ∧ slideFront β a a' j (j + 2) = a (j + 2) - 1 ∧
          slideBack β a a' j (j + 2) = a' (j + 2) + 1 ∧ slideBack β a a' j j = a' j + 1 ∨
        0 < holeCorner β a a' j ∧ 0 < frontCorner a j ∧ 0 < farCorner β a a' j ∧
          ¬0 < frontCorner a' j ∧
          slideFront β a a' j j = a j - 1 ∧ slideFront β a a' j (j + 2) = a (j + 2) - 1 ∧
          slideBack β a a' j (j + 2) = a' (j + 2) - 1 ∧ slideBack β a a' j j = a' j + 1 ∨
        0 < holeCorner β a a' j ∧ 0 < frontCorner a j ∧ 0 < farCorner β a a' j ∧
          0 < frontCorner a' j ∧
          slideFront β a a' j j = a j - 1 ∧ slideFront β a a' j (j + 2) = a (j + 2) - 1 ∧
          slideBack β a a' j (j + 2) = a' (j + 2) - 1 ∧ slideBack β a a' j j = a' j - 1) := by
  have e1 : slideFront β a a' j j = a j + if 0 < holeCorner β a a' j then -1 else 1 := by
    rw [slideFront, if_pos rfl]
  have e2 : slideFront β a a' j (j + 2) =
      a (j + 2) + if 0 < holeCorner β a a' j ∧ 0 < frontCorner a j then -1 else 1 := by
    rw [slideFront, if_neg (add_two_ne j), if_pos rfl]
  have e3 : slideBack β a a' j (j + 2) = a' (j + 2) +
      if 0 < holeCorner β a a' j ∧ 0 < frontCorner a j ∧ 0 < farCorner β a a' j
        then -1 else 1 := by
    rw [slideBack, if_neg (add_two_ne j), if_pos rfl]
  have e4 : slideBack β a a' j j = a' j + if 0 < holeCorner β a a' j ∧ 0 < frontCorner a j ∧
      0 < farCorner β a a' j ∧ 0 < frontCorner a' j then -1 else 1 := by
    rw [slideBack, if_pos rfl]
  refine ⟨by rw [slideFront, if_neg (add_one_ne j), if_neg (add_one_ne_add_two j)],
    by rw [slideBack, if_neg (add_one_ne j), if_neg (add_one_ne_add_two j)], ?_⟩
  split_ifs at e1 e2 e3 e4 <;> omega

/-- **The slide of a taut colouring is a taut colouring.** -/
theorem IsTautColouring.slide (h : IsTautColouring β a a') (j : Fin 3) :
    IsTautColouring β (slideFront β a a' j) (slideBack β a a' j) := by
  apply isTautColouring_of_kernel j
  have k := h.kernel j
  obtain ⟨e1, e2, hc⟩ := slide_cases β a a' j
  rw [e1, e2]
  simp only [holeCorner, frontCorner, farCorner] at hc
  rcases hc with ⟨c0, f0, f2, g2, g0⟩ | ⟨c0, c1, f0, f2, g2, g0⟩ | ⟨c0, c1, c2, f0, f2, g2, g0⟩ |
      ⟨c0, c1, c2, c3, f0, f2, g2, g0⟩ | ⟨c0, c1, c2, c3, f0, f2, g2, g0⟩ <;>
    rw [f0, f2, g2, g0]
  · exact kernel_slide_zero k c0
  · exact kernel_slide_one k c0 c1
  · exact kernel_slide_two k c0 c1 c2
  · exact kernel_slide_three k c0 c1 c2 c3
  · exact kernel_slide_four k c0 c1 c2 c3

/-- **The slide in the other direction undoes the slide.**  For a taut colouring of a pair of
pants with points on every boundary curve, the slide at the vertex `j` followed by the slide
at `j` with the front and the back exchanged gives the colouring back. -/
theorem IsTautColouring.slideBack_slide (h : IsTautColouring β a a')
    (hn : ∀ j, 0 < β j + β (j + 1)) (j : Fin 3) :
    slideBack β (slideBack β a a' j) (slideFront β a a' j) j = a ∧
      slideFront β (slideBack β a a' j) (slideFront β a a' j) j = a' := by
  have k := h.kernel j
  have hnj := hn j
  obtain ⟨e1, e2, hc⟩ := slide_cases β a a' j
  unfold IsTautKernel at k
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, t1, -, -⟩ := k
  simp only [holeCorner, frontCorner, farCorner] at hc
  generalize slideFront β a a' j = b at *
  generalize slideBack β a a' j = b' at *
  suffices key : ∀ i, slideBack β b' b j i = a i ∧ slideFront β b' b j i = a' i from
    ⟨funext fun i => (key i).1, funext fun i => (key i).2⟩
  intro i
  rcases eq_or_eq_add i j with rfl | rfl | rfl
  · simp only [slideBack, slideFront, if_true, holeCorner, frontCorner, farCorner]
    omega
  · simp only [slideBack, slideFront, if_neg (add_one_ne j), if_neg (add_one_ne_add_two j)]
    exact ⟨e1, e2⟩
  · simp only [slideBack, slideFront, if_neg (add_two_ne j), if_true, holeCorner, frontCorner,
      farCorner]
    omega

/-- A sum over `Fin 3`, started at `j`. -/
private theorem sum_three (f : Fin 3 → ℤ) (j : Fin 3) :
    f 0 + f 1 + f 2 = f j + f (j + 1) + f (j + 2) := by
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  · rfl
  · simp only [Fin.isValue, Fin.reduceAdd]
    ring
  · simp only [Fin.isValue, Fin.reduceAdd]
    ring

/-- The slide at a vertex whose first hole corner carries an arc lowers three times the sum of
the front numbers minus the sum of the back numbers. -/
private theorem IsTautColouring.slide_lt {j : Fin 3} (hj : 0 < holeCorner β a a' j) :
    3 * (slideFront β a a' j 0 + slideFront β a a' j 1 + slideFront β a a' j 2) -
        (slideBack β a a' j 0 + slideBack β a a' j 1 + slideBack β a a' j 2) <
      3 * (a 0 + a 1 + a 2) - (a' 0 + a' 1 + a' 2) := by
  rw [sum_three _ j, sum_three (slideBack β a a' j) j, sum_three a j, sum_three a' j]
  obtain ⟨e1, e2, hc⟩ := slide_cases β a a' j
  rw [e1, e2]
  rcases hc with ⟨c0, f0, f2, g2, g0⟩ | ⟨c0, c1, f0, f2, g2, g0⟩ |
    ⟨c0, c1, c2, f0, f2, g2, g0⟩ | ⟨c0, c1, c2, c3, f0, f2, g2, g0⟩ |
    ⟨c0, c1, c2, c3, f0, f2, g2, g0⟩ <;> omega

/-- The quantity which the slides lower is bounded below. -/
private theorem IsTautColouring.potential_nonneg (h : IsTautColouring β a a') :
    0 ≤ 3 * (a 0 + a 1 + a 2) - (a' 0 + a' 1 + a' 2) + 2 * (β 0 + β 1 + β 2) := by
  have h1 := h.hole_nonneg 0
  have h2 := h.hole_nonneg 1
  have h3 := h.hole_nonneg 2
  have h4 := h.far_nonneg 0
  have h5 := h.far_nonneg 1
  have h6 := h.far_nonneg 2
  simp only [holeCorner, farCorner, Fin.isValue, Fin.reduceAdd] at h1 h2 h3 h4 h5 h6
  omega

/-- A taut colouring whose first hole corners carry no arc is the normal form whose offsets
are the corner numbers of the front triangle. -/
private theorem IsTautColouring.exists_of_holeCorner_le (hβ : ∀ j, 0 ≤ β j)
    (h : IsTautColouring β a a') (hU : ∀ j, holeCorner β a a' j ≤ 0) :
    ∃ o, a = frontNumber β o ∧ a' = backNumber β o := by
  have ho : ∀ i, 0 ≤ frontCorner a i / 2 := fun i => Int.ediv_nonneg (h.front_nonneg i) (by simp)
  refine ⟨fun i => frontCorner a i / 2, funext fun i => ?_, funext fun i => ?_⟩
  · have k := h.kernel i
    unfold IsTautKernel at k
    rw [frontNumber, arcNumber_eq_add (hβ (i + 1)) (ho i) (ho (i + 1))]
    simp only [frontCorner, add_one_add_one, add_one_add_two]
    omega
  · have k := h.kernel i
    unfold IsTautKernel at k
    have hi := hU i
    have h1 := ho i
    have h2 := ho (i + 1)
    have h3 := hβ i
    have h4 := hβ (i + 1)
    rw [backNumber_self, arcNumber_eq_neg_add (hβ (i + 1)) (by omega) (by omega)]
    simp only [frontCorner, holeCorner, add_one_add_one, add_one_add_two] at hi ⊢
    omega

/-- Every taut colouring is a normal form: the induction on the quantity which the slides
lower. -/
private theorem IsTautColouring.exists_aux (hβ : ∀ j, 0 ≤ β j)
    (hn : ∀ j, 0 < β j + β (j + 1)) (N : ℕ) : ∀ a a' : Fin 3 → ℤ, IsTautColouring β a a' →
      3 * (a 0 + a 1 + a 2) - (a' 0 + a' 1 + a' 2) + 2 * (β 0 + β 1 + β 2) < N →
      ∃ o, a = frontNumber β o ∧ a' = backNumber β o := by
  induction N with
  | zero =>
    intro a a' h hN
    have := h.potential_nonneg
    omega
  | succ N ih =>
    intro a a' h hN
    by_cases hU : ∀ j, holeCorner β a a' j ≤ 0
    · exact h.exists_of_holeCorner_le hβ hU
    · simp only [not_forall, not_le] at hU
      obtain ⟨j, hj⟩ := hU
      have hlt := IsTautColouring.slide_lt hj
      obtain ⟨o, ho, ho'⟩ := ih _ _ (h.slide j) (by push_cast at hN ⊢; omega)
      obtain ⟨hb, hb'⟩ := h.slideBack_slide hn j
      refine ⟨Function.update o j (o j - 1), ?_, ?_⟩
      · rw [frontNumber_update_sub_one o j hβ hn, ← ho, ← ho', hb]
      · rw [backNumber_update_sub_one o j hβ hn, ← ho, ← ho', hb']

/-- **Every taut colouring is a normal form.**  For nonnegative `β` with positive numbers
`β j + β (j + 1)` of points on the boundary curves, the numbers of a taut colouring on the
front and back edges are the front and back numbers of the normal form of some offsets `o`. -/
theorem IsTautColouring.exists_frontNumber_backNumber (hβ : ∀ j, 0 ≤ β j)
    (hn : ∀ j, 0 < β j + β (j + 1)) (h : IsTautColouring β a a') :
    ∃ o, a = frontNumber β o ∧ a' = backNumber β o :=
  IsTautColouring.exists_aux hβ hn
    ((3 * (a 0 + a 1 + a 2) - (a' 0 + a' 1 + a' 2) + 2 * (β 0 + β 1 + β 2)).toNat + 1) a a' h
    (by have := h.potential_nonneg; omega)

end Exhaustion

/-! ### Bounds of the edge numbers -/

section Bounds

variable (o : Fin 3 → ℤ) (j : Fin 3) (hβ : ∀ j, 0 ≤ β j)
include hβ

/-- The front numbers of the normal form with nonnegative offsets. -/
theorem frontNumber_eq_add (ho : ∀ j, 0 ≤ o j) : frontNumber β o j = o j + o (j + 1) :=
  arcNumber_eq_add (hβ (j + 1)) (ho j) (ho (j + 1))

/-- The back numbers of the normal form with nonnegative offsets. -/
theorem backNumber_eq_add (ho : ∀ j, 0 ≤ o j) :
    backNumber β o j = o j + o (j + 1) + (β j + β (j + 1)) := by
  have h1 := ho j
  have h2 := ho (j + 1)
  have h3 := hβ j
  have h4 := hβ (j + 1)
  rw [backNumber_self, arcNumber_eq_neg_add h4 (by omega) (by omega)]
  ring

/-- The front numbers of the normal form with offsets `o j ≤ -β j`. -/
theorem frontNumber_eq_neg_add (ho : ∀ j, o j ≤ -β j) :
    frontNumber β o j = -(o j + o (j + 1)) := by
  have h1 := ho j
  have h2 := ho (j + 1)
  have h3 := hβ j
  have h4 := hβ (j + 1)
  exact arcNumber_eq_neg_add h4 (by omega) (by omega)

/-- The back numbers of the normal form with offsets `o j ≤ -β j`. -/
theorem backNumber_eq_neg_add (ho : ∀ j, o j ≤ -β j) :
    backNumber β o j = -(o j + o (j + 1) + (β j + β (j + 1))) := by
  have h1 := ho j
  have h2 := ho (j + 1)
  rw [backNumber_self, arcNumber_eq_add (hβ (j + 1)) (by omega) (by omega)]
  ring

/-- A lower bound of the front numbers of the normal form. -/
theorem add_le_frontNumber : o j + o (j + 1) ≤ frontNumber β o j :=
  add_le_arcNumber _ _ (hβ (j + 1))

/-- The mirror lower bound of the front numbers of the normal form. -/
theorem neg_add_le_frontNumber : -(o j + o (j + 1)) ≤ frontNumber β o j :=
  neg_add_le_arcNumber _ _ (hβ (j + 1))

/-- A lower bound of the back numbers of the normal form. -/
theorem add_le_backNumber : o j + o (j + 1) + (β j + β (j + 1)) ≤ backNumber β o j := by
  have h := neg_add_le_arcNumber (-o j - β j) (-o (j + 1) - β (j + 1)) (hβ (j + 1))
  rw [backNumber_self]
  omega

/-- The mirror lower bound of the back numbers of the normal form. -/
theorem neg_add_le_backNumber :
    -(o j + o (j + 1) + (β j + β (j + 1))) ≤ backNumber β o j := by
  have h := add_le_arcNumber (-o j - β j) (-o (j + 1) - β (j + 1)) (hβ (j + 1))
  rw [backNumber_self]
  omega

/-- The corner numbers of the front triangle of the normal form with nonnegative offsets are
the offsets. -/
theorem frontCorner_frontNumber (ho : ∀ j, 0 ≤ o j) :
    frontCorner (frontNumber β o) j = 2 * o j := by
  rw [frontCorner, frontNumber_eq_add o j hβ ho, frontNumber_eq_add o (j + 1) hβ ho,
    frontNumber_eq_add o (j + 2) hβ ho, add_one_add_one, add_two_add_one]
  ring

omit j

/-- **The first hole corners of the normal form carry no arc exactly when the offsets are
nonnegative.** -/
theorem forall_holeCorner_frontNumber_eq_zero_iff (hn : ∀ j, 0 < β j + β (j + 1)) :
    (∀ j, holeCorner β (frontNumber β o) (backNumber β o) j = 0) ↔ ∀ j, 0 ≤ o j := by
  constructor
  · intro h j
    have h1 := holeCorner_frontNumber_backNumber_pos_iff o j hβ hn
    have h2 := h j
    omega
  · intro h j
    rw [holeCorner, frontNumber_eq_add o j hβ h, backNumber_eq_add o j hβ h]
    ring

/-- **The second hole corners of the normal form carry no arc exactly when `o j ≤ -β j` for
all `j`.** -/
theorem forall_holeCorner_backNumber_eq_zero_iff (hn : ∀ j, 0 < β j + β (j + 1)) :
    (∀ j, holeCorner β (backNumber β o) (frontNumber β o) j = 0) ↔ ∀ j, o j ≤ -β j := by
  constructor
  · intro h j
    have h1 := holeCorner_backNumber_frontNumber_pos_iff o j hβ hn
    have h2 := h j
    have h3 := hβ j
    have h4 := hβ (j + 1)
    omega
  · intro h j
    rw [holeCorner, frontNumber_eq_neg_add o j hβ h, backNumber_eq_neg_add o j hβ h]
    ring

end Bounds

end PantsPattern

end Surface
