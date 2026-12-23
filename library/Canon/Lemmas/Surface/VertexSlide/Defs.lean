/-
Sliding a strand of a normal curve across a vertex of a triangulation: the vocabulary.
-/
import Canon.Lemmas.Surface.IdealRealization.CuspChart
import Canon.Lemmas.Surface.NormalCurve.SideRank

/-!
# Slides across a vertex: itineraries and shifts

Let `side : F → Fin 3 → E` label the sides of a family of triangles glued in pairs, and let
`σ` be the permutation of the corners which sends a corner to the next one around its vertex
(`Surface.IdealRealization.cornerPerm`).  A system of disjoint arcs in the triangles, each
cutting off a corner, is described by its corner numbers `x f j`, the number of arcs around the
vertex `j` of the face `f`; the side `k` of `f` then carries `x f k + x f (k + 1)` points.

When the surface is the complement of the vertices in a closed surface, the strand nearest to
a vertex can be pushed across that vertex.  This file fixes the combinatorial vocabulary for
this move, for the lemmas of this directory.

A corner `q` also names an edge end at its vertex: the one at which the side `q.2` of the face
`q.1` starts, which lies between the corners `σ⁻¹ q` and `q`.

## Main definitions

* `Surface.IsItineraryStep side N P Q`: the arc which enters a face at the state `P` leaves it
  at the point which is the state `Q` of the next face.
* `Surface.stateRev side N P`: the point of the state `P`, seen from the other side of its edge.
* `Surface.IsSlideRun σ x c m`: the innermost arcs in the corners `c, σ c, …, σ^(m-1) c` form a
  run which can be slid across the vertex.
* `Surface.slideShift σ c m`: the change of the number of points near each edge end.
* `Surface.slideOld`, `Surface.slideOut`, `Surface.slideNew`: the states of the strand before
  and after the slide.
* `Surface.slideState σ c m P`: a state of the old numbers as a state of the new numbers.
-/

noncomputable section

namespace Surface

open IdealRealization

variable {F E : Type*}

/-- A *state* `(f, k, r)` stands for the point of rank `r` on the side `k` of the face `f`, at
which a curve enters `f`.  The relation `IsItineraryStep side N P Q` says that the arc of the
face `P.1` which starts at the state `P` ends, by the forced pairing of the numbers `N P.1` of
points on the three sides, at the point which is the state `Q` of the face on the other side of
the edge: the two sides are different sides with the same label, and the ranks of the point on
them add up to the number of points minus one. -/
def IsItineraryStep (side : F → Fin 3 → E) (N : F → Fin 3 → ℕ) (P Q : F × Fin 3 × ℕ) : Prop :=
  ∃ (b : Fin 3) (r' : ℕ), IsForcedPair (N P.1) P.2.1 P.2.2 b r' ∧ (Q.1, Q.2.1) ≠ (P.1, b) ∧
    side Q.1 Q.2.1 = side P.1 b ∧ Q.2.2 + r' + 1 = N P.1 b

/-- The point of the state `P`, as a state of the face on the other side of its edge: the
partner side, and the rank counted from the other end. -/
def stateRev (side : F → Fin 3 → E) (N : F → Fin 3 → ℕ) (P : F × Fin 3 × ℕ) : F × Fin 3 × ℕ :=
  ((partner side P.1 P.2.1).1, (partner side P.1 P.2.1).2, N P.1 P.2.1 - 1 - P.2.2)

/-- The corners `c, σ c, …, σ^(m-1) c` carry an innermost run of the corner numbers `x` which
can be slid across their vertex: the numbers are positive on these `m` corners and vanish on
the corners `σ⁻¹ c` and `σ^m c` before and after them; the run does not go all the way around
the vertex; an arc crosses the edge end `c` (for `m = 0` this is a condition: the arc around the
other end of that side in the face of `σ⁻¹ c`); and the arcs through which the strand enters
and leaves the run are not one and the same arc. -/
structure IsSlideRun (σ : Equiv.Perm (F × Fin 3)) (x : F → Fin 3 → ℕ) (c : F × Fin 3) (m : ℕ) :
    Prop where
  le : m + 2 ≤ Function.minimalPeriod σ c
  pos : ∀ i < m, 0 < x ((σ ^ i) c).1 ((σ ^ i) c).2
  zero_left : x (σ⁻¹ c).1 (σ⁻¹ c).2 = 0
  zero_right : x ((σ ^ m) c).1 ((σ ^ m) c).2 = 0
  pos_enter : 0 < x (σ⁻¹ c).1 ((σ⁻¹ c).2 + 2)
  ne : (σ ^ m) c ≠ ((σ⁻¹ c).1, (σ⁻¹ c).2 + 1)

open Classical in
/-- The shift of the edge end at which the side `q.2` of the face `q.1` starts, under the slide
of the run `c, σ c, …, σ^(m-1) c`: `-1` on the `m + 1` edge ends `c, σ c, …, σ^m c` which the
run crosses, `+1` on the other edge ends at the vertex, `0` elsewhere. -/
def slideShift (σ : Equiv.Perm (F × Fin 3)) (c : F × Fin 3) (m : ℕ) (q : F × Fin 3) : ℤ :=
  if ∃ i ≤ m, (σ ^ i) c = q then -1 else if σ.SameCycle c q then 1 else 0

/-- The states of the strand of a run before the slide: the state `0` is the entry into the
face of the corner `σ⁻¹ c` through the side opposite to the vertex, at the arc which leads to
the run; the state `i + 1` is the entry into the face of the corner `σ^i c` through the edge end
`σ^i c`, at the rank `0`. -/
def slideOld (σ : Equiv.Perm (F × Fin 3)) (x : F → Fin 3 → ℕ) (c : F × Fin 3) (i : ℕ) :
    F × Fin 3 × ℕ :=
  if i = 0 then ((σ⁻¹ c).1, (σ⁻¹ c).2 + 1, x (σ⁻¹ c).1 ((σ⁻¹ c).2 + 1))
  else (((σ ^ (i - 1)) c).1, ((σ ^ (i - 1)) c).2, 0)

/-- The state at which the strand of a run leaves the face of the corner `σ^m c` after the
run: the entry into the face beyond the side opposite to the vertex. -/
def slideOut (side : F → Fin 3 → E) (σ : Equiv.Perm (F × Fin 3)) (x : F → Fin 3 → ℕ)
    (c : F × Fin 3) (m : ℕ) : F × Fin 3 × ℕ :=
  ((partner side ((σ ^ m) c).1 (((σ ^ m) c).2 + 1)).1,
    (partner side ((σ ^ m) c).1 (((σ ^ m) c).2 + 1)).2, x ((σ ^ m) c).1 (((σ ^ m) c).2 + 2))

/-- The states of the strand after the slide, for `1 ≤ i` and `i + m + 1 ≤ d`, where `d` is
the number of corners at the vertex and `N'` are the new numbers of points on the sides: the
entry into the face of the corner `σ^(d - 1 - i) c` through the side which arrives at the
vertex, at the last rank. -/
def slideNew (σ : Equiv.Perm (F × Fin 3)) (N' : F → Fin 3 → ℕ) (c : F × Fin 3) (i : ℕ) :
    F × Fin 3 × ℕ :=
  (((σ ^ (Function.minimalPeriod σ c - 1 - i)) c).1,
    ((σ ^ (Function.minimalPeriod σ c - 1 - i)) c).2 + 2,
    N' ((σ ^ (Function.minimalPeriod σ c - 1 - i)) c).1
      (((σ ^ (Function.minimalPeriod σ c - 1 - i)) c).2 + 2) - 1)

/-- A state of the old numbers as a state of the new numbers: the same side, and the rank
moved by the shift of the edge end at which the side starts. -/
def slideState (σ : Equiv.Perm (F × Fin 3)) (c : F × Fin 3) (m : ℕ) (P : F × Fin 3 × ℕ) :
    F × Fin 3 × ℕ :=
  (P.1, P.2.1, ((P.2.2 : ℤ) + slideShift σ c m (P.1, P.2.1)).toNat)

end Surface
