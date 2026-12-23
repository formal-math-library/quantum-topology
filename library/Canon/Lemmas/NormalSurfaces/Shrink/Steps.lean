/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Band
import Canon.Lemmas.NormalSurfaces.Pattern.Restrict
import Canon.Lemmas.NormalSurfaces.Shrink.Full

/-!
# The elementary steps by which the other side shrinks

Every move that shrinks the other side of a state to corner zones is taken apart into two kinds of
elementary steps.  A band joins two regions of one face, and it is asked that they are already
joined in the tetrahedron on that side; then the part removed from the other side is a ball that
meets the rest in a disc, or in two discs of different components.  A vanishing step colours a
component of the other side that consists of one gap of an edge.

## Main definitions

* `NormalSurfaces.State.IsVanishing`: a component on a single gap is coloured.
* `NormalSurfaces.State.Shrinks`: a chain of such steps.
* `NormalSurfaces.State.HasCornerZones`: the other side is left with zones at corners.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- A band shrinks the other side when its regions are joined in the tetrahedron on its side and,
if they are joined on the far side too, the two parts of the divided region of the other side end in
different components. -/
def IsShrinkingBand (Q Q' : State g N) : Prop :=
  ∃ f p r, IsBandAt Q Q' f p r ∧ Q.Conn f.1 p r ∧
    (Q.Conn (g.partner f).1 (p.map (g.vertexMap f)) (r.map (g.vertexMap f)) →
      ∀ x y, Q.dual.rel f x y → ¬ Q'.dual.rel f x y →
        ¬ Q'.dual.Linked (f.1, x) (f.1, y))

/-- `Q'` arises from `Q` by colouring a component of the other side, which on the boundary of
each tetrahedron consists of gaps of edges, none of them at a corner. -/
def IsVanishing (Q Q' : State g N) : Prop :=
  ∃ x : τ × Point N, x.2 ∉ Q.pts x.1 ∧
    (∀ t p, Q.dual.Linked x (t, p) → ∀ a, p.1 a ≠ N + 1) ∧
    (∀ t p q, Q.dual.Linked x (t, p) → Q.dual.Conn t p q →
      ∃ u v, (u = p ∧ v = q ∨ u = q ∧ v = p) ∧ Point.Between u u v ∧
        ∀ w, Point.Between u w v → Q.dual.Conn t u w) ∧
    ∃ (P : τ → Set (Point N)) (hP : IsGlueInvariant g P),
      (∀ t p, p ∈ P t ↔ Q.dual.Linked x (t, p) ∧ p ∉ Q.pts t) ∧ Q' = Q.fill P hP

/-- A chain of shrinking bands and vanishing steps leads from the first state to the second. -/
def Shrinks (Q Q' : State g N) : Prop :=
  Relation.ReflTransGen (fun R R' => IsShrinkingBand R R' ∨ IsVanishing R R') Q Q'

/-- The gap at the corner `a` contains `p`: `p` is off the face opposite `a`, and it and every point
between it and the corner are uncoloured. -/
def InCornerGap (Q : State g N) (t : τ) (a : Fin 4) (p : Point N) : Prop :=
  0 < p.1 a ∧ ∀ q, Point.Between (Point.corner N a) q p → q ∉ Q.pts t

/-- The other side consists of zones at corners: each uncoloured point lies in the gap at some
corner, and two points of one region lie in gaps at one corner. -/
def HasCornerZones (Q : State g N) : Prop :=
  (∀ t p, p ∉ Q.pts t → ∃ a, Q.InCornerGap t a p) ∧
    ∀ f p q, Q.dual.rel f p q → ∃ a, Q.InCornerGap f.1 a p ∧ Q.InCornerGap f.1 a q

end State

end NormalSurfaces
