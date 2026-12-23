/-
The triangulations of membrane foams.
-/
import Canon.LinkPoly.FoamEvaluation.Diagram
import Canon.LinkPoly.FoamEvaluation.Slab
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Membranes: the data

Two webs may differ by a unit of flow around a convex quadrilateral: going round it, the segments
that run along gain one and those that run against lose one.  Then there is an elementary foam
from the one web to the other: walls over the segments of the first web up to the middle of the
slab, walls over those of the second web from there on, and in the middle plane a membrane of
thickness one that fills the quadrilateral.  Zips, unzips and their coloured forms are of this
kind, and so are cups and caps.

## Main definitions

* `GlFoam.IsSquareStep`: the two webs differ by a unit of flow around the quadrilateral.
* `GlFoam.membraneVertex`, `GlFoam.membraneLabel`, `GlFoam.rightHandNext`: the triangulation, its
  thicknesses and its cyclic orders.
-/

namespace GlFoam

open Triangulation

namespace PlaneWeb

open Classical in
/-- The thickness that a web carries from `p` straight to `q`, less what it carries back. -/
noncomputable def netFlow (Γ : PlaneWeb) (p q : ℝ × ℝ) : ℤ :=
  (∑ e ∈ Finset.univ.filter (fun e => Γ.tail e = p ∧ Γ.head e = q), (Γ.thickness e : ℤ)) -
    ∑ e ∈ Finset.univ.filter (fun e => Γ.tail e = q ∧ Γ.head e = p), (Γ.thickness e : ℤ)

end PlaneWeb

/-- The union of two webs, as directed segments. -/
def unionTail (Γ Γ' : PlaneWeb) : Fin Γ.numEdges ⊕ Fin Γ'.numEdges → ℝ × ℝ :=
  Sum.elim Γ.tail Γ'.tail

/-- The other ends of these segments. -/
def unionHead (Γ Γ' : PlaneWeb) : Fin Γ.numEdges ⊕ Fin Γ'.numEdges → ℝ × ℝ :=
  Sum.elim Γ.head Γ'.head

open Classical in
/-- The webs `Γ` and `Γ'` differ by a unit of flow around the convex quadrilateral `P`: `Γ'` has
one more along each of its sides in their cyclic direction.  Segments of the two webs coincide or
meet at most in common ends, none is run against by another, they meet the quadrilateral only in
its sides and corners, and at most three leave any point.  So each side is a segment of one of the
webs and the quadrilateral is a face of their union.  The two webs that
replace a crossing are drawn here as ladders, with the upright pieces along two sides of the inner
square, so that laid on each other they differ by one unit of flow round it; two resolutions of a
diagram stand in this relation around that square exactly when they differ by one step there and
nowhere else.

See more: khovanov-sl3-link-homology p.3
See more: khovanov-sl3-link-homology p.9
Convention: generalises webs differing as in Figure 10, drawn in ladder normal form: overlaid, they differ by one unit of flow round the square P between them; widened to any labels and to circle birth and death: P a convex face, its sides segments; segments meet only at ends, none opposed, valence at most 3. -/
structure IsSquareStep (Γ Γ' : PlaneWeb) (P : Fin 4 → ℝ × ℝ) : Prop where
  /-- The quadrilateral is convex. -/
  convex : (∀ j, 0 < det2 (P (j + 1) - P j) (P (j + 2) - P (j + 1))) ∨
    ∀ j, det2 (P (j + 1) - P j) (P (j + 2) - P (j + 1)) < 0
  /-- The flows differ by one around the quadrilateral. -/
  step : ∀ p q, Γ'.netFlow p q = Γ.netFlow p q +
    ((Finset.univ.filter fun j => P j = p ∧ P (j + 1) = q).card : ℤ) -
      (Finset.univ.filter fun j => P j = q ∧ P (j + 1) = p).card
  /-- Segments of the two webs coincide or meet at most in common ends. -/
  meet : ∀ x y, (unionTail Γ Γ' x = unionTail Γ Γ' y ∧ unionHead Γ Γ' x = unionHead Γ Γ' y) ∨
    segment ℝ (unionTail Γ Γ' x) (unionHead Γ Γ' x) ∩
        segment ℝ (unionTail Γ Γ' y) (unionHead Γ Γ' y) ⊆
      ({unionTail Γ Γ' x, unionHead Γ Γ' x} : Set (ℝ × ℝ)) ∩
        {unionTail Γ Γ' y, unionHead Γ Γ' y}
  /-- No segment runs against another. -/
  not_against : ∀ x y,
    ¬ (unionTail Γ Γ' x = unionHead Γ Γ' y ∧ unionHead Γ Γ' x = unionTail Γ Γ' y)
  /-- A segment is a side of the quadrilateral or meets it at most in its corners. -/
  quad : ∀ x,
    (∃ j, ({unionTail Γ Γ' x, unionHead Γ Γ' x} : Set (ℝ × ℝ)) = {P j, P (j + 1)}) ∨
      convexHull ℝ (Set.range P) ∩ segment ℝ (unionTail Γ Γ' x) (unionHead Γ Γ' x) ⊆
        Set.range P ∩ {unionTail Γ Γ' x, unionHead Γ Γ' x}
  /-- At most three segments leave a point. -/
  valence : ∀ p, Set.ncard {q | ∃ x, (unionTail Γ Γ' x = p ∧ unionHead Γ Γ' x = q) ∨
    (unionTail Γ Γ' x = q ∧ unionHead Γ Γ' x = p)} ≤ 3

/-- The number of triangles of a membrane foam: four over each segment of either web and four in
the quadrilateral. -/
abbrev membraneSize (Γ Γ' : PlaneWeb) : ℕ := Γ.numEdges * 4 + (Γ'.numEdges * 4 + 4)

/-- The triangles of a membrane foam from `Γ` to `Γ'`: the fans of the lower walls, those of the
upper walls, and the fan of the membrane about the centre of the quadrilateral. -/
noncomputable def membraneVertex (Γ Γ' : PlaneWeb) (P : Fin 4 → ℝ × ℝ) :
    Fin (membraneSize Γ Γ') → Fin 3 → (ℝ × ℝ) × ℝ :=
  Fin.append
    (fun i => collarFan (Γ.head (finProdFinEquiv.symm i).1) (Γ.tail (finProdFinEquiv.symm i).1)
      0 (1 / 2) (finProdFinEquiv.symm i).2)
    (Fin.append
      (fun i => collarFan (Γ'.tail (finProdFinEquiv.symm i).1)
        (Γ'.head (finProdFinEquiv.symm i).1) 1 (1 / 2) (finProdFinEquiv.symm i).2)
      fun j => ![(P j, 1 / 2), (P (j + 1), 1 / 2),
        ((1 / 4 : ℝ) • (P 0 + P 1 + P 2 + P 3), 1 / 2)])

/-- The thicknesses of the triangles of a membrane foam. -/
def membraneLabel (Γ Γ' : PlaneWeb) : Fin (membraneSize Γ Γ') → ℕ :=
  Fin.append (fun i => Γ.thickness (finProdFinEquiv.symm i).1)
    (Fin.append (fun i => Γ'.thickness (finProdFinEquiv.symm i).1) fun _ => 1)

open Classical in
/-- The cyclic order of the right-hand rule for a triangulation in space: along a binding, whose
direction is the sum of those of its three sides, the side met next when turning about it, and
the side itself elsewhere. -/
noncomputable def rightHandNext {T : ℕ} (vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ)
    (s : Fin T × Fin 3) : Fin T × Fin 3 :=
  if h : IsBinding vertex s ∧ ∃ s' s'', sidesAlong vertex s = {s, s', s''} ∧
      RightHandOrder (∑ x ∈ sidesAlong vertex s, (head vertex x - tail vertex x))
        (vertex s.1 (s.2 + 2) - head vertex s) (vertex s'.1 (s'.2 + 2) - head vertex s)
        (vertex s''.1 (s''.2 + 2) - head vertex s) then
    h.2.choose
  else s

end GlFoam
