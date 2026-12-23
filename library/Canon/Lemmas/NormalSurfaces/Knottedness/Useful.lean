/-
Trivial boundaries and useful patterned complexes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Pattern

/-!
# Useful boundary patterns

The arcs of a surface in the lakes cut the boundary into two colours, given on the gaps between the
places along the rims. A boundary is trivial when one colour is an open disc in which the marked
edges make no circle and have at most one branching vertex. A complex is useful when every disc
crossing the pattern at most three times has trivial boundary.

For the exterior of a polygon without marks this says that no disc spans the polygon, and it
passes from a complex cut along a surface to the complex itself.

## Main definitions

* `PatternedComplex.vertexSetoid`: the darts whose tails are one vertex of the complex.
* `PatternedComplex.Pattern.gapSetoid`: the gaps that are one segment of an edge of the complex.
* `PatternedComplex.Pattern.IsColouring`, `PatternedComplex.Pattern.IsTrivialSide`.
* `PatternedComplex.IsUseful`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

/-- The darts with one tail in the complex: round a corner of a cell, or after the reversed dart
of a glued region. -/
def vertexSetoid (C : PatternedComplex) : Setoid (Fin C.size) :=
  Relation.EqvGen.setoid fun d e => e = C.rot d ∨ (C.kind d = .glued ∧ e = C.next (C.glue d))

namespace Pattern

variable {C : PatternedComplex} (P : C.Pattern)

/-- The gap with number `i` on a dart, seen on a dart of the same edge running backwards. -/
def reverseGap (f : Perm (Fin C.size)) (hc : ∀ d, P.count (f d) = P.count d) (x : Place P.count) :
    Place P.count :=
  ⟨f x.1, ⟨P.count x.1 - x.2.1, by rw [hc]; omega⟩⟩

/-- The gaps (each named by the place before it) that are one segment of an edge of the complex. -/
def gapSetoid : Setoid (Place P.count) :=
  Relation.EqvGen.setoid fun x y =>
    y = P.reverseGap C.flip P.count_flip x ∨
      (C.glue x.1 ≠ x.1 ∧ y = P.reverseGap C.glue P.count_glue x)

/-- A colouring of the boundary off the arcs in the lakes: constant on segments and across
corners, changed at points, and equal at the two ends of the face beside an arc. -/
structure IsColouring (col : Place P.count → Bool) : Prop where
  /-- A segment has one colour. -/
  segment : ∀ x y, P.gapSetoid x y → col x = col y
  /-- The colour is unchanged round a corner of a lake. -/
  corner : ∀ d, C.kind d = .lake → col ⟨C.next d, 0⟩ = col ⟨d, Fin.last _⟩
  /-- The colour changes at a point. -/
  point : ∀ p : Point P.count, C.kind p.1 = .lake → col p.place = !col (P.gapBefore p)
  /-- A face has one colour on both sides of an arc bounding it. -/
  arc : ∀ p : Point P.count, C.kind p.1 = .lake → col (P.arc p).place = col (P.gapBefore p)

/-- The next gap along the rim of a face of a lake: past a corner, or along an arc. -/
def nextGap (x : Place P.count) : Place P.count :=
  if h : x.2.1 < P.count x.1 then (P.arc ⟨x.1, ⟨x.2.1, h⟩⟩).place else ⟨C.next x.1, 0⟩

/-- The gaps of lakes of the colour `true`. -/
def sideGaps (col : Place P.count → Bool) : Type :=
  {x : Place P.count // C.kind x.1 = .lake ∧ col x = true}

/-- The gaps bounding one face. -/
def faceSetoid : Setoid (Place P.count) :=
  Relation.EqvGen.setoid fun x y => y = P.nextGap x

/-- The colour `true` is an open disc: connected, and its inner vertices less its segments plus its
faces are one. -/
def IsDiscSide (col : Place P.count → Bool) : Prop :=
  (∀ x y : P.sideGaps col, Relation.EqvGen
    (fun a b : P.sideGaps col => P.gapSetoid a.1 b.1 ∨ P.faceSetoid a.1 b.1) x y) ∧
  (Nat.card (Quotient (C.vertexSetoid.comap
      (Subtype.val : {d // C.kind d = .lake ∧ col ⟨d, 0⟩ = true} → Fin C.size))) : ℤ) -
    Nat.card (Quotient (P.gapSetoid.comap (Subtype.val : P.sideGaps col → _))) +
    Nat.card (Quotient (P.faceSetoid.comap (Subtype.val : P.sideGaps col → _))) = 1

/-- The marked darts of the colour `true` at their tails. -/
def IsMarkedTail (col : Place P.count → Bool) (d : Fin C.size) : Prop :=
  C.mark d = true ∧ C.kind d = .lake ∧ col ⟨d, 0⟩ = true

/-- A vertex of the colour `true` where at least three marked edges meet. -/
def IsBranch (col : Place P.count → Bool) (d : Fin C.size) : Prop :=
  P.IsMarkedTail col d ∧
    3 ≤ Nat.card {e // P.IsMarkedTail col e ∧ C.vertexSetoid d e}

/-- The colour `true` is a disc in which the marked edges make no circle and branch at most at
one vertex. -/
structure IsTrivialSide (col : Place P.count → Bool) : Prop where
  /-- The colours are a colouring. -/
  isColouring : P.IsColouring col
  /-- The side is a disc. -/
  isDiscSide : P.IsDiscSide col
  /-- At most one vertex branches. -/
  branch_unique : ∀ d e, P.IsBranch col d → P.IsBranch col e → C.vertexSetoid d e
  /-- No marked circle lies in the side. -/
  no_circle : ∀ A : Set (Fin C.size),
    (∀ d ∈ A, P.IsMarkedTail col d ∧ P.count d = 0 ∧
      ∃ e ∈ A, e ≠ d ∧ P.gapSetoid ⟨d, 0⟩ ⟨e, 0⟩) →
    (∀ d ∈ A, Even (Nat.card {e // e ∈ A ∧ C.vertexSetoid d e})) → A = ∅

/-- The boundary of the surface is trivial: some side of it is. -/
def HasTrivialBoundary : Prop :=
  ∃ col, P.IsTrivialSide col

end Pattern

/-- Every disc that crosses the boundary pattern at most three times has trivial boundary. -/
def IsUseful (C : PatternedComplex) : Prop :=
  ∀ P : C.Pattern, P.IsDisc → P.crossings ≤ 3 → P.HasTrivialBoundary

end NormalSurfaces.Knottedness.PatternedComplex
