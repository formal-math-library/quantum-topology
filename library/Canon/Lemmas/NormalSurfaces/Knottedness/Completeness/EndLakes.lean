/-
Lakes over which a surface runs parallel.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Basic
import Canon.Lemmas.NormalSurfaces.Knottedness.DiscLinks

/-!
# End lakes and end balls

Over an end lake a surface runs parallel: the rim of the lake is not crossed, the edges leaving it
are, and across each edge of the rim the nearest points on these edges are joined by an arc. So the
cell of the cut complex there is a prism between one sheet and the lake. End lakes on one side of
the surface are joined along their rims and across the glued regions at these. An end ball is a
piece of the surface with the curves beside such lakes and with pieces that they enclose: a disc
whose frontier runs along the sides beside the lakes and that meets the lakes in few arcs and
marks.

## Main definitions

* `PatternedComplex.Pattern.IsEndLake`: the surface runs parallel to the lake of a dart.
* `PatternedComplex.Pattern.IsEndLakes`: one component of end lakes, on one side.
* `PatternedComplex.Pattern.IsEndPoint`, `IsEndVertical`, `IsEndSide`: the points, the edge ends
  and the sides of the curves beside the lakes.
* `PatternedComplex.Pattern.IsEndBall`: the end balls.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} (P : C.Pattern) (s : Point P.count → Bool)

/-- The surface runs parallel to the lake of the dart: the rim is not crossed, the edges leaving
it are, and in the regions across the rim their nearest points are joined. -/
structure IsEndLake (e : Fin C.size) : Prop where
  /-- The region is a lake. -/
  kind_eq : C.kind e = .lake
  /-- The rim is not crossed. -/
  count_eq : ∀ d, C.SameRegion e d → P.count d = 0
  /-- The edges leaving the lake are crossed. -/
  count_pos : ∀ d, C.SameRegion e d → 0 < P.count (C.rot d)
  /-- The nearest points of two following edges are joined across the rim. -/
  arc_eq : ∀ d, C.SameRegion e d →
    ∀ (a : 0 < P.count (C.rot d)) (b : 0 < P.count (C.rot (C.next d))),
      P.arc ⟨C.rot d, ⟨0, a⟩⟩ = P.flipPoint ⟨C.rot (C.next d), ⟨0, b⟩⟩

/-- One step among end lakes: along the rim, or across the glued region at an edge of the rim. -/
def IsEndStep (e e' : Fin C.size) : Prop :=
  e' = C.next e ∨ (C.kind (C.flip e) = .glued ∧ e' = C.flip (C.glue (C.flip e)))

/-- One component of end lakes, given by the darts of their rims, with the surface crossing the
edges that leave them with the sign `b`. -/
structure IsEndLakes (b : Bool) (K : Finset (Fin C.size)) : Prop where
  /-- There is a lake. -/
  nonempty : K.Nonempty
  /-- They are end lakes. -/
  isEndLake : ∀ e ∈ K, P.IsEndLake e
  /-- They are whole regions. -/
  next_mem : ∀ e ∈ K, C.next e ∈ K
  /-- They are on one side of the surface. -/
  sign_eq : ∀ e ∈ K, ∀ a : 0 < P.count (C.rot e), s ⟨C.rot e, ⟨0, a⟩⟩ = b
  /-- No end lake lies across a glued region beside them. -/
  closed : ∀ e ∈ K, C.kind (C.flip e) = .glued → P.IsEndLake (C.flip (C.glue (C.flip e))) →
    C.flip (C.glue (C.flip e)) ∈ K
  /-- They are connected. -/
  connected : ∀ e ∈ K, ∀ e' ∈ K,
    Relation.EqvGen (fun x y => x ∈ K ∧ y ∈ K ∧ IsEndStep x y) e e'

variable (K : Finset (Fin C.size))

/-- A point of a curve beside one of the lakes: the nearest point on an edge that leaves it, seen
from either end. -/
def IsEndPoint (p : Point P.count) : Prop :=
  ∃ e ∈ K, ∃ a : 0 < P.count (C.rot e),
    p = ⟨C.rot e, ⟨0, a⟩⟩ ∨ p = P.flipPoint ⟨C.rot e, ⟨0, a⟩⟩

/-- The tail of the dart is the end of an edge leaving one of the lakes, at that lake. -/
def IsEndVertical (d : Fin C.size) : Prop :=
  ∃ e ∈ K, C.endSetoid (C.rot e) d

/-- The point is an end of a side that runs across a glued region beside one of the lakes. -/
def IsEndSide (p : Point P.count) : Prop :=
  ∃ e ∈ K, C.kind (C.flip e) = .glued ∧
    ∃ a : 0 < P.count (C.rot e),
      p = ⟨C.rot e, ⟨0, a⟩⟩ ∨ p = P.arc ⟨C.rot e, ⟨0, a⟩⟩

/-- An end ball: a disc of whole curves with the curves beside the lakes, whose frontier consists
of sides beside the lakes, the seams at the lakes being marked, and that meets the lakes in few
arcs and marks. -/
structure IsEndBall (b : Bool) (U : Point P.count → Prop) : Prop where
  /-- The lakes are one component of end lakes. -/
  isEndLakes : P.IsEndLakes s b K
  /-- Whole curves: the set follows the arcs. -/
  arc : ∀ p, U (P.arc p) ↔ U p
  /-- Whole curves: the set follows the flips. -/
  flip : ∀ p, U (P.flipPoint p) ↔ U p
  /-- The curves beside the lakes are in it. -/
  of_isEndPoint : ∀ p, P.IsEndPoint K p → U p
  /-- The piece is connected. -/
  connected : ∀ p q, U p → U q → Relation.EqvGen (P.IsPieceStep U) p q
  /-- The set has a frontier. -/
  exists_frontier : ∃ p, P.IsFrontier U p
  /-- The frontier runs beside the lakes. -/
  frontier : ∀ p, P.IsFrontier U p → P.IsEndSide K p
  /-- The open piece has Euler characteristic one. -/
  openEuler_eq : P.openEuler U = 1
  /-- The seams at the lakes are marked. -/
  full : ∀ e ∈ K, C.kind (C.flip e) = .lake → C.mark e = true
  /-- Few arcs in the lakes and few marks crossed. -/
  crossings_le : P.lakeEnds U + P.innerMarks U ≤ 3

variable {P s K}

/-- The end lake of a dart is that of every dart of its rim. -/
theorem IsEndLake.congr {e e' : Fin C.size} (h : P.IsEndLake e) (hee : C.SameRegion e e') :
    P.IsEndLake e' :=
  ⟨(C.kind_eq_of_sameRegion hee).trans h.kind_eq, fun d hd => h.count_eq d (hee.trans hd),
    fun d hd => h.count_pos d (hee.trans hd), fun d hd => h.arc_eq d (hee.trans hd)⟩

/-- The nearest point on an edge that leaves one of the lakes is one beside them. -/
theorem IsEndLakes.isEndPoint {b : Bool} (h : P.IsEndLakes s b K) {e : Fin C.size} (he : e ∈ K) :
    P.IsEndPoint K ⟨C.rot e, ⟨0, (h.isEndLake e he).count_pos e (Perm.SameCycle.refl _ _)⟩⟩ :=
  ⟨e, he, _, Or.inl rfl⟩

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
