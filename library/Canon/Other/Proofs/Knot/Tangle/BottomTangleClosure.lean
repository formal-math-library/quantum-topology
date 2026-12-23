import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Canon.Other.Proofs.Knot.Tangle.SlicedCode
import Canon.Other.Proofs.Knot.Tangle.StrandTrace

/-!
# Closures of bottom tangles

A bottom tangle closes up to a link by small arcs below the bottom line. Curls on these arcs
change the framings of the components, so one bottom tangle with a closure of framing zero and one
integer for each component describes a framed link.
-/

namespace Canon

open SlicedTangle

namespace BottomTangleDiagram

/-- The end points of an `n`-component bottom tangle. -/
abbrev bottomEnds (n : ℕ) : List (TangleEnd Unit) :=
  (List.replicate n [((), false), ((), true)]).flatten

/-- A curl on the right one of two neighbouring end points; it is positive if `pos` holds. -/
def curl (pos : Bool) : SlicedTangle Unit (NoCoupon Unit) (bottomEnds 1) (bottomEnds 1) :=
  ⟨[⟨[((), false), ((), true)], .cup ((), true), []⟩,
    ⟨[((), false)], .crossing ((), true) ((), true) pos, [((), false)]⟩,
    ⟨[((), false), ((), true)], .cap ((), true), []⟩], rfl, rfl, rfl, rfl⟩

/-- `m` equal curls one above the other. -/
def curls (pos : Bool) : ℕ → SlicedTangle Unit (NoCoupon Unit) (bottomEnds 1) (bottomEnds 1)
  | 0 => SlicedTangle.id _
  | m + 1 => (curls pos m).comp (curl pos)

/-- A small arc below two end points, with `|f|` curls of the sign of `f`. -/
def framedArc (f : ℤ) : SlicedTangle Unit (NoCoupon Unit) [] (bottomEnds 1) :=
  (⟨[⟨[], .cup ((), false), []⟩], rfl, rfl⟩ :
    SlicedTangle Unit (NoCoupon Unit) [] (bottomEnds 1)).comp (curls (decide (0 < f)) f.natAbs)

/-- The arcs with curls side by side. -/
def framedArcs : ∀ {n : ℕ}, (Fin n → ℤ) → SlicedTangle Unit (NoCoupon Unit) [] (bottomEnds n)
  | 0, _ => SlicedTangle.id []
  | _ + 1, f => (framedArc (f 0)).tensor (framedArcs fun i => f i.succ)

/-- The closure of a bottom tangle diagram with `|f i|` curls of the sign of `f i` on the `i`-th
component: each pair of end points is joined by a small arc below them.

-/
def framedClosure {n : ℕ} (T : BottomTangleDiagram n) (f : Fin n → ℤ) :
    SlicedTangle Unit (NoCoupon Unit) [] [] :=
  (framedArcs f).comp T.diagram

/-- A bottom tangle with zero linking matrix: its closure, framed by the diagram, is a framed link
whose linking matrix vanishes, so it is algebraically split and framed `0`.

-/
def HasZeroLinkingMatrix {n : ℕ} (T : BottomTangleDiagram n) : Prop :=
  ∃ L₀ : SpatialFramedLink, L₀.linkingMatrix = 0 ∧
    (T.framedClosure 0).linkDiagram.toUnorientedDiagram.RepresentsFramed L₀

/-- `T` with the signs `ε` presents the framed link `L = L(T; ε₁, …, εₙ)`: each sign is `1` or `-1`,
`T` has zero linking matrix, and `L` is its closure with the framing of the `i`-th component
switched to `ε i`.

-/
def IsFramedPresentation {n : ℕ} (T : BottomTangleDiagram n) (ε : Fin n → ℤ)
    (L : SpatialFramedLink) : Prop :=
  (∀ i, ε i = 1 ∨ ε i = -1) ∧ T.HasZeroLinkingMatrix ∧
    (T.framedClosure ε).linkDiagram.toUnorientedDiagram.RepresentsFramed L

end BottomTangleDiagram

end Canon
