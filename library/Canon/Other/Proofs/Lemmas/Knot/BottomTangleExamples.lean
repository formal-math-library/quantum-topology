import Canon.Other.Proofs.Knot.Tangle.Sliced
import Mathlib.Data.Nat.Notation

/-!
# Small sliced diagrams of tangles with all end points at the bottom

Arches side by side, clasped or nested, an arch beside a circle; a circle, a kink and the Hopf
link.
-/

namespace Canon.BottomTangleExamples

open SlicedTangle

/-- The bottom line of a bottom tangle with `n` components. -/
abbrev bottomLine (n : ℕ) : List (TangleEnd Unit) :=
  (List.replicate n [((), false), ((), true)]).flatten

/-- Two arches side by side. -/
def twoArches : SlicedTangle Unit (NoCoupon Unit) (bottomLine 2) [] :=
  ⟨[⟨[], .cap ((), false), [((), false), ((), true)]⟩, ⟨[], .cap ((), false), []⟩],
    rfl, rfl, rfl⟩

/-- Two arches that clasp one another. -/
def clasp : SlicedTangle Unit (NoCoupon Unit) (bottomLine 2) [] :=
  ⟨[⟨[((), false)], .crossing ((), true) ((), false) true, [((), true)]⟩,
    ⟨[((), false)], .crossing ((), false) ((), true) true, [((), true)]⟩,
    ⟨[], .cap ((), false), [((), false), ((), true)]⟩, ⟨[], .cap ((), false), []⟩],
    rfl, rfl, rfl, rfl, rfl⟩

/-- An arch inside another one. -/
def nestedArches : SlicedTangle Unit (NoCoupon Unit) (bottomLine 2) [] :=
  ⟨[⟨[((), false)], .cap ((), true), [((), true)]⟩, ⟨[], .cap ((), false), []⟩], rfl, rfl, rfl⟩

/-- An arch beside a circle. -/
def archAndCircle : SlicedTangle Unit (NoCoupon Unit) (bottomLine 1) [] :=
  ⟨[⟨[((), false), ((), true)], .cup ((), true), []⟩,
    ⟨[((), false), ((), true)], .cap ((), true), []⟩, ⟨[], .cap ((), false), []⟩],
    rfl, rfl, rfl, rfl⟩

/-- Two clasped circles. -/
def hopfLink : SlicedTangle Unit (NoCoupon Unit) [] [] :=
  ⟨[⟨[], .cup ((), false), []⟩, ⟨[((), false), ((), true)], .cup ((), false), []⟩,
    ⟨[((), false)], .crossing ((), true) ((), false) true, [((), true)]⟩,
    ⟨[((), false)], .crossing ((), false) ((), true) true, [((), true)]⟩,
    ⟨[], .cap ((), false), [((), false), ((), true)]⟩, ⟨[], .cap ((), false), []⟩],
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A circle without crossings; it runs clockwise when the flag is `true`. -/
def circle (up : Bool) : SlicedTangle Unit (NoCoupon Unit) [] [] :=
  ⟨[⟨[], .cup ((), up), []⟩, ⟨[], .cap ((), up), []⟩], rfl, rfl, rfl⟩

/-- The clockwise closure of one crossing of two upward strands. -/
def kink (o : Bool) : SlicedTangle Unit (NoCoupon Unit) [] [] :=
  ⟨[⟨[], .cup ((), true), []⟩, ⟨[((), true)], .cup ((), true), [((), false)]⟩,
    ⟨[], .crossing ((), true) ((), true) o, [((), false), ((), false)]⟩,
    ⟨[((), true)], .cap ((), true), [((), false)]⟩, ⟨[], .cap ((), true), []⟩],
   rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The anticlockwise closure of one crossing of two downward strands. -/
def anticlockwiseKink (o : Bool) : SlicedTangle Unit (NoCoupon Unit) [] [] :=
  ⟨[⟨[], .cup ((), false), []⟩, ⟨[((), false)], .cup ((), false), [((), true)]⟩,
    ⟨[], .crossing ((), false) ((), false) o, [((), true), ((), true)]⟩,
    ⟨[((), false)], .cap ((), false), [((), true)]⟩, ⟨[], .cap ((), false), []⟩],
   rfl, rfl, rfl, rfl, rfl, rfl⟩

end Canon.BottomTangleExamples
