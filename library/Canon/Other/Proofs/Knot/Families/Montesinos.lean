import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Knot.Families.RationalTangle

/-!
# Montesinos and pretzel knots

A Montesinos knot is drawn by the numerator closure of a sum of rational tangles, none of which is
integral; for vertical bands this gives the pretzel knots.
-/

noncomputable section

namespace Canon

open UnorientedVirtualTangleDiagram (rationalTangle numeratorClosure zeroTangle)

/-- The value of a continued fraction `[aₙ, …, a₁] = aₙ + 1 / (aₙ₋₁ + …)` as a pair `(p, q)`
standing for `p / q`, the empty one being `1 / 0`. -/
def continuedFractionPair : List ℤ → ℤ × ℤ
  | [] => (1, 0)
  | a :: l => (a * (continuedFractionPair l).1 + (continuedFractionPair l).2,
      (continuedFractionPair l).1)

/-- The continued fraction has a value `p / q` with `|q| ≥ 2`, so is neither an integer nor
infinite. -/
def HasNonintegralValue (l : List ℤ) : Prop := 2 ≤ (continuedFractionPair l).2.natAbs

/-- The diagram of a sum of rational tangles, given by continued fractions from left to right,
with the numerator closed up.
-/
def montesinosDiagram (tangles : List (List ℤ)) : UnorientedDiagram :=
  numeratorClosure ((tangles.map rationalTangle).foldl UnorientedVirtualTangleDiagram.sum zeroTangle)

/-- The pretzel diagram: vertical bands of `a₁, …, aₙ` half-twists side by side.

-/
def pretzelDiagram (a : List ℤ) : UnorientedDiagram := montesinosDiagram (a.map fun x => [0, x])

namespace Knot

/-- A Montesinos knot made of `m` rational tangles, none of them integral or infinite: it has as a
diagram the numerator closure of their sum.

-/
def IsMontesinosOfLength (m : ℕ) (K : Knot) : Prop :=
  ∃ tangles : List (List ℤ), tangles.length = m ∧
    (∀ l ∈ tangles, HasNonintegralValue l) ∧
    (montesinosDiagram tangles).Represents K.1

/-- A pretzel knot of type `(a₁, …, aₙ)`.

-/
def IsPretzel (a : List ℤ) (K : Knot) : Prop := (pretzelDiagram a).Represents K.1

end Knot

end Canon

end
