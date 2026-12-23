import Canon.Other.Proofs.Knot.Tangle.Diagram
import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.Category
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The Kauffman bracket of a tangle diagram

Resolving every crossing of a tangle diagram leaves a flat tangle, which is a planar matching of
the ends with some circles. The bracket is the weighted sum of these in the Temperley–Lieb category
with loop value `q + q⁻¹`; with the signs of the crossings it gives an invariant of oriented
tangles.
-/

noncomputable section

namespace Canon

open LaurentPolynomial

namespace UnorientedVirtualTangleDiagram

variable {n m : ℕ} (D : UnorientedVirtualTangleDiagram (n + m))

/-- The arcs of the resolution with the crossings in `B` given the `1`-smoothing join the ends as
the matching `P` does. -/
def IsResolutionMatching (B : Finset (Fin D.numCrossings)) (P : PlanarMatching n m) : Prop :=
  ∀ x, D.StateJoins B (stripBoundaryEquiv n m x) (stripBoundaryEquiv n m (P.partner x))

open Classical in
/-- The bracket of an unoriented tangle diagram, a morphism of the linear Temperley–Lieb category
with loop value `q + q⁻¹`: the sum over resolutions of `(-q⁻¹)^r` times `(q + q⁻¹)^c` times the
matching of the ends, where `r` crossings get the `1`-smoothing and `c` circles are closed.

-/
def khovanovBracket : TLCat.of (T 1 + T (-1) : ℤ[T;T⁻¹]) n ⟶ TLCat.of (T 1 + T (-1)) m :=
  ∑ B : Finset (Fin D.numCrossings), ∑ P : PlanarMatching n m,
    if D.IsResolutionMatching B P then
      ((-1) ^ B.card * T (-(B.card : ℤ)) * (T 1 + T (-1) : ℤ[T;T⁻¹]) ^ D.stateCircles B) •
        TL.diagram _ P
    else 0

end UnorientedVirtualTangleDiagram

/-- The normalised bracket `K(D) = (-1)^x q^(2x - y) ⟨D⟩` of an oriented tangle diagram with `x`
negative and `y` positive crossings, the bracket forgetting the orientation.

-/
def VirtualTangleDiagram.normalizedBracket {n m : ℕ} (D : VirtualTangleDiagram (n + m)) :
    TLCat.of (T 1 + T (-1) : ℤ[T;T⁻¹]) n ⟶ TLCat.of (T 1 + T (-1)) m :=
  ((-1) ^ D.numNegative * T (2 * (D.numNegative : ℤ) - (D.numPositive : ℤ)) : ℤ[T;T⁻¹]) •
    D.toUnorientedVirtualTangleDiagram.khovanovBracket

end Canon
