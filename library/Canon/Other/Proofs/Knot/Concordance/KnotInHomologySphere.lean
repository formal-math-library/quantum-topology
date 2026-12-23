import Canon.Other.Proofs.KnotPolynomial.AlexanderModule
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Alexander polynomials of knots in homology spheres
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon

/-- A Laurent polynomial is an Alexander polynomial of a knot `K` in an integral homology
three-sphere `Y` when, for a loop in the complement whose class generates its first homology, it
is an order of the Alexander module of the group of the complement, that is of the first homology
of the infinite cyclic cover of the complement.

-/
def IsAlexanderPolynomialIn (Y : Type*) [TopologicalSpace Y] (K : Set Y) (Δ : ℤ[T;T⁻¹]) : Prop :=
  ∃ (x : {y : Y // y ∉ K}) (t : FundamentalGroup {y : Y // y ∉ K} x),
    Subgroup.zpowers (Abelianization.of t) = ⊤ ∧ IsGroupAlexanderPolynomial t Δ

end Canon
