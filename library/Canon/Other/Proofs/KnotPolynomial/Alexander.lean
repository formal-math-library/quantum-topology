import Canon.Other.Proofs.Knot.Concordance.KnotInHomologySphere
import Canon.Other.Proofs.Knot.Sphere.Basic

/-!
# The Alexander polynomial of a knot in the three-sphere
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon

/-- An Alexander polynomial of a knot: an order of the Alexander module of its complement in the
three-sphere, that is of the first homology of the infinite cyclic cover of the complement over
`ℤ[T;T⁻¹]`.

-/
def IsAlexanderPolynomial (K : Knot) (Δ : ℤ[T;T⁻¹]) : Prop :=
  IsAlexanderPolynomialIn SphereThree K.1.sphereImage Δ

/-- The normalised Alexander polynomial: the Alexander polynomial that is invariant under
`T ↦ T⁻¹` and has value `1` at `T = 1`.
-/
def IsNormalizedAlexanderPolynomial (K : Knot) (Δ : ℤ[T;T⁻¹]) : Prop :=
  IsAlexanderPolynomial K Δ ∧ LaurentPolynomial.invert Δ = Δ ∧
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) Δ = 1

end Canon
