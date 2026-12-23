import Canon.Other.Proofs.Knot.LinkingNumber
import Canon.Other.Proofs.Knot.Sphere.KnotGroup
import Canon.Other.Proofs.KnotPolynomial.ElementaryIdeal
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree

/-!
# The multivariable Alexander polynomial

A homomorphism `φ` of a group to a lattice `ℤ^ι` makes the Laurent polynomials in variables
indexed by `ι` into a module over the group; an order of the first homology with these coefficients
is the multivariable Alexander polynomial. For an oriented link with numbered components the
homomorphism is the abelianisation of the group given by linking numbers with the components.
-/

noncomputable section

namespace Canon

variable {π : Type} [Group π] {ι : Type}

/-- A group acting on the Laurent polynomials in variables indexed by `ι` through a homomorphism
`φ` to the lattice of exponents: `g` multiplies by the monomial with exponent `φ g`. -/
def exponentRepresentation (φ : π →* Multiplicative (ι → ℤ)) :
    Representation (AddMonoidAlgebra ℤ (ι → ℤ)) π (AddMonoidAlgebra ℤ (ι → ℤ)) where
  toFun g := AddMonoidAlgebra.single (φ g).toAdd (1 : ℤ) • LinearMap.id
  map_one' := by
    rw [map_one, toAdd_one, ← AddMonoidAlgebra.one_def, one_smul]
    rfl
  map_mul' g h := by
    rw [map_mul, toAdd_mul, smul_mul_smul_comm, AddMonoidAlgebra.single_mul_single, one_mul]
    rfl

/-- A multivariable Alexander polynomial of a group with a homomorphism `φ` to `ℤ^ι`: an order of
the first homology of the group with coefficients in the Laurent polynomials in variables indexed
by `ι`, on which the group acts through `φ`.


-/
def IsMultivariableAlexanderPolynomial (φ : π →* Multiplicative (ι → ℤ))
    (Δ : AddMonoidAlgebra ℤ (ι → ℤ)) : Prop :=
  IsModuleOrder (AddMonoidAlgebra ℤ (ι → ℤ))
    (groupHomology.H1 (Rep.of (exponentRepresentation φ))) Δ

/-- The Laurent polynomials with exponents in `ℚ^ι`, into which those with integral exponents map;
this gives room for square roots of the variables. -/
def rationalExponents (p : AddMonoidAlgebra ℤ (ι → ℤ)) : AddMonoidAlgebra ℤ (ι → ℚ) :=
  AddMonoidAlgebra.mapDomain (fun v i => (v i : ℚ)) p

/-- A symmetrised multivariable Alexander polynomial: a multivariable Alexander polynomial
multiplied by a monomial with half-integral exponents so that, up to sign, it is unchanged when
every variable is replaced by its inverse.


-/
def IsSymmetrisedAlexanderPolynomial (φ : π →* Multiplicative (ι → ℤ))
    (p : AddMonoidAlgebra ℤ (ι → ℚ)) : Prop :=
  (∃ (Δ : AddMonoidAlgebra ℤ (ι → ℤ)) (k : ι → ℤ), IsMultivariableAlexanderPolynomial φ Δ ∧
      p = AddMonoidAlgebra.single (fun i => (k i : ℚ) / 2) 1 * rationalExponents Δ) ∧
    (AddMonoidAlgebra.mapDomain Neg.neg p = p ∨ AddMonoidAlgebra.mapDomain Neg.neg p = -p)

namespace Link

variable (L : Link)

/-- The homomorphism of the group of an oriented link to `ℤ^ℓ` whose `i`-th coordinate is the
linking number with the `i`-th component: on the class of every continuously differentiable loop
in space missing the link it takes these values.


-/
def IsLinkingHom (x : ↥L.complement)
    (φ : knotGroup L.sphereImage (L.complementMap x) →*
      Multiplicative (Fin L.numComponents → ℤ)) : Prop :=
  ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ i, AreDisjointLoops γ (L.curve i))
    (p : Path x x), (∀ t : unitInterval, (p t : EuclideanSpace ℝ (Fin 3)) = γ t) →
    ∀ i, (φ (FundamentalGroup.map L.complementMap x
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))).toAdd i =
          Canon.linkingNumber (hγ i)

/-- A symmetrised multivariable Alexander polynomial of an oriented link with numbered
components, the variable `tᵢ` belonging to the `i`-th component.


-/
def IsSymmetrisedAlexanderPolynomial (p : AddMonoidAlgebra ℤ (Fin L.numComponents → ℚ)) : Prop :=
  ∃ x φ, L.IsLinkingHom x φ ∧ Canon.IsSymmetrisedAlexanderPolynomial φ p

end Link

end Canon
