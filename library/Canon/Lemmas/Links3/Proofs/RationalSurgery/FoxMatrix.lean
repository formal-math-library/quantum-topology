import Canon.Lemmas.Links3.Proofs.Alexander.FoxMatrix
import Canon.Lemmas.FurtherProofs.RationalSurgery.Alexander.MultiFox

/-!
# Fox matrices of the surgery formula

The surgery formula for rational surgeries has its own matrix of the Fox derivatives of a family of
relators, read in the group ring of a commutative group `A` along a homomorphism `χ` from the free
group to `A`. It is the official Fox Jacobian matrix. When `χ` is trivial on the relators, this
matrix is the image of the official Alexander matrix under the ring homomorphism that `χ` induces on
the group ring of the abelianisation of the presented group. Along the quotient map onto that
abelianisation the two matrices correspond under an isomorphism of rings.

## Main results

* `Published3.Links.RationalSurgery.multiMatrix_eq_foxJacobian`
* `Published3.Links.RationalSurgery.exists_multiMatrix_eq`
* `Published3.Links.RationalSurgery.multiMatrix_quotient`
-/

namespace Published3.Links.RationalSurgery

open FurtherProofs.RationalSurgery.Alexander

variable {α ι : Type*} [DecidableEq α] {A : Type*} [AddCommGroup A] (r : ι → FreeGroup α)

/-- The matrix is the official Fox Jacobian matrix, for every homomorphism. -/
theorem multiMatrix_eq_foxJacobian (χ : FreeGroup α →* Multiplicative A) :
    multiMatrix r χ = foxJacobian ((AddMonoidAlgebra.of ℤ A).comp χ) r :=
  rfl

/-- Along a homomorphism that is trivial on the relators, the matrix is the image of the Alexander
matrix under the ring homomorphism induced by the factor of the homomorphism through the
abelianisation of the presented group. -/
theorem exists_multiMatrix_eq (χ : FreeGroup α →* Multiplicative A) (hχ : ∀ i, χ (r i) = 1) :
    ∃ ψ : Abelianization (PresentedGroup (Set.range r)) →* Multiplicative A,
      ψ.comp (Abelianization.of.comp (PresentedGroup.mk (Set.range r))) = χ ∧
        multiMatrix r χ = (Alexander.matrix r).map (multiHom ψ) :=
  FoxMatrix.exists_multiMatrix_eq r χ hχ

/-- Read along the quotient map onto the abelianisation of the presented group, written additively,
the matrix corresponds to the Alexander matrix under the isomorphism of the group rings. -/
theorem multiMatrix_quotient :
    multiMatrix r ((MulEquiv.multiplicativeAdditive
        (Abelianization (PresentedGroup (Set.range r)))).symm.toMonoidHom.comp
          (Abelianization.of.comp (PresentedGroup.mk (Set.range r)))) =
      (Alexander.matrix r).map
        (MonoidAlgebra.toAdditive ℤ (Abelianization (PresentedGroup (Set.range r)))) :=
  FoxMatrix.multiMatrix_quotient r

end Published3.Links.RationalSurgery
