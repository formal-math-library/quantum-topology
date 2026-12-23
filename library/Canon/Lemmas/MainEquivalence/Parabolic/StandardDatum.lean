import Canon.Lemmas.SatakeTheory.Parabolic.Levi
import Canon.MainEquivalence.ParabolicStack

/-!
# The attractor of a one-parameter group and its Levi subgroup

The quotients of the functions on a group by the ideals of the attractor of a one-parameter group
and of its fixed points are a Levi datum.

## Main results

* `MainEquivalence.isLeviDatum_leviHom`: the datum.
-/

universe u

open HopfAlgebra SatakeTheory.Parabolic PositiveGradedBialgebra

namespace MainEquivalence

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]

/-- **The attractor and the fixed points** of a one-parameter group. -/
theorem isLeviDatum_leviHom (φ : H →ₐc[k] AddMonoidAlgebra k Λ) (l : Λ →+ ℤ) :
    IsLeviDatum φ l (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction φ) l))
      (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal (innerAction φ) l))
      (leviHom (innerAction φ) l)
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp (leviTorus φ l)) where
  surjective := Ideal.Quotient.mk_surjective
  ker_eq := Ideal.mk_ker
  ker_comp_eq := Ideal.mk_ker
  comp_eq := BialgHom.ext (inclusionHom_leviHom (innerAction φ) l)
  comp_comp_eq := rfl

end MainEquivalence
