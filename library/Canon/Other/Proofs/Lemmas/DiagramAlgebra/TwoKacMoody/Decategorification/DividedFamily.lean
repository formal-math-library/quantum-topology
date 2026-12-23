import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.HigherSerre

/-!
# The classes of divided powers as a divided family

In the monoidal Grothendieck ring of the ungraded category of quiver Hecke algebras the classes
of the divided powers satisfy the product rule of divided powers and the higher Serre relations,
so the algebra on divided powers maps to the ring.

## Main statements

* `Canon.isDividedFamily_quiverHeckeDividedClass`
-/

noncomputable section

namespace Canon

/-- The classes of the divided powers satisfy the product rule and the higher Serre relations. -/
theorem isDividedFamily_quiverHeckeDividedClass {I k : Type*} [CommRing k]
    {C : GeneralizedCartanMatrix I} (P : TwoKacMoodyParameters C k) :
    C.IsDividedFamily (quiverHeckeDividedClass P) where
  zero i := quiverHeckeDividedClass_zero P i
  mul i a b := quiverHeckeDividedClass_mul P i a b
  serre _ _ h _ _ _ hm := higherSerre_quiverHeckeDividedClass_eq_zero P h hm

end Canon

end
