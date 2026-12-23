import Canon.ClassicalLanglands.DModule.OrderFiltration

/-!
# The semiring of the ring of differential operators

Modules of sections are modules over the semiring of the subalgebra of operators, while lemmas on
rings speak about the semiring of the ring. A lemma whose semiring is a variable, equal to that of
the ring, applies to the sections as they stand.

## Main results

* `SatakeTheory.toRing_toSemiring`, `SatakeTheory.toSemiring_operatorsRing`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry ClassicalLanglands

namespace SatakeTheory

/-- The semiring of the ring of a subalgebra is that of the subalgebra. -/
theorem toRing_toSemiring {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (D : Subalgebra K A) :
    (Subalgebra.toRing D).toSemiring = Subalgebra.toSemiring D :=
  rfl

attribute [local instance] sectionsAlgebra

/-- The semiring of the ring of operators is that of the subalgebra. -/
theorem toSemiring_operatorsRing {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))
    (U : X.left.Opens) :
    (operatorsRing X U).toSemiring = Subalgebra.toSemiring (differentialOperatorsOn X U) :=
  (congrArg (fun r : Ring (differentialOperatorsOn X U) => r.toSemiring)
    (rfl : operatorsRing X U = Subalgebra.toRing _)).trans (toRing_toSemiring _)

end SatakeTheory

end
