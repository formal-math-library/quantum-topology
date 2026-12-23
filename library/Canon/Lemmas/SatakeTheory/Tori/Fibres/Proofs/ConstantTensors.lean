import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique
import Canon.Lemmas.InfinityCat.Operators.TensorIso
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ColourClasses
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorPairs
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.FusedColours

/-!
# Constant families of sheaves and their classes

Constant families of sheaves are equivalent, or tensor products of each other, when the classes of
the sheaves are.

See more: Lurie, *Higher algebra*, Section 4.5.2.

## Main results

* `SatakeTheory.Tori.areNaturallyEquivalent_const_of_class`
* `SatakeTheory.Tori.isTensorOfSheaves_const`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat SSet

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {P : Prestack k} {K : SSet.{u + 1}}
  {A B N : (QCoh P : SSet.{u + 1}) _⦋0⦌}

/-- Sheaves of one class are equivalent as constant families. -/
theorem areNaturallyEquivalent_const_of_class (h : sheafClass A = sheafClass B) :
    AreNaturallyEquivalent (SSet.const A : K ⟶ _) (SSet.const B) := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory (QCoh P : SSet.{u + 1}) := quasicategory_qcoh P
  obtain ⟨i⟩ := sheafClass_eq_iff.1 h
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
  exact FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_const_of_isInvertibleEdge he

/-- A sheaf whose class is the product of two classes is the tensor product. -/
theorem isTensorOfSheaves_const (h : sheafClass N = sheafClass A * sheafClass B) :
    IsTensorOfSheaves ![(SSet.const A : K ⟶ _), SSet.const B] (SSet.const N) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct (qcohMonoidal hq P)
  have e : lift (SSet.const A) (SSet.const B) ≫ T = (SSet.const (T.app _ (A, B)) : K ⟶ _) :=
    SSet.const_comp (X := K) (Y := (QCoh P : SSet.{u + 1}) ⊗ (QCoh P : SSet.{u + 1})) (A, B) T
  obtain ⟨_, _, _, ht⟩ := exists_isPointwiseTensorOf_pair hT (P := (SSet.const A : K ⟶ _))
    (Q := SSet.const B) (b := SSet.const N) (e ▸ areNaturallyEquivalent_const_of_class
      ((CoarseFunctor.sheafClass_tensorProduct hq hT A B).trans h.symm))
  exact ht.isTensorOfSheaves

end SatakeTheory.Tori

end
