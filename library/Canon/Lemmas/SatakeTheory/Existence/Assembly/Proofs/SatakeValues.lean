import Canon.Lemmas.MainEquivalence.Isogeny.FieldLabels
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.DualSatake

/-!
# Maps with the values of a Satake functor are Satake functors

A map with the values of a Satake functor is compared with one that is constructed from the Satake
category.  So it is fully faithful on the representations of the dual group at one moving point.

## Main results

* `SatakeTheory.isSatakeMap_of_hasSatakeValues`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat SSet LanglandsStatement
  ClassicalLanglands LanglandsTheory

noncomputable section

namespace SatakeTheory

/-- **Maps with the values of a Satake functor are Satake functors.** -/
theorem isSatakeMap_of_hasSatakeValues {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing A] [HopfAlgebra k A]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {Λ : Type u}
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ}
    {Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ)} {W : Prestack k}
    {η : classifyingPoints k A ⟶ W.obj}
    {S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : HasSatakeValues P Pd η S) : IsSatakeMap P Pd η S := by
  obtain ⟨⟨hH, _⟩, ⟨hA, _⟩, ⟨Q, Qd, rfl, rfl, hdual⟩, hη⟩ := hS.2.2.2.2.2
  obtain ⟨θ⟩ := _root_.MainEquivalence.nonempty_canonicalSquareRoot X
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := hq.1
  have : InnerFibration (automorphicFamily.proj k H X) :=
    (isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hH)).1
  have (Y : (smoothSeparatedFiniteType k).FullSubcategory) :
    HasDerivedCategory.{u + 1} (DModule Y.obj) := HasDerivedCategory.standard _
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, key⟩ :=
    (exists_isSatakeMap_and_values hH hA θ hdual hη (leftFibrations_chains hH).1).2
  exact (key hS).1

end SatakeTheory

end
