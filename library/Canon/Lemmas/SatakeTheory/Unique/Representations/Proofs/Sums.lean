import Canon.Lemmas.SatakeTheory.Existence.Proofs.SheafTuples
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.SpectralSums
import Canon.Lemmas.SatakeTheory.Unique.MappedSums
import Canon.Lemmas.SatakeTheory.Unique.Representations.Proofs.Functor

/-!
# Representations as sheaves over one label keep finite sums

The monoidal functor from representations to the sheaves over one label on the spaces of bundles
keeps finite sums.

## Main results

* `SatakeTheory.preservesFiniteCoproducts_representationFunctor`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial SSet InfinityCat DerivedGeometry
  LanglandsSpectral LanglandsStatement DerivedGeometry.TrivialTorsors

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] (X : Over (Spec (CommRingCat.of k))) {W : Prestack k}
  {G : (sections k H : SSet.{u + 1}) ⟶ (Prestack.QCohTensor W : SSet.{u + 1})}
  (hG : G ≫ Prestack.qcohProj W = sectionsProj k H)
  (hGe : InfinityCat.IsEquivalence (InfinityCat.underlyingMap G hG))
  (hg : IsSymMonFunctor (ComoduleTuple.proj k H) (Prestack.qcohProj W)
    (ComoduleTuple.toSections k H ≫ G))

include hG hGe in
/-- **Sheaves over one label of representations keep finite sums.** -/
theorem preservesFiniteCoproducts_representationFunctor :
    PreservesFiniteCoproducts (representationFunctor X hg).toFiber := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := quasicategory_valuedSheaves X W
  have := (isCoCartesianFibration_valuedSheaves X W).1
  have := (isCoCartesianFibration_representationFamily X W).1
  have : Quasicategory (representationFamily X W) :=
    quasicategory_of_innerFibration (representationFamily.proj X W)
  have : PreservesFiniteCoproducts (valuedFunctor X hg).toFiber := by
    unfold valuedFunctor
    exact preservesFiniteCoproducts_valueFunctor _ _ _ _ _ hG hGe hg _ _ _
  exact OneLabelFunctor.preservesFiniteCoproducts_map
    (preservesValuesAndColimits_pullFromValues X W)
    (isCocomplete_fibre_sheafFamily (leftFibrations_lift_valuedTuples X W)) _ _ _ _ _

end SatakeTheory
