import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.FunctorScalars
import Canon.Lemmas.SatakeTheory.Existence.Scalars.PulledScalars
import Canon.Lemmas.SatakeTheory.Unique.Representations.Proofs.Functor

/-!
# The functor from representations to sheaves keeps multiplication by scalars

## Main results

* `SatakeTheory.representationFunctor_map_smul`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat LanglandsStatement SSet
  LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] (X : Over (Spec (CommRingCat.of k))) {W : Prestack k}
  {G : (TrivialTorsors.sections k H : SSet.{u + 1}) ⟶ (Prestack.QCohTensor W : SSet.{u + 1})}
  {hG : G ≫ Prestack.qcohProj W = TrivialTorsors.sectionsProj k H}
  (hs : KeepsScalars (a := TrivialTorsors.resolutionsMap k H)
    (a' := Prestack.dgPoints.algebra W) hG)
  (hg : IsSymMonFunctor (ComoduleTuple.proj k H) (Prestack.qcohProj W)
    (ComoduleTuple.toSections k H ≫ G))

include hs in
/-- **Sheaves of representations keep multiplication by scalars.** -/
theorem representationFunctor_map_smul (V : FDComod.{u, u} k H) (c : k) :
    (representationFunctor X hg).toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := quasicategory_valuedSheaves X W
  have h := valueFunctor_map_smul (onlyValue_proj X W) (isCoCartesianFibration_moduleFamilyProj k)
    (hasPartitionExtensions_moduleFamilyProj k)
    (Prestack.isSymmetricMonoidal_qcoh W).isCoCartesianFibration
    (fun h => mem_chainsInto_oneLabelPart h) hs hg (leftFibrations_valuedPoints X W)
    (liftsAlongOutputs_valuedPoints X W) (hasTuples_valuedSheaves X W) V c
  exact (congrArg (SSet.Truncated.mapHomotopyCategory
    ((SSet.truncation 2).map (pullFromValues X W))).map h).trans
      (mapHomotopyCategory_pullback_scalarMap (dgPointsOverMap _ _) _
        (Limits.pullback.lift_snd _ _ _) _ _)

end SatakeTheory

end
