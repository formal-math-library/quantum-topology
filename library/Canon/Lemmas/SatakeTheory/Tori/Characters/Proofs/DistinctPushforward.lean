import Canon.Lemmas.DerivedGeometry.BaseChange.AffinePushforward
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.DistinctAffine

/-!
# Pushforward from the tuples of distinct points

For a prestack over the tuples of points of a curve, pullback of sheaves to the part over the
tuples of distinct points has a right adjoint that is fully faithful and preserves small colimits.

## Main results

* `SatakeTheory.exists_pushforward_subprestackMap`: parts with affine inclusion.
* `SatakeTheory.Tori.exists_pushforward_distinct_preimage`: tuples of distinct points.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement
open SSet (hoFunctor PreservesSmallColimits)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- **Pushforward from a part with affine inclusion** is a fully faithful right adjoint of pullback
and preserves small colimits. -/
theorem exists_pushforward_subprestackMap {P : Set (Y.points _⦋0⦌)}
    (hP : ∀ a b, SSet.Edge a b → a ∈ P → b ∈ P)
    (haff : IsAffineMorphism (dgPointsMap (subprestackMap Y hP))) :
    ∃ G : (QCoh (subprestack Y hP) : SSet.{u + 1}) ⟶ QCoh Y, PreservesSmallColimits.{u} G ∧
      ∃ _ : sheafPullback (subprestackMap Y hP) ⊣ (hoFunctor.map G).toFunctor,
        (hoFunctor.map G).toFunctor.Full ∧ (hoFunctor.map G).toFunctor.Faithful := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have hqc : ∀ Z : Prestack k, SSet.Quasicategory (QCoh Z : SSet.{u + 1}) := fun Z =>
    have := MarkedPair.quasicategory_sectionsOver hq.1 (dgPoints.algebra Z)
    quasicategory_of_iso (sectionsIso hM Z)
  obtain ⟨G, adj, hinv, -, hG, -⟩ := exists_affinePushforward (subprestackMap Y hP)
    (leftFibrations_dgPointsMap_subprestackMap Y hP) haff (hqc _) (hqc _)
  obtain ⟨ff⟩ := adj.isInvertibleTransformation_counit_iff_fullyFaithful.1
    (hinv (mono_dgPointsMap_subprestackMap Y hP))
  exact ⟨G.hom, hG, adj.homotopyCategoryAdjunction, ff.full, ff.faithful⟩

namespace Tori

variable {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {ι : Type u} [Finite ι]

/-- **Pushforward from the part over the tuples of distinct points.** -/
theorem exists_pushforward_distinct_preimage (t : Y ⟶ tuplesDeRham X ι) :
    ∃ G : (QCoh (subprestack Y (subprestack.preimage_closed distinctPoints_closed t)) :
        SSet.{u + 1}) ⟶ QCoh Y, PreservesSmallColimits.{u} G ∧
      ∃ _ : sheafPullback (subprestackMap Y
          (subprestack.preimage_closed distinctPoints_closed t)) ⊣ (hoFunctor.map G).toFunctor,
        (hoFunctor.map G).toFunctor.Full ∧ (hoFunctor.map G).toFunctor.Faithful :=
  exists_pushforward_subprestackMap _ (isAffineMorphism_dgPointsMap_distinct_preimage t)

end Tori

end SatakeTheory

end
