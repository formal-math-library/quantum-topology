import Canon.Lemmas.LanglandsTheory.RepresentationTests.FamilyLaws
import Canon.Lemmas.LanglandsTheory.Sections.PointFamilyFibration
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration
import Canon.Lemmas.SatakeTheory.Existence.Proofs.PullbackColimits
import Canon.MainEquivalence.RepresentationRestriction

/-!
# Restriction of representations preserves values

The categories of representations of a group at the labels of an operation restrict along a map of
classifying stacks.  This is a pullback of sheaves of modules, so it takes the universal images
under the operations to such images, and colimits to colimits.

## Main results

* `MainEquivalence.preservesValuesAndColimits_representationRestriction`
-/

universe u

open CategoryTheory AlgebraicGeometry InfinityCat DerivedGeometry LanglandsStatement LanglandsTheory
  LanglandsSpectral SatakeTheory

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  {W W' : Prestack k} (r : W ⟶ W')

/-- **Restriction of representations preserves values and colimits.** -/
theorem preservesValuesAndColimits_representationRestriction :
    PreservesValuesAndColimits (representationFamily.proj X W') (representationFamily.proj X W)
      (representationRestriction X r) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hR := isCoCartesianFibration_representationFamily X W'
  have hS := isCoCartesianFibration_representationFamily X W
  refine ⟨representationRestriction_proj X r, fun e he => ?_, fun s => ?_⟩
  · rw [← isCoCartesianEdge_iff_isLocallyCoCartesianEdge hS]
    rw [← isCoCartesianEdge_iff_isLocallyCoCartesianEdge hR] at he
    exact Sections.isCoCartesianEdge_pullback (leftFibrations_dgPointsOver X W')
      (liftsAlongOutputs_representationPoints X W') (leftFibrations_dgPointsOver X W)
      (liftsAlongOutputs_representationPoints X W) hm.1
      (hasPartitionExtensions_of_isCoCartesianFamily hm)
      _ _ (Limits.pullback.lift_snd _ _ _) he
  · exact @preservesSmallColimits_fibreMap_pullback _ _ _ _ _ _ _ _ _ _ _ _ hR.1 hS.1 _ _
      (Limits.pullback.lift_snd _ _ _) s

end MainEquivalence
