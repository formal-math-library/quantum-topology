import Canon.Lemmas.InfinityCat.LocallyCoCartesianSections
import Canon.Lemmas.LanglandsTheory.RepresentationTests.FamilyLaws
import Canon.Lemmas.LanglandsTheory.Sections.PointFamilyFibration
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration
import Canon.Lemmas.SatakeTheory.Existence.Proofs.PullbackColimits
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Fibration
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.GivenAtLabels

/-!
# Restriction of representations to the classes of labels

Restriction from the spaces of representations to the spaces with a point for each class of labels
keeps the values of operations and colimits.  On sheaves on tuples it is pullback from the tuples.

## Main results

* `SatakeTheory.representationPullback_restrictToClasses`: sheaves on tuples.
* `SatakeTheory.preservesValuesAndColimits_restrictToClasses`: values and colimits.
-/

universe u

open CategoryTheory AlgebraicGeometry InfinityCat DerivedGeometry LanglandsStatement LanglandsTheory
  LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  (f : spectralSpace X W ⟶ representationPoints X W)

/-- **Sheaves on tuples** pulled back to the spaces of representations and then to the spaces with a
point for each class of labels are pulled back from the tuples. -/
theorem representationPullback_restrictToClasses :
    representationPullback X W ≫ restrictToClasses f = (tupleSheaves X).ι ≫
      sheafFamily.pullback (spectralSpace X W).hom rfl rfl :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (LanglandsTheory.sheafFamily_pullback_comp (Over.w f) _ _ _ _ _ _))

/-- **Restriction to the classes of labels** preserves values and colimits. -/
theorem preservesValuesAndColimits_restrictToClasses [CharZero k] :
    PreservesValuesAndColimits (representationFamily.proj X W)
      (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))
      (restrictToClasses f) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hR := isCoCartesianFibration_representationFamily X W
  have hS := isCoCartesianFibration_spectralSheaves X W
  refine ⟨restrictToClasses_proj f, fun e he => ?_, fun s => ?_⟩
  · rw [← isCoCartesianEdge_iff_isLocallyCoCartesianEdge hS]
    rw [← isCoCartesianEdge_iff_isLocallyCoCartesianEdge hR] at he
    exact Sections.isCoCartesianEdge_pullback (leftFibrations_dgPointsOver X W)
      (liftsAlongOutputs_representationPoints X W) (leftFibrations_spectralPoints X W)
      (liftsAlongOutputs_spectralPoints X W) hm.1 (hasPartitionExtensions_of_isCoCartesianFamily hm)
      _ _ (Limits.pullback.lift_snd _ _ _) he
  · exact @preservesSmallColimits_fibreMap_pullback _ _ _ _ _ _ _ _ _ _ _ _ hR.1 hS.1 _ _
      (Limits.pullback.lift_snd _ _ _) s

end SatakeTheory
