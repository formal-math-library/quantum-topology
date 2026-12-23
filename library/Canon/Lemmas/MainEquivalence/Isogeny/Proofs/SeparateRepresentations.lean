import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy
import Canon.Lemmas.SatakeTheory.Existence.Gluing.Proofs.TuplePullback
import Canon.Lemmas.SatakeTheory.Existence.SeparateTuples
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.RestrictedFamily
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.BundleValues

/-!
# Representations over separate labels

## Main results

* `MainEquivalence.isEquivalence_mapHo_restrictToClasses`: over tuples with separate labels
  representations are sheaves at the labels.
-/

universe u

open CategoryTheory Limits SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  AlgebraicGeometry LanglandsStatement LanglandsSpectral SatakeTheory InfinityCat.mappingFibration
open InfinityCat.SegalFibration (mapHo)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {W : Prestack k}
  {f : spectralSpace X W ⟶ representationPoints X W}

/-- **Over tuples with separate labels** representations are sheaves at the labels. -/
theorem isEquivalence_mapHo_restrictToClasses
    (hf : pairsEnd (partι (operationIncidence X) (tightIncidences X)) (spectralSpace X W) ≫
      (mappingFibration.uncurry f).left ≫ pullback.fst _ _ = tightValue X W)
    (hW : PreservesFiniteProductsOfPoints W.obj) {Z : FactorisationOperad.{u + 1}}
    (hZ : IsSeparate Z) : (mapHo (InfinityCat.fibreMap (restrictToClasses f)
      (restrictToClasses_proj f) (nerveEquiv.symm Z))).IsEquivalence := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := (isCoCartesianFibration_representationFamily X W).1
  have := (isCoCartesianFibration_spectralSheaves X W).1
  exact isEquivalence_tuplePullbackHo (leftFibrations_representationPoints X W)
    (leftFibrations_lift_spectralSpace X W) (left_toOperation f) (left_toAlgebras f) fun i =>
      (isPointwiseEquivalence_toRepresentationPrestack (isEquivalence_toAnimated k) hW hf
        (hZ i)).isEquivalence_qcohHo_map

end MainEquivalence
