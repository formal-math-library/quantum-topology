import Canon.Lemmas.InfinityCat.Operators.OperatorMapComp
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.RepresentationReading

/-!
# Tuples of sheaves by their values at points

Tuples of quasi-coherent sheaves on a prestack are given by their values at its points, with their
tensor products and pullbacks.

## Main definitions

* `SatakeTheory.MainEquivalence.valueTuples`: tuples of sheaves by their values.
* `SatakeTheory.MainEquivalence.pointReadings`: sheaves as such tuples, with
  `SatakeTheory.MainEquivalence.pullPoints`: their pullbacks.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  InfinityCat.Operators LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) (Y : Prestack k)

/-- Tuples of sheaves, by their values at points. -/
abbrev valueTuples : SymmetricMonoidalInfinityCategory.{u + 1} :=
  constantMonoidal (leftFibrations_dgPointsAlgebra Y) hm.1
    (hasPartitionExtensions_moduleFamilyProj k)

/-- Sheaves as tuples of values. -/
abbrev pointReadings : ColoursQCoh hm Y ⥤
    Colours (isOperatorCategory_homotopyIndex (valueTuples hm Y)) :=
  colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
    (homotopyMap (C := qcohMonoidal hm Y) (D := valueTuples hm Y)
      (isSymMonFunctor_toPointwise hm Y))

instance : (pointReadings hm Y).IsEquivalence :=
  isEquivalence_homotopyColours (leftFibrations_dgPointsAlgebra Y) hm.1
    (hasPartitionExtensions_moduleFamilyProj k) (isSymmetricMonoidal_qcohProj hm _)
    (isSymMonFunctor_toPointwise hm _) ((exists_constantTuples hm.1
      (hasPartitionExtensions_moduleFamilyProj k)).choose_spec.2.2.2 _)

variable {Y} {Z : Prestack k} (g : Z ⟶ Y)

/-- Pullback of tuples of values along a map of prestacks. -/
abbrev pullPointTuples : OperatorMap (homotopyIndex (valueTuples hm Y).proj)
    (homotopyIndex (valueTuples hm Z).proj) :=
  homotopyMap (C := valueTuples hm Y) (D := valueTuples hm Z)
    (F := constantFamily.pullback (dgPoints.algebra Y) (moduleFamilyProj k) (dgPointsMap g)
      (dgPointsMap_algebra _))
    ⟨rfl, fun _ => isCoCartesianEdge_constantPullback (leftFibrations_dgPointsAlgebra _)
      (leftFibrations_dgPointsAlgebra _) hm.1 (hasPartitionExtensions_moduleFamilyProj k) _ _⟩

/-- The values of the pullback of a tuple. -/
theorem toPointwise_comp_pullPointTuples :
    (homotopyMap (C := qcohMonoidal hm Y) (D := valueTuples hm Y)
      (isSymMonFunctor_toPointwise hm Y)).comp (pullPointTuples hm g) =
    (ofSymMon (C := qcohMonoidal hm Y) (D := qcohMonoidal hm Z)
      (isSymMonFunctor_pullback hm g)).comp
      (homotopyMap (C := qcohMonoidal hm Z) (D := valueTuples hm Z)
        (isSymMonFunctor_toPointwise hm Z)) :=
  OperatorMap.ext' ((mapHo_comp _ _).symm.trans ((congrArg mapHo
    (((exists_constantTuples hm.1 (hasPartitionExtensions_moduleFamilyProj k)).choose_spec.2.2.1 _ _
      _ (dgPointsMap_algebra _)).trans (congrArg (· ≫ toPointwise hm _)
        (LanglandsTheory.sectionsPullback_dgPointsMap _)))).trans (mapHo_comp _ _)))

/-- The values of a pullback. -/
def pullPoints : pointReadings hm Y ⋙ colourFunctor (isOperatorCategory_homotopyIndex _)
      (isOperatorCategory_homotopyIndex _) (pullPointTuples hm g) ⟶
    pullbackColourMap hm g ⋙ pointReadings hm Z :=
  (colourFunctorComp _ _ _ _ _).inv ≫ (colourFunctorCongr _ _
    (toPointwise_comp_pullPointTuples hm g)).hom ≫ (colourFunctorComp _ _ _ _ _).hom

instance : NatTrans.IsMonoidal (pullPoints hm g) := by
  unfold pullPoints
  infer_instance

instance : IsIso (pullPoints hm g) := by
  unfold pullPoints
  infer_instance

end SatakeTheory.MainEquivalence

end
