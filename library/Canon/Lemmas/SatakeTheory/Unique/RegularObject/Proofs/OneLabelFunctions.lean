import Canon.InfinityCat.CorrespondenceFibre
import Canon.LanglandsStatement.SatakeFunctor.BaseColours
import Canon.Lemmas.LanglandsTheory.Family.LiftableArrow
import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepOperations
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.CurveUnits
import Canon.Lemmas.SatakeTheory.OneLabel.FibreEquivalence
import Canon.Lemmas.SatakeTheory.Tori.Fibres.ColourTuples

/-!
# Functions on the tuples with one label

The tuples of points of a smooth projective curve over the colour with one label are the points of
the de Rham stack of the curve.  So they have constant functions.

## Main results

* `SatakeTheory.hasConstantFunctions_oneLabel`: constant functions.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet LanglandsSpectral
open LanglandsTheory.UnitAssociative (steps)
open DerivedGeometry.Prestack (sheafPullback toPoint point isLineBundle_structureSheaf)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k]

/-- The tuples over the colour with one label are the points of the de Rham stack of the curve. -/
theorem exists_isIso_oneLabel (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
    (i : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj (steps 1)).card) :
    ∃ e : operationPrestack _ _ (OneLabel.leftFibrations_lift_tuples X)
      (Operation.identity (steps 1) i) ⟶ tuplesDeRham X (ULift.{u} (Fin 1)), IsIso e := by
  have h : Operation.identity (steps.{u + 1} 1) i = oneOperation 0 true := by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  rw [h]
  have sq := LanglandsTheory.isPullback_operationPoints (operationTuples.toOperation X)
    (operationTuples.toAlgebras X) (oneOperation 0 true)
  let e := sq.isoIsPullback _ _ (isPullback_oneColourTuples X 0 true)
  let a : operationPrestack _ _ (OneLabel.leftFibrations_lift_tuples X) (oneOperation 0 true) ⟶
      tuplesDeRham X (ULift.{u} (Fin 1)) :=
    ObjectProperty.homMk (Over.homMk e.hom (sq.isoIsPullback_hom_snd _ _ _))
  have : IsIso ((Over.forget _).map a.hom) := inferInstanceAs (IsIso e.hom)
  have : IsIso a.hom := isIso_of_reflects_iso a.hom (Over.forget _)
  have : IsIso ((ObjectProperty.ι _).map a) := this
  exact ⟨a, isIso_of_fully_faithful (ObjectProperty.ι _) a⟩

variable [IsAlgClosed k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom]

/-- **Functions on the tuples with one label** of points of a curve are constant. -/
theorem hasConstantFunctions_oneLabel
    (i : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj (steps 1)).card) :
    HasConstantFunctions (operationPrestack _ _ (OneLabel.leftFibrations_lift_tuples X)
      (Operation.identity (steps 1) i)) := by
  have := IsSmoothProjectiveCurve.connectedSpace (f := X.hom)
  obtain ⟨x⟩ := LanglandsTheory.nonempty_rationalPoint X
  obtain ⟨z⟩ := nonempty_point_functorDeRham ((algSpec (CommRingCat.of k)).rightOp ⋙
    ClassicalLanglands.markedPoints X (ULift.{u} (Fin 1))) fun _ => x
  obtain ⟨e, _⟩ := exists_isIso_oneLabel X i
  have := DerivedGeometry.Prestack.isEquivalence_sheafPullback_of_isIso e
  exact (HasConstantFunctions.of_isDeterminedAt (Tori.isDeterminedAt_tuplesDeRham
    (z ≫ stackTuples X (ULift.{u} (Fin 1))))).of_fullyFaithful e

/-- Endomorphisms of the structure sheaf are those over the point. -/
theorem bijective_toPoint_oneLabel
    (i : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj (steps 1)).card) :
    Function.Bijective ((sheafPullback (toPoint (operationPrestack _ _
      (OneLabel.leftFibrations_lift_tuples X) (Operation.identity (steps 1) i)))).map :
        (Tori.unitSheaf (point k) ⟶ Tori.unitSheaf (point k)) → _) :=
  hasConstantFunctions_oneLabel X i (Tori.unitSheaf (point k))
    (isLineBundle_structureSheaf (point k)).1

end SatakeTheory
