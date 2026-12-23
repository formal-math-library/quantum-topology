import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.ChartReflection

/-!
# The modules of sheaves at dg points, out of the monoidal homotopy category

At a dg point over the semifree algebra `R` a sheaf has a module over `R`, and up to an
equivalence this is the monoidal evaluation at the point, the unit going to `R`.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.19.

## Main definitions and results

* `DerivedGeometry.PerfectStacks.pointFunctor`: the module at a point.
* `DerivedGeometry.PerfectStacks.nonempty_colourMap_iso_pointFunctor`: the comparison.
* `DerivedGeometry.PerfectStacks.exists_pointFunctor_iso`: it is the monoidal evaluation.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory InfinityCat InfinityCat.Operators

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry _root_.DerivedGeometry.PerfectStacks
open _root_.DerivedGeometry.Prestack

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Prestack k}
  (hY : IsSymmetricMonoidal (qcohProj X))
  {y : (dgPoints X : SSet.{u + 1}) _⦋0⦌} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : (dgPoints.algebra X).app _ y = algebraVertex R)

/-- The module at a dg point over `R`, out of the monoidal homotopy category of sheaves. -/
def pointFunctor : HomotopyQCoh X hY ⥤ hoFunctor.obj (moduleCategory R) :=
  haveI := isEquivalence_underlyingToColours (qcohTensorCategory X hY)
  (underlyingToColours (qcohTensorCategory X hY)).inv ⋙
    (hoFunctor.map (Prestack.pointValue hR)).toFunctor

/-- The values of sheaves at a point, in the modules of all algebras. -/
theorem underlyingMap_evaluation_incl :
    haveI := quasicategory_dgAlgebra k
    InfinityCat.underlyingMap (Prestack.evaluation X y)
        (isSymMonFunctor_evaluation (isCoCartesianFamily_moduleFamilyProj k) X y).1 ≫
      (underlying (modProj ((dgPoints.algebra X).app _ y))).ι ≫ (DerivedGeometry.Mod _).ι =
        Prestack.pointValue hR ≫ moduleCategoryIncl R := by
  rw [Prestack.pointValue_incl, ← Category.assoc, InfinityCat.underlyingMap_ι, Category.assoc]
  refine (congrArg ((QCoh X).ι ≫ ·) (show Prestack.evaluation X y ≫ (DerivedGeometry.Mod _).ι =
    coCartesianSectionsEval
    (moduleFamilyProj k) (dgPoints.algebra X ▷ NFin.{u + 1}) y from
      Subcomplex.lift_ι _ _)).trans ?_
  ext d z
  rfl

/-- A monoidal functor into the modules over `R` with the modules at a point as values gives,
followed by the comparison of homotopy categories, the module at the point. -/
theorem nonempty_colourMap_iso_pointFunctor
    (F : (QCohTensor X : SSet.{u + 1}) ⟶ DerivedGeometry.Mod (algebraVertex R))
    (hF : IsSymMonFunctor (qcohProj X) (modProj (algebraVertex R)) F)
    (h : InfinityCat.underlyingMap F hF.1 ≫ (underlying (modProj (algebraVertex R))).ι ≫
      (DerivedGeometry.Mod (algebraVertex R)).ι = Prestack.pointValue hR ≫ moduleCategoryIncl R) :
    haveI := isEquivalence_underlyingToColours (moduleTensorCategoryAt (algebraVertex R))
    Nonempty (colourMap (C := qcohTensorCategory X hY)
        (D := moduleTensorCategoryAt (algebraVertex R)) hF ⋙
      (underlyingToColours (moduleTensorCategoryAt (algebraVertex R))).inv ≅
        pointFunctor hY hR) := by
  have := quasicategory_dgAlgebra k
  let C := qcohTensorCategory X hY
  let D := moduleTensorCategoryAt (algebraVertex R)
  let LC := underlyingToColours C
  let LD := underlyingToColours D
  have : LC.IsEquivalence := isEquivalence_underlyingToColours C
  have : LD.IsEquivalence := isEquivalence_underlyingToColours D
  have hP : InfinityCat.underlyingMap F hF.1 = Prestack.pointValue hR :=
    (cancel_mono (moduleCategoryIncl R)).1 h
  refine ⟨?_⟩
  refine Functor.isoWhiskerRight ((Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight LC.asEquivalence.counitIso.symm _ ≪≫ Functor.associator _ _ _) _ ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft LC.inv
      (underlyingColoursIso (C := C) (D := D) hF).symm) LD.inv ≪≫ ?_
  exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft LC.inv
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ LD.asEquivalence.unitIso.symm ≪≫
      Functor.rightUnitor _ ≪≫ eqToIso (by rw [hP]))

/-- **The module at a point is the monoidal evaluation there**, up to an equivalence taking the
unit to the algebra. -/
theorem exists_pointFunctor_iso :
    ∃ K : Colours (isOperatorCategory_homotopyIndex
        (moduleTensorCategoryAt ((dgPoints.algebra X).app _ y))) ⥤
        hoFunctor.obj (moduleCategory R),
      K.IsEquivalence ∧ Nonempty (evaluationColours hY y ⋙ K ≅ pointFunctor hY hR) ∧
      Nonempty (K.obj (𝟙_ _) ≅ hoObj (unitObject R)) := by
  have := quasicategory_dgAlgebra k
  let C := qcohTensorCategory X hY
  let LC := underlyingToColours C
  have : LC.IsEquivalence := isEquivalence_underlyingToColours C
  suffices key : ∀ (v : (DGAlgebra k) _⦋0⦌) (_ : v = algebraVertex R)
      (F : (QCohTensor X : SSet.{u + 1}) ⟶ DerivedGeometry.Mod v)
      (hF : IsSymMonFunctor (qcohProj X) (modProj v) F),
      InfinityCat.underlyingMap F hF.1 ≫ (underlying (modProj v)).ι ≫ (DerivedGeometry.Mod v).ι =
          Prestack.pointValue hR ≫ moduleCategoryIncl R →
        ∃ K : Colours (isOperatorCategory_homotopyIndex (moduleTensorCategoryAt v)) ⥤
            hoFunctor.obj (moduleCategory R),
          K.IsEquivalence ∧
          Nonempty (colourMap (C := C) (D := moduleTensorCategoryAt v) hF ⋙ K ≅
            pointFunctor hY hR) ∧
          Nonempty (K.obj (𝟙_ _) ≅ hoObj (unitObject R)) by
    exact key _ hR (Prestack.evaluation X y)
      (isSymMonFunctor_evaluation (isCoCartesianFamily_moduleFamilyProj k) X y)
      (underlyingMap_evaluation_incl hR)
  rintro v rfl F hF h
  let D := moduleTensorCategoryAt (algebraVertex R)
  let LD := underlyingToColours D
  have : LD.IsEquivalence := isEquivalence_underlyingToColours D
  refine ⟨LD.inv, LD.asEquivalence.isEquivalence_inverse,
    nonempty_colourMap_iso_pointFunctor hY hR F hF h, ?_⟩
  obtain ⟨i⟩ := nonempty_objColour_iso_unit (C := D) (x := unitObject R)
    (isUnitObject_unitObject R D.isSymmetricMonoidal)
  exact ⟨LD.inv.mapIso i.symm ≪≫ (LD.asEquivalence.unitIso.app _).symm⟩

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

end
