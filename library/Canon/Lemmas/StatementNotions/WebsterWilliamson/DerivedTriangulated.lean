import Canon.Lemmas.MicrolocalSheaf.Derived.Plus
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Right derived functors are triangulated

The right derived functor of an additive functor, on bounded below derived categories, commutes with
shifts and is triangulated.

## Main results

* `CategoryTheory.Functor.rightDerivedPlusCommShift`
* `CategoryTheory.Functor.isTriangulated_rightDerivedFunctorPlus`
-/

open CategoryTheory Limits DerivedCategory

noncomputable section

namespace CategoryTheory.Functor

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]

variable (A) in
/-- Complexes of injectives, up to homotopy, are equivalent to the derived category. -/
abbrev injectiveModel : HomotopyCategory.Plus (InjectiveObject A) ≌ DerivedCategory.Plus A :=
  (Plus.modelFunctor A).asEquivalence

instance : (Plus.modelFunctor A).CommShift ℤ :=
  inferInstanceAs ((_ ⋙ _ : _ ⥤ _).CommShift ℤ)

instance : (Plus.modelFunctor A).IsTriangulated :=
  inferInstanceAs (_ ⋙ _ : _ ⥤ _).IsTriangulated

instance : (injectiveModel A).functor.CommShift ℤ :=
  inferInstanceAs ((Plus.modelFunctor A).CommShift ℤ)

instance : (injectiveModel A).functor.IsTriangulated :=
  inferInstanceAs (Plus.modelFunctor A).IsTriangulated

instance : (injectiveModel A).inverse.CommShift ℤ :=
  (injectiveModel A).toAdjunction.rightAdjointCommShift ℤ

instance : (injectiveModel A).inverse.IsTriangulated :=
  have := (injectiveModel A).toAdjunction.commShift_of_leftAdjoint ℤ
  (injectiveModel A).toAdjunction.isTriangulated_rightAdjoint

variable (F : A ⥤ B) [F.Additive]

/-- The right derived functor, on complexes of injectives. -/
def rightDerivedIsoModel :
    (injectiveModel A).inverse ⋙ (InjectiveObject.ι A).mapHomotopyCategoryPlus ⋙
      F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅ F.rightDerivedFunctorPlus :=
  isoWhiskerLeft (injectiveModel A).inverse F.rightDerivedModelIso.symm ≪≫
    (associator _ _ _).symm ≪≫ isoWhiskerRight (injectiveModel A).counitIso _ ≪≫ leftUnitor _

/-- The right derived functor commutes with shifts. As some of these functors have other structures
of this kind, this is an instance only where asked for. -/
@[implicit_reducible]
def rightDerivedPlusCommShift : F.rightDerivedFunctorPlus.CommShift ℤ :=
  CommShift.ofIso F.rightDerivedIsoModel ℤ

attribute [local instance] rightDerivedPlusCommShift

/-- The right derived functor is triangulated. -/
theorem isTriangulated_rightDerivedFunctorPlus : F.rightDerivedFunctorPlus.IsTriangulated :=
  have := CommShift.ofIso_compatibility F.rightDerivedIsoModel ℤ
  isTriangulated_of_iso F.rightDerivedIsoModel

end CategoryTheory.Functor
