import Canon.Lemmas.MicrolocalSheaf.Derived.Plus
import Canon.Lemmas.MicrolocalSheaf.Derived.SheafFunctors
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Inverse and direct images on bounded below derived categories of sheaves

The inverse image and the right derived direct image along a continuous map are adjoint,
triangulated functors between bounded below derived categories of sheaves of modules. On complexes
of injectives the direct image is computed termwise, which gives its compatibility with
composition, and isomorphisms are detected on stalks.
-/

universe w w₁ w₂ w₃ v₁ v₂ u₁ u₂ u

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace CategoryTheory.Functor

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]

instance (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    G.mapDerivedPlus.CommShift ℤ :=
  inferInstanceAs ((DerivedCategory.TStructure.t.plus.lift _ _).CommShift ℤ)

instance (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    G.mapDerivedPlus.IsTriangulated := by
  dsimp only [mapDerivedPlus]
  exact ObjectProperty.isTriangulated_lift _ _ _

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

open CategoryTheory.Functor

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
  {G : A ⥤ B} {F : B ⥤ A} [G.PreservesMonomorphisms] (adj : G ⊣ F)

/-- A right adjoint of a functor preserving monomorphisms, on injective objects. -/
def onInjectives : InjectiveObject B ⥤ InjectiveObject A :=
  ObjectProperty.lift _ (InjectiveObject.ι B ⋙ F) fun I ↦ adj.map_injective I.obj I.property

instance [F.Additive] : adj.onInjectives.Additive where
  map_add := by intros; exact ObjectProperty.hom_ext _ F.map_add

/-- On complexes of injectives the right derived functor of a right adjoint of a functor
preserving monomorphisms is that functor applied termwise. -/
def rightDerivedOnInjectivesIso [F.Additive] [EnoughInjectives B] :
    DerivedCategory.Plus.modelFunctor B ⋙ F.rightDerivedFunctorPlus ≅
      adj.onInjectives.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.modelFunctor A :=
  F.rightDerivedModelIso ≪≫ (associator _ _ _).symm ≪≫
    isoWhiskerRight
      (mapHomotopyCategoryPlusCompIso (H := InjectiveObject.ι B ⋙ F) (Iso.refl _) ≪≫
        (mapHomotopyCategoryPlusCompIso (H := InjectiveObject.ι B ⋙ F)
          (F := adj.onInjectives) (G := InjectiveObject.ι A) (Iso.refl _)).symm) _ ≪≫
    associator _ _ _

end CategoryTheory.Adjunction

namespace TopCat.Sheaf.Microlocal

variable {R : Type u} [Ring R] {X Y Z : TopCat.{u}}
  [HasDerivedCategory.{w₁} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w₂} (TopCat.Sheaf (ModuleCat.{u} R) Y)]
  [HasDerivedCategory.{w₃} (TopCat.Sheaf (ModuleCat.{u} R) Z)]

variable (R)

/-- The inverse image on bounded below derived categories. -/
abbrev inverseImagePlus (f : X ⟶ Y) :
    DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) Y) ⥤
      DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) X) :=
  (pullback (ModuleCat.{u} R) f).mapDerivedPlus

/-- The right derived direct image on bounded below derived categories. -/
abbrev directImagePlus (f : X ⟶ Y) :
    DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) X) ⥤
      DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) Y) :=
  (pushforward (ModuleCat.{u} R) f).rightDerivedFunctorPlus

/-- The inverse image is left adjoint to the derived direct image. -/
def directImageAdjunction (f : X ⟶ Y) :
    inverseImagePlus R f ⊣ directImagePlus R f :=
  (pullbackPushforwardAdjunction (ModuleCat.{u} R) f).derivedPlus

/-- The direct image commutes with shifts, as the right adjoint of a functor that does. As the
direct image is one of Mathlib's derived functors, this is an instance only where asked for. -/
@[implicit_reducible]
def directImagePlusCommShift (f : X ⟶ Y) : (directImagePlus R f).CommShift ℤ :=
  (directImageAdjunction R f).rightAdjointCommShift ℤ

attribute [local instance] directImagePlusCommShift

instance (f : X ⟶ Y) : (directImagePlus R f).Additive :=
  (directImageAdjunction R f).right_adjoint_additive

instance (f : X ⟶ Y) : (directImagePlus R f).IsTriangulated :=
  have := (directImageAdjunction R f).commShift_of_leftAdjoint ℤ
  (directImageAdjunction R f).isTriangulated_rightAdjoint

/-- The inverse image along a composite of sheaf pullbacks. -/
def pullbackCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullback (ModuleCat.{u} R) g ⋙ pullback (ModuleCat.{u} R) f ≅
      pullback (ModuleCat.{u} R) (f ≫ g) :=
  Adjunction.leftAdjointUniq
    ((pullbackPushforwardAdjunction _ g).comp (pullbackPushforwardAdjunction _ f))
    (pullbackPushforwardAdjunction _ (f ≫ g))

/-- The direct image along a composite is the composite of the direct images. -/
def directImageCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    directImagePlus R (f ≫ g) ≅
      directImagePlus R f ⋙ directImagePlus R g :=
  let af := pullbackPushforwardAdjunction (ModuleCat.{u} R) f
  let ag := pullbackPushforwardAdjunction (ModuleCat.{u} R) g
  let afg := pullbackPushforwardAdjunction (ModuleCat.{u} R) (f ≫ g)
  DerivedCategory.Plus.natIsoOfModel
    (afg.rightDerivedOnInjectivesIso ≪≫
      Functor.isoWhiskerRight
        (Functor.mapHomotopyCategoryPlusCompIso
          (F := af.onInjectives) (G := ag.onInjectives)
          (H := afg.onInjectives) (Iso.refl _)).symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ag.rightDerivedOnInjectivesIso.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight af.rightDerivedOnInjectivesIso.symm _ ≪≫
      Functor.associator _ _ _)

variable {R}

/-- A morphism of the bounded below derived category is an isomorphism if its cohomology sheaves
induce isomorphisms on all stalks. -/
theorem isIso_of_stalk {F G : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) X)} (φ : F ⟶ G)
    (h : ∀ (n : ℤ) (x : X),
      IsIso ((moduleStalk R x).map ((DerivedCategory.Plus.homologyFunctor _ n).map φ))) :
    IsIso φ := by
  rw [DerivedCategory.Plus.isIso_iff]
  intro n
  rw [TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
  exact h n

/-- An object of the bounded below derived category is zero if its cohomology sheaves have zero
stalks. -/
theorem isZero_of_stalk {F : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) X)}
    (h : ∀ (n : ℤ) (x : X),
      IsZero ((moduleStalk R x).obj ((DerivedCategory.Plus.homologyFunctor _ n).obj F))) :
    IsZero F := by
  rw [IsZero.iff_id_eq_zero]
  have : IsIso (0 : F ⟶ F) := isIso_of_stalk _ fun n x ↦
    ⟨0, (h n x).eq_of_src _ _, (h n x).eq_of_src _ _⟩
  rw [← IsIso.hom_inv_id (0 : F ⟶ F), zero_comp]

end TopCat.Sheaf.Microlocal
