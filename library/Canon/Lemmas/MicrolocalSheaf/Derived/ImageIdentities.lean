import Canon.Lemmas.MicrolocalSheaf.Derived.StalkPlus

/-!
# Identities for inverse and direct images on bounded below derived categories

Inverse images compose and preserve identities, direct images preserve identities, a homeomorphism
has an invertible unit, and an exact functor is its own right derived functor, so that the closed
cut is inverse image to the closed subset followed by direct image.
-/

universe w w₁ w₂ u v₁ v₂ u₁ u₂

open CategoryTheory Limits TopologicalSpace Topology

noncomputable section

namespace CategoryTheory

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]

/-- An exact functor is its own right derived functor on bounded below derived categories. -/
def Functor.rightDerivedPlusIsoOfExact (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [EnoughInjectives A] :
    F.rightDerivedFunctorPlus ≅ F.mapDerivedPlus :=
  DerivedCategory.Plus.natIsoOfModel (F.rightDerivedModelIso ≪≫
    Functor.isoWhiskerLeft _ F.mapDerivedPlusFactors.symm ≪≫ (Functor.associator _ _ _).symm)

end CategoryTheory

namespace TopCat.Sheaf.Microlocal

variable {R : Type u} [Ring R] {X Y Z : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]

/-- The inverse image along the identity of sheaves. -/
def pullbackIdentityIso (X : TopCat.{u}) :
    pullback (ModuleCat.{u} R) (𝟙 X) ≅ 𝟭 (TopCat.Sheaf (ModuleCat.{u} R) X) :=
  Adjunction.leftAdjointUniq
    ((pullbackPushforwardAdjunction (ModuleCat.{u} R) (𝟙 X)).ofNatIsoRight
      (Iso.refl _ : pushforward (ModuleCat.{u} R) (𝟙 X) ≅ 𝟭 _)) Adjunction.id

/-- Inverse images compose. -/
def inverseImagePlusCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    inverseImagePlus R g ⋙ inverseImagePlus R f ≅ inverseImagePlus R (f ≫ g) :=
  haveI : PreservesFiniteLimits (pullback (ModuleCat.{u} R) g ⋙ pullback (ModuleCat.{u} R) f) :=
    comp_preservesFiniteLimits _ _
  haveI : PreservesFiniteColimits (pullback (ModuleCat.{u} R) g ⋙ pullback (ModuleCat.{u} R) f) :=
    comp_preservesFiniteColimits _ _
  (Functor.mapDerivedPlusComp _ _).symm ≪≫ NatIso.mapDerivedPlus (pullbackCompIso R f g)

/-- Equal maps have isomorphic inverse images. -/
def inverseImagePlusCongr {f g : X ⟶ Y} (h : f = g) :
    inverseImagePlus R f ≅ inverseImagePlus R g :=
  NatIso.mapDerivedPlus (eqToIso (congrArg (pullback (ModuleCat.{u} R)) h))

/-- The inverse images along the two sides of a commutative square agree. -/
def inverseImagePlusSquareIso {W : TopCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ W} {g' : W ⟶ Z}
    (h : f ≫ g = f' ≫ g') :
    inverseImagePlus R g ⋙ inverseImagePlus R f ≅ inverseImagePlus R g' ⋙ inverseImagePlus R f' :=
  inverseImagePlusCompIso f g ≪≫ inverseImagePlusCongr h ≪≫ (inverseImagePlusCompIso f' g').symm

variable (R) in
/-- The inverse image along the identity is the identity. -/
def inverseImagePlusIdIso (X : TopCat.{u}) : inverseImagePlus R (𝟙 X) ≅ 𝟭 (DPlus R X) :=
  NatIso.mapDerivedPlus (pullbackIdentityIso X) ≪≫ Functor.mapDerivedPlusId _

variable (R) in
/-- The direct image along the identity is the identity. -/
def directImagePlusIdIso (X : TopCat.{u}) : directImagePlus R (𝟙 X) ≅ 𝟭 (DPlus R X) :=
  ((directImageAdjunction R (𝟙 X)).ofNatIsoLeft (inverseImagePlusIdIso R X)).rightAdjointUniq
    Adjunction.id

/-- Equal maps have isomorphic direct images. -/
def directImagePlusCongr {f g : X ⟶ Y} (h : f = g) :
    directImagePlus R f ≅ directImagePlus R g :=
  ((directImageAdjunction R f).ofNatIsoLeft (inverseImagePlusCongr h)).rightAdjointUniq
    (directImageAdjunction R g)

/-- A map followed by a retraction has direct image composing to the identity. -/
def directImagePlusSectionIso {i : X ⟶ Y} {q : Y ⟶ X} (h : i ≫ q = 𝟙 X) :
    directImagePlus R i ⋙ directImagePlus R q ≅ 𝟭 (DPlus R X) :=
  (directImageCompIso R i q).symm ≪≫ directImagePlusCongr h ≪≫ directImagePlusIdIso R X

/-- A map followed by a retraction has inverse image composing to the identity. -/
def inverseImagePlusSectionIso {i : X ⟶ Y} {q : Y ⟶ X} (h : i ≫ q = 𝟙 X) :
    inverseImagePlus R q ⋙ inverseImagePlus R i ≅ 𝟭 (DPlus R X) :=
  inverseImagePlusCompIso i q ≪≫ inverseImagePlusCongr h ≪≫ inverseImagePlusIdIso R X

/-- Inverse and direct image along a homeomorphism compose to the identity. -/
def homeomorphImageIso (e : X ≅ Y) :
    inverseImagePlus R e.hom ⋙ directImagePlus R e.hom ≅ 𝟭 (DPlus R Y) :=
  let eq : DPlus R Y ≌ DPlus R X := CategoryTheory.Equivalence.mk (inverseImagePlus R e.hom)
    (inverseImagePlus R e.inv) (inverseImagePlusSectionIso e.inv_hom_id).symm
    (inverseImagePlusSectionIso e.hom_inv_id)
  have : IsIso (directImageAdjunction R e.hom).unit :=
    have : (inverseImagePlus R e.hom).IsEquivalence := eq.isEquivalence_functor
    inferInstance
  (asIso (directImageAdjunction R e.hom).unit).symm

variable (R) in
/-- The closed cut is inverse image to the closed subset followed by direct image. -/
def cutClosedPlusIso (C : Closeds X) :
    cutClosedPlus R C ≅
      inverseImagePlus R (closedIncl C) ⋙ directImagePlus R (closedIncl C) :=
  haveI : PreservesFiniteLimits (pushforward (ModuleCat.{u} R) (closedIncl C)) :=
    haveI := (pullbackPushforwardAdjunction (ModuleCat.{u} R)
      (closedIncl C)).rightAdjoint_preservesLimits.{0, 0}
    inferInstance
  haveI := pushforward_preservesFiniteColimits (R := R) (isClosedEmbedding_closedIncl C)
  haveI : PreservesFiniteLimits (pullback (ModuleCat.{u} R) (closedIncl C) ⋙
      pushforward (ModuleCat.{u} R) (closedIncl C)) := comp_preservesFiniteLimits _ _
  haveI : PreservesFiniteColimits (pullback (ModuleCat.{u} R) (closedIncl C) ⋙
      pushforward (ModuleCat.{u} R) (closedIncl C)) := comp_preservesFiniteColimits _ _
  Functor.mapDerivedPlusComp (pullback (ModuleCat.{u} R) (closedIncl C))
      (pushforward (ModuleCat.{u} R) (closedIncl C)) ≪≫
    Functor.isoWhiskerLeft _ (Functor.rightDerivedPlusIsoOfExact _).symm

end TopCat.Sheaf.Microlocal
