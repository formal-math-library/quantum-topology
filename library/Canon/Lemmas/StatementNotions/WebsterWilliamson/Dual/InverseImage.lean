import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.FamilyComp
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Derived

/-!
# Sheaves of maps and inverse images

Let `u` be a fully faithful functor of sites, such that the inverse image of sheaves along `u` is an
equivalence. Then the sheaf of the maps between the inverse images of two complexes is the inverse
image of the sheaf of the maps between the complexes.

## Main definitions and results

* `WebsterWilliamson.extendedRestrictionIso`: the restrictions to objects, extended by zero.
* `WebsterWilliamson.sheafMapsInverseImageIso`: the sheaves of maps.
-/

open CategoryTheory DerivedCategory Functor Limits MonoidalCategory Opposite
  StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section Derived

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] {F F' : A ⥤ B}
  {G : B ⥤ C} [F.Additive] [F'.Additive] [G.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

theorem mapDerivedPlusComp_inv_whiskerRight [PreservesFiniteLimits (F ⋙ G)]
    [PreservesFiniteColimits (F ⋙ G)] [PreservesFiniteLimits (F' ⋙ G)]
    [PreservesFiniteColimits (F' ⋙ G)] (α : F ⟶ F') :
    (F.mapDerivedPlusComp G).inv ≫ NatTrans.mapDerivedPlus (whiskerRight α G) =
      whiskerRight (NatTrans.mapDerivedPlus α) G.mapDerivedPlus ≫
        (F'.mapDerivedPlusComp G).inv :=
  Localization.natTrans_ext Plus.Qh (HomotopyCategory.Plus.quasiIso A) fun K ↦ by
    have h₁ := mapDerivedPlusComp_app_Qh F G K
    have h₂ := mapDerivedPlusComp_app_Qh F' G K
    have h₃ := mapDerivedPlus_app_Qh (whiskerRight α G) K
    have h₄ := congrArg G.mapDerivedPlus.map (mapDerivedPlus_app_Qh α K)
    have h₅ := G.mapDerivedPlusFactors.hom.naturality ((homotopyMap α).app K)
    rw [G.mapDerivedPlus.map_comp, G.mapDerivedPlus.map_comp] at h₄
    have key {X Y Z T U V W M : Plus C} {c : X ⟶ Y} {d : Y ⟶ Z} (φ' : Z ≅ T) {φ : Y ⟶ U} {m : U ⟶ T}
        {a : X ⟶ V} {c' : V ⟶ Z} {f : X ⟶ W} {g : W ⟶ U} {f' : V ⟶ M} {g' : M ⟶ T} {b : W ⟶ M}
        (h₁ : c ≫ φ = f ≫ g) (h₂ : c' ≫ φ'.hom = f' ≫ g') (h₃ : d ≫ φ'.hom = φ ≫ m)
        (h₄ : a ≫ f' = f ≫ b) (h₅ : b ≫ g' = g ≫ m) : c ≫ d = a ≫ c' := by
      rw [← cancel_mono φ'.hom, Category.assoc, Category.assoc, h₃, h₂, reassoc_of% h₁,
        reassoc_of% h₄, h₅]
    exact key ((F' ⋙ G).mapDerivedPlusFactors.app K) h₁ h₂ h₃ h₄ h₅

end Derived

section Family

variable {C A B : Type*} [Category* C] [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] {E : C ⥤ A ⥤ A} {E' : C ⥤ B ⥤ B}
  [∀ X, (E.obj X).Additive] [∀ X, PreservesFiniteLimits (E.obj X)]
  [∀ X, PreservesFiniteColimits (E.obj X)] [∀ X, (E'.obj X).Additive]
  [∀ X, PreservesFiniteLimits (E'.obj X)] [∀ X, PreservesFiniteColimits (E'.obj X)] {G : B ⥤ A}
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Exact functors that depend on an object and commute with an exact functor, on complexes. -/
def derivedFamilySquare (i : ∀ X, G ⋙ E.obj X ≅ E'.obj X ⋙ G) (h : ∀ {X Y : C} (f : X ⟶ Y),
      whiskerLeft G (E.map f) ≫ (i Y).hom = (i X).hom ≫ whiskerRight (E'.map f) G) :
    G.mapDerivedPlus ⋙ (derivedFamily E).flip ≅
      (derivedFamily E').flip ⋙ (whiskeringRight C _ _).obj G.mapDerivedPlus :=
  have (X : C) : PreservesFiniteLimits (G ⋙ E.obj X) := inferInstance
  have (X : C) : PreservesFiniteColimits (G ⋙ E.obj X) := inferInstance
  have (X : C) : PreservesFiniteLimits (E'.obj X ⋙ G) := inferInstance
  have (X : C) : PreservesFiniteColimits (E'.obj X ⋙ G) := inferInstance
  let j (X : C) : G.mapDerivedPlus ⋙ (E.obj X).mapDerivedPlus ≅
      (E'.obj X).mapDerivedPlus ⋙ G.mapDerivedPlus :=
    (G.mapDerivedPlusComp (E.obj X)).symm ≪≫ NatIso.mapDerivedPlus (i X) ≪≫
      (E'.obj X).mapDerivedPlusComp G
  have hj {X Y : C} (f : X ⟶ Y) :
      whiskerLeft G.mapDerivedPlus (NatTrans.mapDerivedPlus (E.map f)) ≫ (j Y).hom =
        (j X).hom ≫ whiskerRight (NatTrans.mapDerivedPlus (E'.map f)) G.mapDerivedPlus := by
    have h₁ := mapDerivedPlusComp_inv_naturality (F := G) (E.map f)
    have h₂ := congrArg NatTrans.mapDerivedPlus (h f)
    have h₃ := mapDerivedPlusComp_inv_whiskerRight (G := G) (E'.map f)
    rw [mapDerivedPlus_comp, mapDerivedPlus_comp] at h₂
    have key {P Q R S T U V W : Plus B ⥤ Plus A} {w : P ⟶ Q} {c : P ⟶ R} {c' : Q ⟶ S} {p : R ⟶ S}
        {m : R ⟶ T} {m' : S ⟶ U} {q : T ⟶ U} (d : T ≅ V) (d' : U ≅ W) {w' : V ⟶ W}
        (h₁ : c ≫ p = w ≫ c') (h₂ : p ≫ m' = m ≫ q) (h₃ : d.inv ≫ q = w' ≫ d'.inv) :
        w ≫ c' ≫ m' ≫ d'.hom = (c ≫ m ≫ d.hom) ≫ w' := by
      rw [← reassoc_of% h₁, reassoc_of% h₂, (Iso.inv_comp_eq d).1 h₃]
      simp
    exact key _ _ h₁ h₂ h₃
  NatIso.ofComponents (fun K ↦ NatIso.ofComponents (fun X ↦ (j X).app K)
    fun f ↦ congr_app (hj f) K) fun f ↦ NatTrans.ext (funext fun X ↦ (j X).hom.naturality f)

end Family

section Site

variable {C C' : Type 1} [Category.{0} C] [Category.{0} C'] (R : Type) [CommRing R] (u : C ⥤ C')

section

variable [u.Full] [u.Faithful]

/-- A fully faithful functor does not change the linear combinations of maps to an object. -/
def freeMapsIso (X : C) :
    yoneda.obj X ⋙ ModuleCat.free R ≅ u.op ⋙ yoneda.obj (u.obj X) ⋙ ModuleCat.free R :=
  isoWhiskerRight (NatIso.ofComponents fun _ ↦ (FullyFaithful.ofFullyFaithful u).homEquiv.toIso :
    yoneda.obj X ≅ u.op ⋙ yoneda.obj (u.obj X)) (ModuleCat.free R)

theorem map_comp_freeMapsIso {X Y : C} (f : X ⟶ Y) :
    Functor.whiskerRight (yoneda.map f) (ModuleCat.free R) ≫ (freeMapsIso R u Y).hom =
      (freeMapsIso R u X).hom ≫
        Functor.whiskerLeft u.op (Functor.whiskerRight (yoneda.map (u.map f)) _) :=
  NatTrans.ext (funext fun _ ↦ ((ModuleCat.free R).map_comp _ _).symm.trans
    ((congrArg (ModuleCat.free R).map (ConcreteCategory.hom_ext _ _ fun g ↦ u.map_comp g f)).trans
      ((ModuleCat.free R).map_comp _ _)))

end

variable [EssentiallySmall.{0} C] [EssentiallySmall.{0} C'] (J : GrothendieckTopology C)
  (J' : GrothendieckTopology C') [u.IsContinuous J J'] [u.IsCocontinuous J J']

/-- The inverse image of presheaves commutes with sheafification. -/
def sheafifyInverseImageIso :
    (whiskeringLeft _ _ _).obj u.op ⋙ presheafToSheaf J (ModuleCat.{0} R) ≅
      presheafToSheaf J' _ ⋙ u.sheafPushforwardContinuous _ J J' :=
  have (P : Cᵒᵖ ⥤ ModuleCat.{0} R) : u.op.HasPointwiseRightKanExtension P := fun X ↦
    have : HasLimitsOfShape (StructuredArrow X u.op) (ModuleCat.{0} R) :=
      hasLimitsOfShape_of_essentiallySmall.{0, 0} _ _
    inferInstance
  u.pushforwardContinuousSheafificationCompatibility _ J J'

theorem map_comp_sheafifyInverseImageIso {P Q : Cᵒᵖ ⥤ ModuleCat.{0} R}
    {P' Q' : C'ᵒᵖ ⥤ ModuleCat.{0} R} {p : P ⟶ Q} {q : P' ⟶ Q'} {a : P ⟶ u.op ⋙ P'}
    {b : Q ⟶ u.op ⋙ Q'} (h : p ≫ b = a ≫ whiskerLeft u.op q) :
    (presheafToSheaf J _).map p ≫ (presheafToSheaf J _).map b ≫
        (sheafifyInverseImageIso R u J J').hom.app Q' =
      ((presheafToSheaf J _).map a ≫ (sheafifyInverseImageIso R u J J').hom.app P') ≫
        (u.sheafPushforwardContinuous _ J J').map ((presheafToSheaf J' _).map q) := by
  have h' := (sheafifyInverseImageIso R u J J').hom.naturality q
  rw [← Functor.map_comp_assoc, h, Functor.map_comp_assoc, Category.assoc]
  exact congrArg (_ ≫ ·) h'

variable [u.Full] [u.Faithful]

/-- The restriction to an object, extended by zero, commutes with inverse images. -/
def extendedRestrictionIso (X : C) :
    u.sheafPushforwardContinuous _ J J' ⋙ (extendedRestriction J R).obj X ≅
      (extendedRestriction J' R).obj (u.obj X) ⋙ u.sheafPushforwardContinuous _ J J' :=
  NatIso.ofComponents (fun K ↦ (presheafToSheaf J _).mapIso
      (whiskerRightIso (freeMapsIso R u X) (u.op ⋙ K.obj)) ≪≫
        (sheafifyInverseImageIso R u J J').app ((yoneda.obj (u.obj X) ⋙ ModuleCat.free R) ⊗ K.obj))
    fun f ↦ map_comp_sheafifyInverseImageIso R u J J'
      (p := (yoneda.obj X ⋙ ModuleCat.free R) ◁ whiskerLeft u.op f.hom)
      (q := (yoneda.obj (u.obj X) ⋙ ModuleCat.free R) ◁ f.hom) (whisker_exchange _ _)

theorem whiskerLeft_comp_extendedRestrictionIso {X Y : C} (f : X ⟶ Y) :
    whiskerLeft (u.sheafPushforwardContinuous _ J J') ((extendedRestriction J R).map f) ≫
        (extendedRestrictionIso R u J J' Y).hom =
      (extendedRestrictionIso R u J J' X).hom ≫
        whiskerRight ((extendedRestriction J' R).map (u.map f)) _ :=
  NatTrans.ext (funext fun K ↦ map_comp_sheafifyInverseImageIso R u J J'
    (p := whiskerRight (yoneda.map f) (ModuleCat.free R) ▷ (u.op ⋙ K.obj))
    (q := whiskerRight (yoneda.map (u.map f)) (ModuleCat.free R) ▷ K.obj)
    ((comp_whiskerRight _ _ _).symm.trans ((congrArg (· ▷ (u.op ⋙ K.obj))
      (map_comp_freeMapsIso R u f)).trans (comp_whiskerRight _ _ _))))

variable {R u J J'}

/-- Let a fully faithful functor `G` take the functors `E' (u X)` to the functors `E X`. Then the
sheaves of the maps between the values of `G` are inverse images. -/
def mapsSheafInverseImageIso {D D' : Type*} [Category* D] [Category* D'] [Preadditive D]
    [Preadditive D'] [Linear R D] [Linear R D'] [LocallySmall.{0} D] [LocallySmall.{0} D']
    {E : C ⥤ D ⥤ D} {E' : C' ⥤ D' ⥤ D'} {G : D' ⥤ D} [G.Full] [G.Faithful] [G.Additive]
    [G.Linear R] (e : G ⋙ E.flip ≅ (u ⋙ E').flip ⋙ (whiskeringRight _ _ _).obj G) (L : D') :
    G.op ⋙ (mapsSheaf J R E).obj (G.obj L) ≅
      (mapsSheaf J' R E').obj L ⋙ u.sheafPushforwardContinuous _ J J' :=
  mapsSheafIso J e (mapsToFullyFaithful R G L) ≪≫
    isoWhiskerLeft ((mapsPresheaf R E').obj L) (sheafifyInverseImageIso R u J J')

instance : (u.sheafPushforwardContinuous (ModuleCat.{0} R) J J').Additive where

instance : (u.sheafPushforwardContinuous (ModuleCat.{0} R) J J').Linear R where

variable [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))]
  [HasDerivedCategory (Sheaf J' (ModuleCat.{0} R))]
  [LocallySmall.{0} (Plus (Sheaf J (ModuleCat.{0} R)))]
  [LocallySmall.{0} (Plus (Sheaf J' (ModuleCat.{0} R)))]
  [(u.sheafPushforwardContinuous (ModuleCat.{0} R) J J').IsEquivalence]

/-- The restrictions of complexes to objects, extended by zero, commute with inverse images. -/
def derivedRestrictionIso :
    (u.sheafPushforwardContinuous (ModuleCat.{0} R) J J').mapDerivedPlus ⋙
        (derivedRestriction J R).flip ≅
      (u ⋙ derivedRestriction J' R).flip ⋙ (whiskeringRight _ _ _).obj
        (u.sheafPushforwardContinuous _ J J').mapDerivedPlus :=
  have (X : C) : ((u ⋙ extendedRestriction J' R).obj X).Additive :=
    inferInstanceAs ((extendedRestriction J' R).obj (u.obj X)).Additive
  have (X : C) : PreservesFiniteLimits ((u ⋙ extendedRestriction J' R).obj X) :=
    inferInstanceAs (PreservesFiniteLimits ((extendedRestriction J' R).obj (u.obj X)))
  have (X : C) : PreservesFiniteColimits ((u ⋙ extendedRestriction J' R).obj X) :=
    inferInstanceAs (PreservesFiniteColimits ((extendedRestriction J' R).obj (u.obj X)))
  derivedFamilySquare (E' := u ⋙ extendedRestriction J' R)
      (extendedRestrictionIso R u J J') (whiskerLeft_comp_extendedRestrictionIso R u J J')

/-- The sheaf of the maps between the inverse images of two complexes is the inverse image of the
sheaf of the maps between the complexes. -/
def sheafMapsInverseImageIso (L : Plus (Sheaf J' (ModuleCat.{0} R))) :
    (u.sheafPushforwardContinuous (ModuleCat.{0} R) J J').mapDerivedPlus.op ⋙
        (sheafMaps J R).obj ((u.sheafPushforwardContinuous _ J J').mapDerivedPlus.obj L) ≅
      (sheafMaps J' R).obj L ⋙ u.sheafPushforwardContinuous _ J J' :=
  mapsSheafInverseImageIso derivedRestrictionIso L

end Site

end WebsterWilliamson
