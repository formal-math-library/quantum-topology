import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedOperator
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Family

/-!
# Composites of exact functors that depend on an object

Let `E X` be exact functors that depend on an object `X` of a site, and `G` an exact functor. The
derived functors of the composites of `G` with `E X` are the composites of the derived functors.

## Main definitions and results

* `WebsterWilliamson.mapDerivedPlusComp_inv_naturality`: transformations of composites.
* `WebsterWilliamson.derivedFamilyCompIso`: the composites with a functor `G`.
* `WebsterWilliamson.mapsSheafCompIso`: the sheaves of the maps from the values of `G`.
-/

open CategoryTheory DerivedCategory Limits StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] {F : A ⥤ B}
  {G G' : B ⥤ C} [F.Additive] [G.Additive] [G'.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits G'] [PreservesFiniteColimits G']

theorem mapDerivedPlus_smul {R : Type*} [Ring R] [Linear R C] (r : R) (α : G ⟶ G') :
    NatTrans.mapDerivedPlus (r • α) = r • NatTrans.mapDerivedPlus α := by
  have h : NatTrans.mapDerived (r • α) = r • NatTrans.mapDerived α :=
    Localization.natTrans_ext Q (HomologicalComplex.quasiIso B (ComplexShape.up ℤ)) fun K ↦ by
      have : (NatTrans.mapHomologicalComplex (r • α) (ComplexShape.up ℤ)).app K =
        r • (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app K := rfl
      rw [NatTrans.app_smul, NatTrans.mapDerived_app, NatTrans.mapDerived_app, this,
        Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
  refine NatTrans.ext (funext fun X ↦ Plus.ι.map_injective ?_)
  rw [NatTrans.app_smul, Functor.map_smul, NatTrans.ι_map_mapDerivedPlus_app,
    NatTrans.ι_map_mapDerivedPlus_app, h]
  rfl

theorem mapDerivedPlusComp_inv_naturality [PreservesFiniteLimits (F ⋙ G)]
    [PreservesFiniteColimits (F ⋙ G)] [PreservesFiniteLimits (F ⋙ G')]
    [PreservesFiniteColimits (F ⋙ G')] (α : G ⟶ G') :
    (F.mapDerivedPlusComp G).inv ≫ NatTrans.mapDerivedPlus (Functor.whiskerLeft F α) =
      Functor.whiskerLeft F.mapDerivedPlus (NatTrans.mapDerivedPlus α) ≫
        (F.mapDerivedPlusComp G').inv :=
  Localization.natTrans_ext Plus.Qh (HomotopyCategory.Plus.quasiIso A) fun K ↦ by
    have key {X Y Z T U V W M : Plus C} {c : X ⟶ Y} {d : Y ⟶ Z} (φ' : Z ≅ T) {φ : Y ⟶ U} {m : U ⟶ T}
        {a : X ⟶ V} {c' : V ⟶ Z} {f : X ⟶ W} {g : W ⟶ U} {f' : V ⟶ M} {g' : M ⟶ T} {b : W ⟶ M}
        (h₁ : c ≫ φ = f ≫ g) (h₂ : c' ≫ φ'.hom = f' ≫ g') (h₃ : d ≫ φ'.hom = φ ≫ m)
        (h₄ : b ≫ g' = g ≫ m) (h₅ : f ≫ b = a ≫ f') : c ≫ d = a ≫ c' := by
      rw [← cancel_mono φ'.hom, Category.assoc, Category.assoc, h₃, h₂, reassoc_of% h₁, ← h₄,
        reassoc_of% h₅]
    exact key ((F ⋙ G').mapDerivedPlusFactors.app K) (mapDerivedPlusComp_app_Qh F G K)
      (mapDerivedPlusComp_app_Qh F G' K) (mapDerivedPlus_app_Qh (Functor.whiskerLeft F α) K)
      (mapDerivedPlus_app_Qh α (F.mapHomotopyCategoryPlus.obj K))
      ((NatTrans.mapDerivedPlus α).naturality (F.mapDerivedPlusFactors.hom.app K))

end

section

variable {C A : Type*} [Category* C] [Category* A] [Abelian A] [HasDerivedCategory A]
  {E E' : C ⥤ A ⥤ A} [∀ X, (E.obj X).Additive] [∀ X, PreservesFiniteLimits (E.obj X)]
  [∀ X, PreservesFiniteColimits (E.obj X)] [∀ X, (E'.obj X).Additive]
  [∀ X, PreservesFiniteLimits (E'.obj X)] [∀ X, PreservesFiniteColimits (E'.obj X)] {G : A ⥤ A}
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Composites of exact functors that depend on an object with an exact functor, on complexes. -/
def derivedFamilyCompIso (i : ∀ X, G ⋙ E.obj X ≅ E'.obj X) (h : ∀ {X Y : C} (f : X ⟶ Y),
      Functor.whiskerLeft G (E.map f) ≫ (i Y).hom = (i X).hom ≫ E'.map f) :
    derivedFamily E ⋙ (Functor.whiskeringLeft _ _ _).obj G.mapDerivedPlus ≅ derivedFamily E' :=
  have (X : C) : PreservesFiniteLimits (G ⋙ E.obj X) := inferInstance
  have (X : C) : PreservesFiniteColimits (G ⋙ E.obj X) := inferInstance
  NatIso.ofComponents (fun X ↦ (G.mapDerivedPlusComp (E.obj X)).symm ≪≫ NatIso.mapDerivedPlus (i X))
    fun {X Y} f ↦ by
      have h₁ := mapDerivedPlusComp_inv_naturality (F := G) (E.map f)
      have h₂ := congrArg NatTrans.mapDerivedPlus (h f)
      rw [mapDerivedPlus_comp, mapDerivedPlus_comp] at h₂
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)

end

/-- The sheaves of the maps from the values of a functor `G`. -/
def mapsSheafCompIso {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C]
    (J : GrothendieckTopology C) {R : Type} [CommRing R] {D : Type*} [Category* D] [Preadditive D]
    [Linear R D] [LocallySmall.{0} D] {E E' : C ⥤ D ⥤ D} {G : D ⥤ D}
    (i : E ⋙ (Functor.whiskeringLeft _ _ _).obj G ≅ E') (L : D) :
    G.op ⋙ (mapsSheaf J R E).obj L ≅ (mapsSheaf J R E').obj L :=
  Functor.isoWhiskerRight (NatIso.op ((flipFunctor _ _ _).mapIso i)).symm (Functor.opHom _ _ ⋙
    (Functor.whiskeringRight _ _ _).obj ((mapsTo R).obj L) ⋙ presheafToSheaf J _)

end WebsterWilliamson
