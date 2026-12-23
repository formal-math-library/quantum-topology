import Canon.Lemmas.MicrolocalSheaf.Derived.ImageIdentities
import Canon.Lemmas.MicrolocalSheaf.Derived.Model
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SupportPlus
import Canon.StatementNotions.WebsterWilliamson.DerivedMap

/-!
# Maps of derived functors and the recollement

A map of exact functors induces the same map on bounded below derived categories, whether one takes
the right derived functors or applies the functors to complexes.  So the derived functor of the
identity is the identity, and the maps of derived functors that start from the sections supported
in a closed subset and end in the restriction to it are the two maps of the recollement.
-/

universe w u

open CategoryTheory Limits TopologicalSpace DerivedCategory

noncomputable section

namespace WebsterWilliamson

section Complexes

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

/-- The comparison of an exact functor on bounded below derived categories with the functor on
complexes, in the derived category. -/
theorem ι_map_mapDerivedPlusFactors (H : A ⥤ B) [H.Additive] [PreservesFiniteLimits H]
    [PreservesFiniteColimits H] (K : HomotopyCategory.Plus A) :
    DerivedCategory.Plus.ι.map (H.mapDerivedPlusFactors.hom.app K) =
      H.mapDerivedCategoryFactorsh.hom.app K.obj :=
  congrArg (fun α ↦ NatTrans.app α K) ((TStructure.t.plus.fullyFaithfulι.whiskeringRight
    (HomotopyCategory.Plus A)).map_preimage (X := Plus.Qh ⋙ H.mapDerivedPlus)
    (Y := H.mapHomotopyCategoryPlus ⋙ Plus.Qh) (Functor.isoWhiskerLeft
      (HomotopyCategory.Plus.ι A) H.mapDerivedCategoryFactorsh).hom)

/-- On the class of a complex, the identity of the derived category is the functor that the identity
induces. -/
theorem mapDerivedId_app_Q (K : CochainComplex A ℤ) :
    Functor.mapDerivedId.hom.app (Q.obj K) = (𝟭 A).mapDerivedCategoryFactors.hom.app K := by
  let _ : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
      ((𝟭 A).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      (𝟭 (DerivedCategory A)) :=
    ⟨Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (NatIso.ofComponents fun K ↦
        HomologicalComplex.Hom.isoOfComponents fun _ ↦ Iso.refl _) _⟩
  refine (Localization.liftNatTrans_app DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) _ _ _ (𝟭 _) (𝟙 _) K).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.id_comp _).trans ?_)).trans (Category.comp_id _)
  exact (Category.comp_id _).trans ((Category.comp_id _).trans (Q.map_id K))

/-- On the class of a complex up to homotopy, the identity of the derived category is the functor
that the identity induces. -/
theorem mapDerivedId_app_Qh (K : HomotopyCategory A (ComplexShape.up ℤ)) :
    Functor.mapDerivedId.hom.app (Qh.obj K) = (𝟭 A).mapDerivedCategoryFactorsh.hom.app K := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  have h := Functor.mapDerivedId.hom.naturality ((quotientCompQhIso A).hom.app K)
  rw [mapDerivedId_app_Q] at h
  refine Eq.trans ?_ ((𝟭 A).mapDerivedCategoryFactorsh_hom_app K).symm
  refine ((Iso.eq_comp_inv ((quotientCompQhIso A).app K)).2 h.symm).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  exact ((congrArg (_ ≫ ·) (Qh.map_id _)).trans (Category.comp_id _)).symm

/-- On the class of a bounded below complex, the identity of the derived category is the functor
that the identity induces. -/
theorem mapDerivedPlusId_app_Qh (K : HomotopyCategory.Plus A) :
    (Functor.mapDerivedPlusId A).hom.app (Plus.Qh.obj K) =
      (𝟭 A).mapDerivedPlusFactors.hom.app K := by
  refine DerivedCategory.Plus.ι.map_injective ?_
  refine Eq.trans ?_ (ι_map_mapDerivedPlusFactors (𝟭 A) K).symm
  refine Eq.trans ?_ (mapDerivedId_app_Qh K.obj)
  refine (congrArg (fun α ↦ NatTrans.app α (Plus.Qh.obj K))
    ((TStructure.t.plus.fullyFaithfulι.whiskeringRight (DerivedCategory.Plus A)).map_preimage
      (X := (𝟭 A).mapDerivedPlus) (Y := 𝟭 _)
      (Functor.isoWhiskerLeft DerivedCategory.Plus.ι Functor.mapDerivedId ≪≫
        Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm).hom)).trans ?_
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)

variable {F G : A ⥤ B} [F.Additive] [G.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- A map of exact functors, on the class of a complex up to homotopy. -/
theorem mapDerived_app_Qh (τ : F ⟶ G) (K : HomotopyCategory A (ComplexShape.up ℤ)) :
    (NatTrans.mapDerived τ).app (Qh.obj K) ≫ G.mapDerivedCategoryFactorsh.hom.app K =
      F.mapDerivedCategoryFactorsh.hom.app K ≫
        Qh.map ((NatTrans.mapHomotopyCategory τ _).app K) := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  rw [Functor.mapDerivedCategoryFactorsh_hom_app, Functor.mapDerivedCategoryFactorsh_hom_app]
  have h₁ := (NatTrans.mapDerived τ).naturality ((quotientCompQhIso A).hom.app K)
  have h₂ := NatTrans.mapDerived_app τ K
  have h₃ := (quotientCompQhIso B).inv.naturality ((NatTrans.mapHomologicalComplex τ _).app K)
  dsimp at h₁ h₂ h₃ ⊢
  rw [← reassoc_of% h₁, h₂]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [reassoc_of% h₃]
  congr 3
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- A map of exact functors, on the class of a bounded below complex up to homotopy. -/
theorem mapDerivedPlus_app_Qh (τ : F ⟶ G) (K : HomotopyCategory.Plus A) :
    (NatTrans.mapDerivedPlus τ).app (Plus.Qh.obj K) ≫ G.mapDerivedPlusFactors.hom.app K =
      F.mapDerivedPlusFactors.hom.app K ≫ Plus.Qh.map ((homotopyMap τ).app K) := by
  refine DerivedCategory.Plus.ι.map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, ι_map_mapDerivedPlusFactors,
    ι_map_mapDerivedPlusFactors, NatTrans.ι_map_mapDerivedPlus_app]
  exact mapDerived_app_Qh τ K.obj

end Complexes

section Derived

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]

/-- The map of right derived functors, on the class of a bounded below complex. -/
theorem derivedMap_app_Qh {F G : A ⥤ B} [F.Additive] [G.Additive] (τ : F ⟶ G)
    (K : HomotopyCategory.Plus A) :
    F.rightDerivedFunctorPlusUnit.app K ≫ (derivedMap τ).app (Plus.Qh.obj K) =
      Plus.Qh.map ((homotopyMap τ).app K) ≫ G.rightDerivedFunctorPlusUnit.app K :=
  Functor.rightDerivedNatTrans_app _ _ F.rightDerivedFunctorPlusUnit
    G.rightDerivedFunctorPlusUnit (HomotopyCategory.Plus.quasiIso A)
    (Functor.whiskerRight (homotopyMap τ) DerivedCategory.Plus.Qh) K

/-- The comparison of an exact functor with its right derived functor, on the class of a complex
of injectives. -/
theorem rightDerivedPlusIsoOfExact_app_Qh (H : A ⥤ B) [H.Additive] [PreservesFiniteLimits H]
    [PreservesFiniteColimits H] (L : HomotopyCategory.Plus (InjectiveObject A)) :
    H.rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj L) ≫
        H.rightDerivedPlusIsoOfExact.hom.app ((Plus.modelFunctor A).obj L) =
      H.mapDerivedPlusFactors.inv.app ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj L) := by
  refine (congrArg (_ ≫ ·) (Plus.natIsoOfModel_hom_app _ L)).trans ?_
  refine (congrArg (_ ≫ ·)
    (congrArg (H.rightDerivedModelIso.hom.app L ≫ ·) (Category.comp_id _))).trans ?_
  exact (H.rightDerivedModelIso.app L).inv_hom_id_assoc _

/-- The map of right derived functors of exact functors is the map of exact functors. -/
theorem derivedMap_exact {F G : A ⥤ B} [F.Additive] [G.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (τ : F ⟶ G) :
    derivedMap τ ≫ G.rightDerivedPlusIsoOfExact.hom =
      F.rightDerivedPlusIsoOfExact.hom ≫ NatTrans.mapDerivedPlus τ := by
  refine ((Functor.whiskeringLeft _ _ _).obj (Plus.modelFunctor A)).map_injective ?_
  refine NatTrans.ext (funext fun L ↦ ?_)
  let I := (InjectiveObject.ι A).mapHomotopyCategoryPlus.obj L
  have key {D : Type _} [Category D] {X' X Y' Y FM GM : D} {u : X' ⟶ X} {v : Y' ⟶ Y}
      {a : X ⟶ Y} {q : X' ⟶ Y'} {r : X ⟶ FM} {s : Y ⟶ GM} {m : FM ⟶ GM} (hu : IsIso u)
      (f : FM ≅ X') (g : GM ≅ Y') (h₁ : u ≫ a = q ≫ v) (h₂ : m ≫ g.hom = f.hom ≫ q)
      (h₃ : u ≫ r = f.inv) (h₄ : v ≫ s = g.inv) : a ≫ s = r ≫ m := by
    rw [← cancel_epi u, reassoc_of% h₁, h₄, reassoc_of% h₃, Iso.eq_inv_comp, ← reassoc_of% h₂,
      Iso.hom_inv_id, Category.comp_id]
  exact key (F.isIso_rightDerivedUnit_of_injective fun n ↦ (L.obj.as.X n).property)
    (F.mapDerivedPlusFactors.app I) (G.mapDerivedPlusFactors.app I)
    (derivedMap_app_Qh τ I) (mapDerivedPlus_app_Qh τ I) (rightDerivedPlusIsoOfExact_app_Qh F L)
    (rightDerivedPlusIsoOfExact_app_Qh G L)

variable (A) in
/-- The right derived functor of the identity is the identity. -/
def rightDerivedIdIso : (𝟭 A).rightDerivedFunctorPlus ≅ 𝟭 (DerivedCategory.Plus A) :=
  (𝟭 A).rightDerivedPlusIsoOfExact ≪≫ Functor.mapDerivedPlusId A

variable (A) in
/-- The right derived functor of the identity, on the class of a complex of injectives. -/
theorem rightDerivedIdIso_app_Qh (L : HomotopyCategory.Plus (InjectiveObject A)) :
    (𝟭 A).rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj L) ≫
        (rightDerivedIdIso A).hom.app ((Plus.modelFunctor A).obj L) =
      𝟙 ((Plus.modelFunctor A).obj L) := by
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (rightDerivedPlusIsoOfExact_app_Qh (𝟭 A) L)).trans ?_)
  exact (congrArg (_ ≫ ·) (mapDerivedPlusId_app_Qh _)).trans
    ((𝟭 A).mapDerivedPlusFactors.inv_hom_id_app _)

end Derived

section Recollement

open TopCat.Sheaf.Microlocal StatementNotions.WebsterWilliamson

variable {R : Type u} [Ring R] {X : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]

/-- The derived map to the restriction to a closed subset is the unit of the recollement. -/
theorem derivedMap_cutClosedMap (C : Closeds X) :
    derivedMap (cutClosedMap R C) ≫ (cutClosed R C).rightDerivedPlusIsoOfExact.hom =
      (rightDerivedIdIso _).hom ≫ cutClosedPlusMap R C := by
  rw [derivedMap_exact, rightDerivedIdIso, cutClosedPlusMap, Iso.trans_hom, Category.assoc,
    Iso.hom_inv_id_assoc]

omit [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)] in
/-- The inclusion of the sections supported in a closed subset comes from the map to the restriction
and the counit of the adjunction. -/
theorem homotopyMap_closedSectionsι (C : Closeds X)
    (I : HomotopyCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) X)) :
    (homotopyMap (closedSectionsι R C)).app I =
      (homotopyMap (cutClosedMap R C)).app ((closedSections R C).mapHomotopyCategoryPlus.obj I) ≫
        (closedSectionsAdjunction C).mapHomotopyPlus.counit.app I := by
  refine ObjectProperty.hom_ext _ (Eq.trans ?_ (Functor.map_comp (HomotopyCategory.quotient _ _)
    ((NatTrans.mapHomologicalComplex (cutClosedMap R C) _).app
      (((closedSections R C).mapHomologicalComplex _).obj I.obj.as))
    ((closedSectionsAdjunction C).mapComplexes.counit.app I.obj.as)))
  refine congrArg (HomotopyCategory.quotient _ _).map (HomologicalComplex.hom_ext _ _ fun n ↦ ?_)
  have := isIso_cutClosedMap C (isSupportedIn_closedSections C (I.obj.as.X n))
  exact (IsIso.hom_inv_id_assoc ((cutClosedMap R C).app ((closedSections R C).obj (I.obj.as.X n)))
    ((closedSectionsι R C).app (I.obj.as.X n))).symm

/-- The derived map from the sections supported in a closed subset is the counit of the
recollement. -/
theorem derivedMap_closedSectionsι (C : Closeds X) :
    derivedMap (closedSectionsι R C) ≫ (rightDerivedIdIso _).hom = supportPlusMap R C := by
  refine ((Functor.whiskeringLeft _ _ _).obj (Plus.modelFunctor _)).map_injective ?_
  refine NatTrans.ext (funext fun L ↦ ?_)
  let I := (InjectiveObject.ι _).mapHomotopyCategoryPlus.obj L
  have h : (supportPlusMap R C).app (Plus.Qh.obj I) =
      (cutClosedPlusMap R C).app ((supportPlus R C).obj (Plus.Qh.obj I)) ≫
        (closedSectionsAdjunction C).derivedPlusCounit.app (Plus.Qh.obj I) := by
    refine (conjugateEquiv_apply_app _ _ _ _).trans ((Category.id_comp _).trans ?_)
    exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
      (Category.id_comp _))
  refine Eq.trans ?_ h.symm
  have key {D : Type _} [Category D] {Y S N E GS GY QY Y' : D} {u : Y ⟶ S} {d : S ⟶ N} {i : N ⟶ E}
      {q : Y ⟶ E} {v : E ⟶ N} {c : S ⟶ GS} {c' : Y ⟶ GY} {g : GY ⟶ GS} {e : GS ⟶ E} {f : GY ⟶ QY}
      {r : QY ⟶ E} {m : Y' ⟶ GY} {t : Y ⟶ QY} (hu : IsIso u) (j : Y' ≅ Y) (h₁ : u ≫ d = q ≫ v)
      (h₂ : v ≫ i = 𝟙 _) (h₃ : u ≫ c = c' ≫ g) (h₄ : g ≫ e = f ≫ r) (h₅ : c' = j.inv ≫ m)
      (h₆ : m ≫ f = j.hom ≫ t) (h₇ : q = t ≫ r) : d ≫ i = c ≫ e := by
    rw [← cancel_epi u, reassoc_of% h₁, h₂, reassoc_of% h₃, h₄, h₅, Category.assoc,
      reassoc_of% h₆, h₇, Iso.inv_hom_id_assoc, Category.comp_id]
  exact key ((closedSections R C).isIso_rightDerivedUnit_of_injective (K := I)
      fun n ↦ (L.obj.as.X n).property)
    ((Functor.mapDerivedPlusId _).app
      (Plus.Qh.obj ((closedSections R C).mapHomotopyCategoryPlus.obj I)))
    (derivedMap_app_Qh (closedSectionsι R C) I) (rightDerivedIdIso_app_Qh _ L)
    ((cutClosedPlusMap R C).naturality ((closedSections R C).rightDerivedFunctorPlusUnit.app I))
    ((closedSectionsAdjunction C).map_rightDerivedUnit_comp_derivedPlusCounit (K := I)
      fun n ↦ (L.obj.as.X n).property) rfl
    ((mapDerivedPlus_app_Qh (cutClosedMap R C)
      ((closedSections R C).mapHomotopyCategoryPlus.obj I)).trans
      (congrArg (· ≫ _) (mapDerivedPlusId_app_Qh _).symm))
    ((congrArg Plus.Qh.map (homotopyMap_closedSectionsι C I)).trans (Functor.map_comp _ _ _))

end Recollement

end WebsterWilliamson
