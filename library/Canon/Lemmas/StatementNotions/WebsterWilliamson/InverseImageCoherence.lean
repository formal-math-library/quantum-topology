import Canon.Lemmas.Algebra.Homology.DerivedCategory.Descend
import Canon.Lemmas.MicrolocalSheaf.Derived.ImageIdentities
import Mathlib.CategoryTheory.Adjunction.CompositionIso

/-!
# Composition of inverse images in derived categories

The isomorphism between the inverse image along a composite and the composite of the inverse images
is associative and commutes with shifts.  Both are shown for exact functors between abelian
categories in place of inverse images.
-/

universe w u

open CategoryTheory Limits TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace StatementNotions.WebsterWilliamson

/-- A transformation commutes with shifts if it does so after a faithful functor. -/
theorem commShift_of_whiskerRight_faithful {C D E : Type*} [Category* C] [Category* D]
    [Category* E] [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ] {F₁ F₂ : C ⥤ D} [F₁.CommShift ℤ]
    [F₂.CommShift ℤ] (τ : F₁ ⟶ F₂) (J : D ⥤ E) [J.CommShift ℤ] [J.Faithful]
    (h : NatTrans.CommShift (Functor.whiskerRight τ J) ℤ) : NatTrans.CommShift τ ℤ := by
  refine ⟨fun a ↦ ?_⟩
  ext X
  apply J.map_injective
  have h' := NatTrans.shift_app_comm (Functor.whiskerRight τ J) a X
  rw [← cancel_mono ((J.commShiftIso a).hom.app (F₂.obj X))]
  simpa [Functor.commShiftIso_comp_hom_app] using h'

section Exact

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D] [Abelian A]
  [Abelian B] [Abelian C] [Abelian D] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory C] [HasDerivedCategory D]

/-- An exact functor on bounded below derived categories is the one on derived categories. -/
def mapDerivedPlusι (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] :
    F.mapDerivedPlus ⋙ DerivedCategory.Plus.ι ≅ DerivedCategory.Plus.ι ⋙ F.mapDerivedCategory :=
  ObjectProperty.liftCompιIso _ _ _

instance (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    NatTrans.CommShift (mapDerivedPlusι F).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (ObjectProperty.liftCompιIso _ _ _).hom ℤ)

section Composite

variable {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C} [F.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (c : F ⋙ G ≅ H)

/-- The derived functors of exact functors compose as the functors do. -/
def derivedCompIso : F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅ H.mapDerivedCategory :=
  haveI : PreservesFiniteLimits (F ⋙ G) := comp_preservesFiniteLimits F G
  haveI : PreservesFiniteColimits (F ⋙ G) := comp_preservesFiniteColimits F G
  (F.mapDerivedComp G).symm ≪≫ NatIso.mapDerived c

/-- The composition of derived functors on the class of a complex. -/
theorem derivedCompIso_hom_app (K : CochainComplex A ℤ) :
    (derivedCompIso c).hom.app (DerivedCategory.Q.obj K) =
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex _).obj K) ≫
          DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso c _).hom.app K) ≫
            H.mapDerivedCategoryFactors.inv.app K := by
  have : PreservesFiniteLimits (F ⋙ G) := comp_preservesFiniteLimits F G
  have : PreservesFiniteColimits (F ⋙ G) := comp_preservesFiniteColimits F G
  have h₁ : (NatIso.mapDerived c).hom.app (DerivedCategory.Q.obj K) =
      (F ⋙ G).mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex c.hom (ComplexShape.up ℤ)).app K) ≫
          H.mapDerivedCategoryFactors.inv.app K :=
    Localization.liftNatTrans_app ..
  have h₂ : (F.mapDerivedComp G).inv.app (DerivedCategory.Q.obj K) =
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex _).obj K) ≫
          (F ⋙ G).mapDerivedCategoryFactors.inv.app K := by
    simp only [Functor.mapDerivedComp, Localization.liftNatIso_inv, Iso.refl_inv,
      Localization.liftNatTrans_app, Localization.Lifting.iso, Iso.trans_hom]
    have aux {X Y Z W : DerivedCategory C} (a : X ⟶ Y) (b : Y ⟶ Z) (e : Z ⟶ Z) (he : e = 𝟙 Z)
        (d : Z ⟶ W) : (𝟙 X ≫ a ≫ 𝟙 Y ≫ b ≫ 𝟙 Z ≫ e) ≫ 𝟙 Z ≫ d = a ≫ b ≫ d := by simp [he]
    exact aux _ _ _ (DerivedCategory.Q.map_id _) _
  rw [derivedCompIso, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, h₁, h₂]
  have aux {X Y Z W V : DerivedCategory C} (a : X ⟶ Y) (b : Y ⟶ Z) (e : Z ≅ W) (d : Z ⟶ V) :
      (a ≫ b ≫ e.hom) ≫ e.inv ≫ d = a ≫ b ≫ d := by simp
  exact aux _ _ ((F ⋙ G).mapDerivedCategoryFactors.symm.app K) _

instance : NatTrans.CommShift (derivedCompIso c).hom ℤ := by
  have : NatTrans.CommShift (Functor.mapHomologicalComplexCompIso c (ComplexShape.up ℤ)).hom ℤ :=
    ⟨fun x ↦ by
      ext K n
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.commShiftIso_comp_hom_app, HomologicalComplex.comp_f]
      change (G.map (𝟙 _) ≫ 𝟙 _) ≫ c.hom.app _ = c.hom.app _ ≫ 𝟙 _
      rw [G.map_id, Category.comp_id, Category.comp_id]
      exact Category.id_comp _⟩
  apply CochainComplex.commShift_of_whiskerLeft_Q
  rw [show Functor.whiskerLeft DerivedCategory.Q (derivedCompIso c).hom =
    (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight F.mapDerivedCategoryFactors.hom G.mapDerivedCategory ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ))
        G.mapDerivedCategoryFactors.hom ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (Functor.mapHomologicalComplexCompIso c (ComplexShape.up ℤ)).hom
        DerivedCategory.Q ≫ H.mapDerivedCategoryFactors.inv from by
    ext K; simp [derivedCompIso_hom_app]]
  infer_instance

/-- The derived functors of exact functors on bounded below derived categories compose as the
functors do. -/
def derivedPlusCompIso : F.mapDerivedPlus ⋙ G.mapDerivedPlus ≅ H.mapDerivedPlus :=
  haveI : PreservesFiniteLimits (F ⋙ G) := comp_preservesFiniteLimits F G
  haveI : PreservesFiniteColimits (F ⋙ G) := comp_preservesFiniteColimits F G
  (F.mapDerivedPlusComp G).symm ≪≫ NatIso.mapDerivedPlus c

/-- The composition on bounded below derived categories is the one on derived categories. -/
theorem ι_map_derivedPlusCompIso_hom_app (X : DerivedCategory.Plus A) :
    DerivedCategory.Plus.ι.map ((derivedPlusCompIso c).hom.app X) =
      (derivedCompIso c).hom.app X.obj := by
  have : PreservesFiniteLimits (F ⋙ G) := comp_preservesFiniteLimits F G
  have : PreservesFiniteColimits (F ⋙ G) := comp_preservesFiniteColimits F G
  have h₁ : DerivedCategory.Plus.ι.map ((NatIso.mapDerivedPlus c).hom.app X) =
      (NatIso.mapDerived c).hom.app X.obj :=
    (DerivedCategory.TStructure.t (C := C)).plus.fullyFaithfulι.map_preimage _
  have h₂ : DerivedCategory.Plus.ι.map ((F.mapDerivedPlusComp G).inv.app X) =
      (F.mapDerivedComp G).inv.app X.obj :=
    ((DerivedCategory.TStructure.t (C := C)).plus.fullyFaithfulι.map_preimage _).trans
      (Category.id_comp _)
  exact (DerivedCategory.Plus.ι.map_comp _ _).trans (congrArg₂ (· ≫ ·) h₂ h₁)

instance : NatTrans.CommShift (derivedPlusCompIso c).hom ℤ := by
  apply commShift_of_whiskerRight_faithful _ DerivedCategory.Plus.ι
  rw [show Functor.whiskerRight (derivedPlusCompIso c).hom DerivedCategory.Plus.ι =
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft F.mapDerivedPlus (mapDerivedPlusι G).hom ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (mapDerivedPlusι F).hom G.mapDerivedCategory ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ (derivedCompIso c).hom ≫
      (mapDerivedPlusι H).inv from by
    ext X
    refine (ι_map_derivedPlusCompIso_hom_app c X).trans ?_
    change _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ G.mapDerivedCategory.map (𝟙 _) ≫ 𝟙 _ ≫
      (derivedCompIso c).hom.app X.obj ≫ 𝟙 _
    simp only [CategoryTheory.Functor.map_id]
    have aux {U V : DerivedCategory C} (a : U ⟶ V) :
      a = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ a ≫ 𝟙 _ := by simp
    exact aux _]
  infer_instance

end Composite

section Associativity

variable {F : A ⥤ B} {G : B ⥤ C} {K : C ⥤ D} {H : A ⥤ C} {L : A ⥤ D} {M : B ⥤ D}
  [F.Additive] [G.Additive] [K.Additive] [H.Additive] [L.Additive] [M.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [PreservesFiniteLimits K] [PreservesFiniteColimits K]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L] [PreservesFiniteLimits M] [PreservesFiniteColimits M]
  (c₁ : F ⋙ G ≅ H) (c₂ : H ⋙ K ≅ L) (c₃ : G ⋙ K ≅ M) (c₄ : F ⋙ M ≅ L)
  (h : ∀ X, K.map (c₁.hom.app X) ≫ c₂.hom.app X = c₃.hom.app (F.obj X) ≫ c₄.hom.app X)

include h in
/-- The composition of derived functors of exact functors is associative. -/
theorem derivedCompIso_assoc (X : DerivedCategory A) :
    K.mapDerivedCategory.map ((derivedCompIso c₁).hom.app X) ≫ (derivedCompIso c₂).hom.app X =
      (derivedCompIso c₃).hom.app (F.mapDerivedCategory.obj X) ≫
        (derivedCompIso c₄).hom.app X := by
  have e : (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (derivedCompIso c₁).hom K.mapDerivedCategory ≫ (derivedCompIso c₂).hom =
      Functor.whiskerLeft F.mapDerivedCategory (derivedCompIso c₃).hom ≫
        (derivedCompIso c₄).hom := by
    apply Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    intro P
    have hn := (derivedCompIso c₃).hom.naturality (F.mapDerivedCategoryFactors.hom.app P)
    have hk := K.mapDerivedCategoryFactors.hom.naturality
      ((Functor.mapHomologicalComplexCompIso c₁ (ComplexShape.up ℤ)).hom.app P)
    dsimp at hn hk ⊢
    simp only [Category.id_comp, derivedCompIso_hom_app, Functor.map_comp, Category.assoc]
    have hq : (K.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((Functor.mapHomologicalComplexCompIso c₁ (ComplexShape.up ℤ)).hom.app P) ≫
        (Functor.mapHomologicalComplexCompIso c₂ (ComplexShape.up ℤ)).hom.app P =
        (Functor.mapHomologicalComplexCompIso c₃ (ComplexShape.up ℤ)).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
        (Functor.mapHomologicalComplexCompIso c₄ (ComplexShape.up ℤ)).hom.app P := by
      ext n
      exact h (P.X n)
    have hq' := congrArg DerivedCategory.Q.map hq
    rw [Functor.map_comp, Functor.map_comp] at hq'
    rw [← reassoc_of% hn, derivedCompIso_hom_app, ← K.mapDerivedCategory.map_comp_assoc
      (H.mapDerivedCategoryFactors.inv.app P), Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp, reassoc_of% hk, reassoc_of% hq']
    simp
  simpa using congrArg (fun t ↦ t.app X) e

include h in
/-- The composition of derived functors on bounded below derived categories is associative. -/
theorem derivedPlusCompIso_assoc (X : DerivedCategory.Plus A) :
    K.mapDerivedPlus.map ((derivedPlusCompIso c₁).hom.app X) ≫ (derivedPlusCompIso c₂).hom.app X =
      (derivedPlusCompIso c₃).hom.app (F.mapDerivedPlus.obj X) ≫
        (derivedPlusCompIso c₄).hom.app X := by
  apply DerivedCategory.Plus.ι.map_injective
  rw [Functor.map_comp, Functor.map_comp, ι_map_derivedPlusCompIso_hom_app,
    ι_map_derivedPlusCompIso_hom_app, ι_map_derivedPlusCompIso_hom_app]
  refine (congrArg (· ≫ (derivedCompIso c₂).hom.app X.obj) (congrArg K.mapDerivedCategory.map
    (ι_map_derivedPlusCompIso_hom_app c₁ X))).trans ?_
  exact derivedCompIso_assoc c₁ c₂ c₃ c₄ h X.obj

end Associativity
end Exact

section Sheaves

variable {R : Type u} [Ring R] {W X Y Z : TopCat.{u}}

/-- The composition of inverse images of sheaves is associative. -/
theorem pullbackCompIso_assoc (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    (F : TopCat.Sheaf (ModuleCat.{u} R) Z) :
    (pullback (ModuleCat.{u} R) f).map ((pullbackCompIso R g h).hom.app F) ≫
        (pullbackCompIso R f (g ≫ h)).hom.app F =
      (pullbackCompIso R f g).hom.app ((pullback (ModuleCat.{u} R) h).obj F) ≫
        (pullbackCompIso R (f ≫ g) h).hom.app F := by
  have e := Adjunction.leftAdjointCompIso_assoc
    (pullbackPushforwardAdjunction (ModuleCat.{u} R) h)
    (pullbackPushforwardAdjunction (ModuleCat.{u} R) g)
    (pullbackPushforwardAdjunction (ModuleCat.{u} R) f)
    (pullbackPushforwardAdjunction (ModuleCat.{u} R) (g ≫ h))
    (pullbackPushforwardAdjunction (ModuleCat.{u} R) (f ≫ g))
    (pullbackPushforwardAdjunction (ModuleCat.{u} R) (f ≫ g ≫ h))
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) (by ext; simp; rfl)
  exact ((congrArg (fun e ↦ e.hom.app F) e).trans (Category.id_comp _)).symm

variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]

/-- The composition of inverse images is associative. -/
theorem inverseImagePlusCompIso_assoc (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (F : DPlus R Z) :
    (inverseImagePlus R f).map ((inverseImagePlusCompIso g h).hom.app F) ≫
        (inverseImagePlusCompIso f (g ≫ h)).hom.app F =
      (inverseImagePlusCompIso f g).hom.app ((inverseImagePlus R h).obj F) ≫
        (inverseImagePlusCompIso (f ≫ g) h).hom.app F :=
  derivedPlusCompIso_assoc (pullbackCompIso R g h) (pullbackCompIso R f (g ≫ h))
    (pullbackCompIso R f g) (pullbackCompIso R (f ≫ g) h) (pullbackCompIso_assoc f g h) F

instance (f : X ⟶ Y) (g : Y ⟶ Z) :
    NatTrans.CommShift (inverseImagePlusCompIso (R := R) f g).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (derivedPlusCompIso (pullbackCompIso R f g)).hom ℤ)

end Sheaves

end StatementNotions.WebsterWilliamson
