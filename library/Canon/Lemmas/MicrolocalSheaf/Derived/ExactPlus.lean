import Canon.Lemmas.MicrolocalSheaf.Derived.DirectImage
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-!
# Exact functors on bounded below derived categories

An exact functor commutes with cohomology, natural isomorphisms and composites of exact functors
pass to bounded below derived categories, and a natural short exact sequence of exact functors
gives natural distinguished triangles.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits Pretriangulated DerivedCategory

noncomputable section

namespace CategoryTheory

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
  {C : Type u₃} [Category.{v₃} C] [Abelian C] [HasDerivedCategory.{w₃} C]

namespace Functor

variable (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- An exact functor commutes with the cohomology of complexes. -/
def mapHomologicalComplexHomologyIso (n : ℤ) :
    G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ HomologicalComplex.homologyFunctor B _ n ≅
      HomologicalComplex.homologyFunctor A _ n ⋙ G :=
  NatIso.ofComponents (fun K ↦ (K.sc n).mapHomologyIso G)
    (fun f ↦ ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor A _ n).map f) G)

/-- An exact functor on derived categories commutes with cohomology. -/
def mapDerivedHomologyIso (n : ℤ) :
    G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor B n ≅
      DerivedCategory.homologyFunctor A n ⋙ G :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (Q ⋙ G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor B n)
    (Q ⋙ DerivedCategory.homologyFunctor A n ⋙ G) _ _
    ((associator _ _ _).symm ≪≫ isoWhiskerRight G.mapDerivedCategoryFactors _ ≪≫
      associator _ _ _ ≪≫ isoWhiskerLeft _ (homologyFunctorFactors B n) ≪≫
      G.mapHomologicalComplexHomologyIso n ≪≫
      isoWhiskerRight (homologyFunctorFactors A n).symm _ ≪≫ associator _ _ _)

/-- An exact functor on bounded below derived categories commutes with cohomology. -/
def mapDerivedPlusHomologyIso (n : ℤ) :
    G.mapDerivedPlus ⋙ DerivedCategory.Plus.homologyFunctor B n ≅
      DerivedCategory.Plus.homologyFunctor A n ⋙ G :=
  isoWhiskerLeft DerivedCategory.Plus.ι (G.mapDerivedHomologyIso n)

end Functor

section NatTrans

variable {F G : A ⥤ B} [F.Additive] [G.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- A natural transformation of exact functors on bounded below derived categories. -/
def NatTrans.mapDerivedPlus (α : F ⟶ G) : F.mapDerivedPlus ⟶ G.mapDerivedPlus :=
  (TStructure.t.plus.fullyFaithfulι.whiskeringRight _).preimage
    (Functor.whiskerLeft DerivedCategory.Plus.ι (NatTrans.mapDerived α))

/-- The induced transformation is the one on derived categories. -/
theorem NatTrans.ι_map_mapDerivedPlus_app (α : F ⟶ G) (X : DerivedCategory.Plus A) :
    DerivedCategory.Plus.ι.map ((NatTrans.mapDerivedPlus α).app X) =
      (NatTrans.mapDerived α).app X.obj :=
  (TStructure.t (C := B)).plus.fullyFaithfulι.map_preimage _

/-- A natural isomorphism of exact functors on bounded below derived categories. -/
def NatIso.mapDerivedPlus (α : F ≅ G) : F.mapDerivedPlus ≅ G.mapDerivedPlus :=
  (TStructure.t.plus.fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft DerivedCategory.Plus.ι (NatIso.mapDerived α))

end NatTrans

/-- The composite of exact functors on bounded below derived categories. -/
def Functor.mapDerivedPlusComp (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] [PreservesFiniteLimits (F ⋙ G)]
    [PreservesFiniteColimits (F ⋙ G)] :
    (F ⋙ G).mapDerivedPlus ≅ F.mapDerivedPlus ⋙ G.mapDerivedPlus :=
  (TStructure.t.plus.fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft DerivedCategory.Plus.ι (F.mapDerivedComp G) ≪≫
      (Functor.associator _ _ _).symm)

/-- Composites of two pairs of exact functors that are isomorphic give isomorphic composites on
bounded below derived categories. -/
def Functor.mapDerivedPlusSquare {A' : Type*} [Category* A'] [Abelian A'] [HasDerivedCategory A']
    (F : A ⥤ B) (G : B ⥤ C) (F' : A ⥤ A') (G' : A' ⥤ C) [F.Additive] [G.Additive] [F'.Additive]
    [G'.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
    [PreservesFiniteLimits G'] [PreservesFiniteColimits G'] (α : F ⋙ G ≅ F' ⋙ G') :
    F.mapDerivedPlus ⋙ G.mapDerivedPlus ≅ F'.mapDerivedPlus ⋙ G'.mapDerivedPlus :=
  haveI : PreservesFiniteLimits (F ⋙ G) := comp_preservesFiniteLimits F G
  haveI : PreservesFiniteColimits (F ⋙ G) := comp_preservesFiniteColimits F G
  haveI : PreservesFiniteLimits (F' ⋙ G') := comp_preservesFiniteLimits F' G'
  haveI : PreservesFiniteColimits (F' ⋙ G') := comp_preservesFiniteColimits F' G'
  (F.mapDerivedPlusComp G).symm ≪≫ NatIso.mapDerivedPlus α ≪≫ F'.mapDerivedPlusComp G'

section Sequence

variable {F₁ F₂ F₃ : A ⥤ B} [F₁.Additive] [F₂.Additive] [F₃.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁] [PreservesFiniteLimits F₂]
  [PreservesFiniteColimits F₂] [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  (α : F₁ ⟶ F₂) (β : F₂ ⟶ F₃) (w : ∀ X, α.app X ≫ β.app X = 0)

/-- The sequence of complexes given by two natural transformations with zero composite. -/
def complexSequence (K : CochainComplex A ℤ) : ShortComplex (CochainComplex B ℤ) :=
  ShortComplex.mk ((NatTrans.mapHomologicalComplex α _).app K)
    ((NatTrans.mapHomologicalComplex β _).app K)
    (HomologicalComplex.hom_ext _ _ fun n ↦ w (K.X n))

/-- The sequence of complexes is natural. -/
def complexSequenceMap {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    complexSequence α β w K ⟶ complexSequence α β w L :=
  ShortComplex.homMk ((F₁.mapHomologicalComplex _).map f) ((F₂.mapHomologicalComplex _).map f)
    ((F₃.mapHomologicalComplex _).map f)
    ((NatTrans.mapHomologicalComplex α _).naturality f)
    ((NatTrans.mapHomologicalComplex β _).naturality f)

variable (h : ∀ X, (ShortComplex.mk (α.app X) (β.app X) (w X)).ShortExact)

omit [HasDerivedCategory A] [HasDerivedCategory B] [PreservesFiniteLimits F₁]
  [PreservesFiniteColimits F₁] [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃] in
include h in
/-- A short exact sequence of functors gives short exact sequences of complexes. -/
theorem complexSequence_shortExact (K : CochainComplex A ℤ) :
    (complexSequence α β w K).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ h (K.X n)

/-- The connecting transformation of a short exact sequence of exact functors. -/
def NatTrans.connecting :
    F₃.mapDerivedCategory ⟶ F₁.mapDerivedCategory ⋙ shiftFunctor (DerivedCategory B) (1 : ℤ) :=
  Localization.liftNatTrans Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (F₃.mapHomologicalComplex _ ⋙ Q)
    (Q ⋙ F₁.mapDerivedCategory ⋙ shiftFunctor (DerivedCategory B) (1 : ℤ)) _ _
    { app := fun K ↦ triangleOfSESδ (complexSequence_shortExact α β w h K) ≫
        (shiftFunctor (DerivedCategory B) (1 : ℤ)).map (F₁.mapDerivedCategoryFactors.inv.app K)
      naturality := fun {K L} f ↦ by
        have e := triangleOfSESδ_naturality (complexSequence_shortExact α β w h K)
          (complexSequence_shortExact α β w h L) (complexSequenceMap α β w f)
        have e' := congrArg (shiftFunctor (DerivedCategory B) (1 : ℤ)).map
          (F₁.mapDerivedCategoryFactors.inv.naturality f)
        dsimp [complexSequenceMap, complexSequence] at e e' ⊢
        simp only [Functor.map_comp] at e'
        erw [← reassoc_of% e, e']
        exact (Category.assoc _ _ _).symm }

/-- The triangle of a short exact sequence of exact functors at an object of the derived
category. -/
abbrev derivedTriangle (X : DerivedCategory A) : Triangle (DerivedCategory B) :=
  Triangle.mk ((NatTrans.mapDerived α).app X) ((NatTrans.mapDerived β).app X)
    ((NatTrans.connecting α β w h).app X)

/-- The triangle of a short exact sequence of exact functors is natural. -/
def derivedTriangleIso {X Y : DerivedCategory A} (e : X ≅ Y) :
    derivedTriangle α β w h X ≅ derivedTriangle α β w h Y :=
  Triangle.isoMk _ _ (F₁.mapDerivedCategory.mapIso e) (F₂.mapDerivedCategory.mapIso e)
    (F₃.mapDerivedCategory.mapIso e) ((NatTrans.mapDerived α).naturality e.hom).symm
    ((NatTrans.mapDerived β).naturality e.hom).symm
    ((NatTrans.connecting α β w h).naturality e.hom).symm

/-- The triangle of a short exact sequence of exact functors is distinguished. -/
theorem derivedTriangle_distinguished (X : DerivedCategory A) :
    derivedTriangle α β w h X ∈ distTriang (DerivedCategory B) := by
  refine isomorphic_distinguished _ ?_ _
    (derivedTriangleIso α β w h (Q.objObjPreimageIso X).symm)
  refine isomorphic_distinguished _
    (triangleOfSES_distinguished (complexSequence_shortExact α β w h (Q.objPreimage X))) _ ?_
  refine Triangle.isoMk _ _ (F₁.mapDerivedCategoryFactors.app _)
    (F₂.mapDerivedCategoryFactors.app _) (F₃.mapDerivedCategoryFactors.app _) ?_ ?_ ?_
  · refine ((congrArg (· ≫ _) (NatTrans.mapDerived_app α _)).trans ?_)
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    rfl
  · refine ((congrArg (· ≫ _) (NatTrans.mapDerived_app β _)).trans ?_)
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    rfl
  · refine ((congrArg (· ≫ _) (Localization.liftNatTrans_app ..)).trans ?_)
    dsimp
    erw [Category.comp_id, Category.assoc, Category.assoc, ← Functor.map_comp,
      Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.comp_id]
    rfl

/-- The connecting transformation on bounded below derived categories. -/
def NatTrans.connectingPlus :
    F₃.mapDerivedPlus ⟶ F₁.mapDerivedPlus ⋙ shiftFunctor (DerivedCategory.Plus B) (1 : ℤ) :=
  (TStructure.t.plus.fullyFaithfulι.whiskeringRight _).preimage
    (Functor.whiskerLeft DerivedCategory.Plus.ι (NatTrans.connecting α β w h) ≫
      Functor.whiskerLeft F₁.mapDerivedPlus
        (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv)

/-- The triangle of a short exact sequence of exact functors at a bounded below object. -/
abbrev derivedPlusTriangle (X : DerivedCategory.Plus A) : Triangle (DerivedCategory.Plus B) :=
  Triangle.mk ((NatTrans.mapDerivedPlus α).app X) ((NatTrans.mapDerivedPlus β).app X)
    ((NatTrans.connectingPlus α β w h).app X)

/-- The triangle at a bounded below object is distinguished. -/
theorem derivedPlusTriangle_distinguished (X : DerivedCategory.Plus A) :
    derivedPlusTriangle α β w h X ∈ distTriang (DerivedCategory.Plus B) := by
  refine (DerivedCategory.Plus.ι.map_distinguished_iff _).1 ?_
  refine isomorphic_distinguished _ (derivedTriangle_distinguished α β w h X.obj) _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · exact (Category.comp_id _).trans ((NatTrans.ι_map_mapDerivedPlus_app α X).trans
      (Category.id_comp _).symm)
  · exact (Category.comp_id _).trans ((NatTrans.ι_map_mapDerivedPlus_app β X).trans
      (Category.id_comp _).symm)
  · have e : DerivedCategory.Plus.ι.map ((NatTrans.connectingPlus α β w h).app X) =
        (NatTrans.connecting α β w h).app X.obj ≫
          (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app (F₁.mapDerivedPlus.obj X) :=
      (TStructure.t (C := B)).plus.fullyFaithfulι.map_preimage _
    change (DerivedCategory.Plus.ι.map ((NatTrans.connectingPlus α β w h).app X) ≫
      (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.app (F₁.mapDerivedPlus.obj X)) ≫
        (shiftFunctor (DerivedCategory B) (1 : ℤ)).map (𝟙 _) =
      𝟙 _ ≫ (NatTrans.connecting α β w h).app X.obj
    rw [e]
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc, CategoryTheory.Functor.map_id,
      Category.comp_id, Category.id_comp]

end Sequence

section Detection

variable {F G : A ⥤ B} [F.Additive] [G.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (H : B ⥤ C) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- If an exact functor inverts a transformation of exact functors, the derived functor inverts
the derived transformation. -/
theorem isIso_map_mapDerived (α : F ⟶ G) (h : ∀ X, IsIso (H.map (α.app X)))
    (X : DerivedCategory A) :
    IsIso (H.mapDerivedCategory.map ((NatTrans.mapDerived α).app X)) := by
  let K := Q.objPreimage X
  refine (NatTrans.isIso_app_iff_of_iso
    (Functor.whiskerRight (NatTrans.mapDerived α) H.mapDerivedCategory)
    (Q.objObjPreimageIso X)).1 ?_
  change IsIso (H.mapDerivedCategory.map ((NatTrans.mapDerived α).app (Q.obj K)))
  have hf : IsIso ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((NatTrans.mapHomologicalComplex α _).app K)) := by
    have : ∀ n, IsIso (((H.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex α _).app K)).f n) := fun n ↦ h (K.X n)
    exact HomologicalComplex.Hom.isIso_of_components _
  have hQf : IsIso (Q.map ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((NatTrans.mapHomologicalComplex α _).app K))) := inferInstance
  have hQ : IsIso (H.mapDerivedCategory.map
      (Q.map ((NatTrans.mapHomologicalComplex α _).app K))) :=
    (NatIso.isIso_map_iff H.mapDerivedCategoryFactors _).2 hQf
  rw [NatTrans.mapDerived_app, Functor.map_comp, Functor.map_comp]
  infer_instance

omit [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] in
/-- If a composite of exact functors vanishes, so does that of the derived functors. -/
theorem isZero_mapDerived_obj (h : ∀ X, IsZero (H.obj (F.obj X))) (X : DerivedCategory A) :
    IsZero (H.mapDerivedCategory.obj (F.mapDerivedCategory.obj X)) := by
  let K := Q.objPreimage X
  have hK : IsZero ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) := by
    rw [IsZero.iff_id_eq_zero]
    exact HomologicalComplex.hom_ext _ _ fun n ↦ (h (K.X n)).eq_of_src _ _
  refine IsZero.of_iso (Functor.map_isZero Q hK) ?_
  exact H.mapDerivedCategory.mapIso (F.mapDerivedCategory.mapIso (Q.objObjPreimageIso X).symm ≪≫
    F.mapDerivedCategoryFactors.app K) ≪≫ H.mapDerivedCategoryFactors.app _

end Detection

end CategoryTheory
