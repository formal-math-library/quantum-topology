import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# The bounded below derived category through injective complexes

For an abelian category with enough injectives, bounded below complexes of injectives up to
homotopy are equivalent to the bounded below derived category, so natural transformations out of
the derived category may be given on them. An exact functor restricts to bounded below derived
categories; if it has a right adjoint, the right derived functor of that adjoint is its adjoint.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits

noncomputable section

namespace DerivedCategory.Plus

variable (A : Type u₁) [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]

/-- The functor from bounded below complexes of injectives up to homotopy to the bounded below
derived category. -/
def modelFunctor : HomotopyCategory.Plus (InjectiveObject A) ⥤ DerivedCategory.Plus A :=
  (InjectiveObject.ι A).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh

variable {A}

/-- Morphisms in the derived category into a complex of injectives are homotopy classes. -/
theorem Qh_map_bijective_model (K : HomotopyCategory.Plus A)
    (L : HomotopyCategory.Plus (InjectiveObject A)) :
    Function.Bijective (DerivedCategory.Plus.Qh.map :
      (K ⟶ (InjectiveObject.ι A).mapHomotopyCategoryPlus.obj L) → _) := by
  refine Qh_map_bijective_of_isKInjective _ _ ?_
  obtain ⟨n, hn⟩ : ∃ n,
      CochainComplex.IsStrictlyGE ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj L).1.as n :=
    (HomotopyCategory.plus_quotient_obj_iff _).1
      ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj L).2
  exact CochainComplex.isKInjective_of_injective _ n

instance : (modelFunctor A).Full where
  map_surjective {K L} f := by
    obtain ⟨g, hg⟩ := (Qh_map_bijective_model _ L).2 f
    obtain ⟨h, rfl⟩ := (InjectiveObject.ι A).mapHomotopyCategoryPlus.map_surjective g
    exact ⟨h, hg⟩

instance : (modelFunctor A).Faithful where
  map_injective {_ L} _ _ h :=
    (InjectiveObject.ι A).mapHomotopyCategoryPlus.map_injective
      ((Qh_map_bijective_model _ L).1 h)

variable [EnoughInjectives A]

instance : (modelFunctor A).EssSurj :=
  inferInstanceAs ((InjectiveObject.ι A).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).EssSurj

instance : (modelFunctor A).IsEquivalence where

/-- A natural transformation between functors on the bounded below derived category, given on
complexes of injectives. -/
def natTransOfModel {H : Type*} [Category H] {F G : DerivedCategory.Plus A ⥤ H}
    (α : modelFunctor A ⋙ F ⟶ modelFunctor A ⋙ G) : F ⟶ G :=
  ((Functor.whiskeringLeft _ _ H).obj (modelFunctor A)).preimage α

@[simp]
theorem whiskerLeft_natTransOfModel {H : Type*} [Category* H] {F G : DerivedCategory.Plus A ⥤ H}
    (α : modelFunctor A ⋙ F ⟶ modelFunctor A ⋙ G) :
    Functor.whiskerLeft (modelFunctor A) (natTransOfModel α) = α :=
  ((Functor.whiskeringLeft _ _ H).obj (modelFunctor A)).map_preimage α

@[simp]
theorem natTransOfModel_app {H : Type*} [Category H] {F G : DerivedCategory.Plus A ⥤ H}
    (α : modelFunctor A ⋙ F ⟶ modelFunctor A ⋙ G)
    (L : HomotopyCategory.Plus (InjectiveObject A)) :
    (natTransOfModel α).app ((modelFunctor A).obj L) = α.app L :=
  congrArg (fun β ↦ β.app L) (whiskerLeft_natTransOfModel α)

/-- A natural isomorphism between functors on the bounded below derived category, given on
complexes of injectives. -/
def natIsoOfModel {H : Type*} [Category H] {F G : DerivedCategory.Plus A ⥤ H}
    (α : modelFunctor A ⋙ F ≅ modelFunctor A ⋙ G) : F ≅ G :=
  ((Functor.whiskeringLeft _ _ H).obj (modelFunctor A)).preimageIso α

end DerivedCategory.Plus

namespace CategoryTheory.Functor

open DerivedCategory

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]

section Exact

variable (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- An exact functor on the bounded below derived categories. -/
def mapDerivedPlus : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B :=
  TStructure.t.plus.lift (DerivedCategory.Plus.ι ⋙ G.mapDerivedCategory) (by
    rintro ⟨X, n, hX⟩
    have : X.IsGE n := hX
    obtain ⟨K, _, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE X n
    have : CochainComplex.IsStrictlyGE ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) n :=
      inferInstance
    have : TStructure.t.IsGE (DerivedCategory.Q.obj
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) n :=
      inferInstanceAs ((DerivedCategory.Q.obj
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).IsGE n)
    exact ⟨n, TStructure.t.isGE_of_iso (X := DerivedCategory.Q.obj
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
      ((G.mapDerivedCategoryFactors.app K).symm ≪≫ G.mapDerivedCategory.mapIso e.symm) n⟩)

/-- The bounded below version of an exact functor is the functor on complexes up to homotopy. -/
def mapDerivedPlusFactors :
    DerivedCategory.Plus.Qh ⋙ G.mapDerivedPlus ≅
      G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh :=
  (TStructure.t.plus.fullyFaithfulι.whiskeringRight _).preimageIso
    (isoWhiskerLeft (HomotopyCategory.Plus.ι A) G.mapDerivedCategoryFactorsh)

end Exact

section RightDerived

variable (F : A ⥤ B) [F.Additive] [EnoughInjectives A]

/-- On a complex of injectives the right derived functor is the functor itself. -/
def rightDerivedModelIso :
    DerivedCategory.Plus.modelFunctor A ⋙ F.rightDerivedFunctorPlus ≅
      (InjectiveObject.ι A).mapHomotopyCategoryPlus ⋙ F.mapHomotopyCategoryPlus ⋙
        DerivedCategory.Plus.Qh :=
  have (L : HomotopyCategory.Plus (InjectiveObject A)) :
      IsIso (F.rightDerivedFunctorPlusUnit.app
        ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj L)) :=
    (HomotopyCategory.Plus.localizerMorphism_derives _).isIso_of_isRightDerivedFunctor _ _
  (NatIso.ofComponents (fun L ↦ @asIso _ _ _ _ (F.rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj L)) (this L))
    (fun _ ↦ F.rightDerivedFunctorPlusUnit.naturality _)).symm

end RightDerived

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

open DerivedCategory

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
  {G : A ⥤ B} {F : B ⥤ A} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [F.Additive] (adj : G ⊣ F)

/-- The adjunction on bounded below complexes up to homotopy. -/
def mapHomotopyPlus : G.mapHomotopyCategoryPlus ⊣ F.mapHomotopyCategoryPlus where
  unit :=
    { app := fun K ↦ ObjectProperty.homMk
        ((HomotopyCategory.quotient A _).map (adj.mapComplexes.unit.app K.obj.as))
      naturality := fun K L f ↦ by
        obtain ⟨f, rfl⟩ := ObjectProperty.homMk_surjective f
        obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_surjective f
        ext
        exact congrArg (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map
          (adj.mapComplexes.unit.naturality g) }
  counit :=
    { app := fun K ↦ ObjectProperty.homMk
        ((HomotopyCategory.quotient B _).map (adj.mapComplexes.counit.app K.obj.as))
      naturality := fun K L f ↦ by
        obtain ⟨f, rfl⟩ := ObjectProperty.homMk_surjective f
        obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient B (ComplexShape.up ℤ)).map_surjective f
        ext
        exact congrArg (HomotopyCategory.quotient B (ComplexShape.up ℤ)).map
          (adj.mapComplexes.counit.naturality g) }
  left_triangle_components K := by
    ext
    exact (((HomotopyCategory.quotient B (ComplexShape.up ℤ)).map_comp _ _).symm.trans
      (congrArg _ (adj.mapComplexes.left_triangle_components K.obj.as))).trans
      ((HomotopyCategory.quotient B (ComplexShape.up ℤ)).map_id _)
  right_triangle_components K := by
    ext
    exact (((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_comp _ _).symm.trans
      (congrArg _ (adj.mapComplexes.right_triangle_components K.obj.as))).trans
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_id _)

variable [EnoughInjectives B]

/-- The counit of the derived adjunction on bounded below derived categories. -/
def derivedPlusCounit : F.rightDerivedFunctorPlus ⋙ G.mapDerivedPlus ⟶ 𝟭 _ :=
  Plus.natTransOfModel
    { app := fun L ↦ G.mapDerivedPlus.map (F.rightDerivedModelIso.hom.app L) ≫
        G.mapDerivedPlusFactors.hom.app _ ≫ DerivedCategory.Plus.Qh.map
          (adj.mapHomotopyPlus.counit.app ((InjectiveObject.ι B).mapHomotopyCategoryPlus.obj L))
      naturality := fun L L' f ↦ by
        have h₁ := F.rightDerivedModelIso.hom.naturality f
        have h₂ := G.mapDerivedPlusFactors.hom.naturality (F.mapHomotopyCategoryPlus.map
          ((InjectiveObject.ι B).mapHomotopyCategoryPlus.map f))
        have h₃ := congrArg DerivedCategory.Plus.Qh.map (adj.mapHomotopyPlus.counit.naturality
          ((InjectiveObject.ι B).mapHomotopyCategoryPlus.map f))
        dsimp at h₁ h₂ h₃ ⊢
        simp only [Functor.map_comp] at h₃
        erw [← G.mapDerivedPlus.map_comp_assoc, h₁, G.mapDerivedPlus.map_comp, Category.assoc,
          reassoc_of% h₂, h₃]
        erw [Category.assoc, Category.assoc]
        rfl }

theorem derivedPlusCounit_bijective (X : DerivedCategory.Plus A) (Y : DerivedCategory.Plus B) :
    Function.Bijective fun φ : X ⟶ F.rightDerivedFunctorPlus.obj Y ↦
      G.mapDerivedPlus.map φ ≫ adj.derivedPlusCounit.app Y := by
  obtain ⟨K, ⟨eX⟩⟩ : ∃ K, Nonempty (Plus.Qh.obj K ≅ X) := ⟨_, ⟨Plus.Qh.objObjPreimageIso X⟩⟩
  obtain ⟨L, ⟨eY⟩⟩ : ∃ L, Nonempty ((Plus.modelFunctor B).obj L ≅ Y) :=
    ⟨_, ⟨(Plus.modelFunctor B).objObjPreimageIso Y⟩⟩
  let I := (InjectiveObject.ι B).mapHomotopyCategoryPlus.obj L
  let r := F.rightDerivedModelIso.app L
  have key : ∀ f : K ⟶ F.mapHomotopyCategoryPlus.obj I,
      G.mapDerivedPlus.map (eX.inv ≫ Plus.Qh.map f ≫ r.inv ≫
        F.rightDerivedFunctorPlus.map eY.hom) ≫ adj.derivedPlusCounit.app Y =
      G.mapDerivedPlus.map eX.inv ≫ G.mapDerivedPlusFactors.hom.app K ≫
        Plus.Qh.map ((adj.mapHomotopyPlus.homEquiv K I).symm f) ≫ eY.hom := by
    intro f
    have hn := adj.derivedPlusCounit.naturality eY.hom
    dsimp at hn
    simp only [Functor.map_comp, Category.assoc, hn]
    congr 1
    rw [derivedPlusCounit, Plus.natTransOfModel_app]
    dsimp [r, I]
    simp only [Category.assoc]
    erw [← G.mapDerivedPlus.map_comp_assoc (F.rightDerivedModelIso.inv.app L),
      Iso.inv_hom_id_app]
    erw [G.mapDerivedPlus.map_id, Category.id_comp]
    rw [Adjunction.homEquiv_counit, Functor.map_comp]
    erw [Category.assoc, Category.assoc]
    exact G.mapDerivedPlusFactors.hom.naturality_assoc f _
  let e₁ : (K ⟶ F.mapHomotopyCategoryPlus.obj I) → (X ⟶ F.rightDerivedFunctorPlus.obj Y) :=
    fun f ↦ eX.inv ≫ Plus.Qh.map f ≫ r.inv ≫ F.rightDerivedFunctorPlus.map eY.hom
  let e₂ : (G.mapHomotopyCategoryPlus.obj K ⟶ I) → (G.mapDerivedPlus.obj X ⟶ Y) :=
    fun g ↦ G.mapDerivedPlus.map eX.inv ≫ G.mapDerivedPlusFactors.hom.app K ≫
      Plus.Qh.map g ≫ eY.hom
  have hG : G.PreservesMonomorphisms := inferInstance
  have hI : ∀ n, Injective ((F.mapHomotopyCategoryPlus.obj I).obj.as.X n) := fun n ↦
    adj.map_injective (I.obj.as.X n) inferInstance
  obtain ⟨n, hn⟩ : ∃ n, CochainComplex.IsStrictlyGE (F.mapHomotopyCategoryPlus.obj I).1.as n :=
    (HomotopyCategory.plus_quotient_obj_iff _).1 (F.mapHomotopyCategoryPlus.obj I).2
  have hK := CochainComplex.isKInjective_of_injective (F.mapHomotopyCategoryPlus.obj I).1.as n
  have h₁ : Function.Bijective e₁ :=
    (((Iso.homCongr eX ((r.symm ≪≫ F.rightDerivedFunctorPlus.mapIso eY))).bijective.comp
      (Plus.Qh_map_bijective_of_isKInjective K _ hK)))
  have h₂ : Function.Bijective e₂ := by
    refine Eq.mp (congrArg Function.Bijective (funext fun g ↦ ?_))
      ((Iso.homCongr ((G.mapDerivedPlusFactors.app K).symm ≪≫ G.mapDerivedPlus.mapIso eX)
      eY).bijective.comp (Plus.Qh_map_bijective_model (G.mapHomotopyCategoryPlus.obj K) L))
    change ((G.mapDerivedPlus.map eX.inv ≫ G.mapDerivedPlusFactors.hom.app K) ≫
      Plus.Qh.map g ≫ eY.hom) = _
    exact Category.assoc _ _ _
  have h₃ := h₂.comp (adj.mapHomotopyPlus.homEquiv K I).symm.bijective
  rw [show e₂ ∘ ⇑(adj.mapHomotopyPlus.homEquiv K I).symm =
    (fun φ ↦ G.mapDerivedPlus.map φ ≫ adj.derivedPlusCounit.app Y) ∘ e₁ from
      funext fun f ↦ (key f).symm] at h₃
  exact (Function.Bijective.of_comp_iff _ h₁).1 h₃

/-- An exact left adjoint is left adjoint to the right derived functor of its right adjoint. -/
def derivedPlus : G.mapDerivedPlus ⊣ F.rightDerivedFunctorPlus :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦ (Equiv.ofBijective _ (adj.derivedPlusCounit_bijective X Y)).symm
      homEquiv_naturality_left_symm := fun f g ↦ by
        change G.mapDerivedPlus.map (f ≫ g) ≫ _ = _ ≫ G.mapDerivedPlus.map g ≫ _
        rw [Functor.map_comp, Category.assoc]
      homEquiv_naturality_right := fun {X Y Y'} f g ↦ by
        let e (Z : DerivedCategory.Plus B) := Equiv.ofBijective _
          (adj.derivedPlusCounit_bijective X Z)
        apply (e Y').injective
        refine ((e Y').apply_symm_apply (f ≫ g)).trans ?_
        change _ = G.mapDerivedPlus.map ((e Y).symm f ≫ F.rightDerivedFunctorPlus.map g) ≫ _
        rw [Functor.map_comp, Category.assoc]
        erw [adj.derivedPlusCounit.naturality g, ← Category.assoc]
        exact congrArg (· ≫ g) ((e Y).apply_symm_apply f).symm }

end CategoryTheory.Adjunction
