import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Localization.Adjunction

/-!
# Exact functors on derived categories: adjunctions, composites, natural transformations

An adjunction between exact functors gives one between the induced functors on complexes and on
derived categories, a composite of exact functors induces the composite, and a natural
transformation between exact functors induces one between the derived functors.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {C : Type u₃} [Category.{v₃} C] [Abelian C]

/-- An adjunction between additive functors, applied degree by degree to complexes. -/
def Adjunction.mapComplexes {G : A ⥤ B} {F : B ⥤ A} [G.Additive] [F.Additive] (adj : G ⊣ F) :
    G.mapHomologicalComplex (ComplexShape.up ℤ) ⊣
      F.mapHomologicalComplex (ComplexShape.up ℤ) where
  unit :=
    { app := fun K ↦
        { f := fun n ↦ adj.unit.app (K.X n)
          comm' := fun i j _ ↦ (adj.unit.naturality (K.d i j)).symm }
      naturality := fun K L f ↦ by ext n; exact adj.unit.naturality (f.f n) }
  counit :=
    { app := fun K ↦
        { f := fun n ↦ adj.counit.app (K.X n)
          comm' := fun i j _ ↦ (adj.counit.naturality (K.d i j)).symm }
      naturality := fun K L f ↦ by ext n; exact adj.counit.naturality (f.f n) }
  left_triangle_components K := by ext n; exact adj.left_triangle_components (K.X n)
  right_triangle_components K := by ext n; exact adj.right_triangle_components (K.X n)

variable [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B] [HasDerivedCategory.{w₃} C]

/-- An adjunction between exact functors induces an adjunction on derived categories. -/
def Adjunction.mapDerived {G : A ⥤ B} {F : B ⥤ A} [G.Additive] [F.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (adj : G ⊣ F) :
    G.mapDerivedCategory ⊣ F.mapDerivedCategory :=
  letI : CatCommSq (G.mapHomologicalComplex (ComplexShape.up ℤ)) DerivedCategory.Q
      DerivedCategory.Q G.mapDerivedCategory := ⟨G.mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq (F.mapHomologicalComplex (ComplexShape.up ℤ)) DerivedCategory.Q
      DerivedCategory.Q F.mapDerivedCategory := ⟨F.mapDerivedCategoryFactors.symm⟩
  adj.mapComplexes.localization DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) DerivedCategory.Q
    (HomologicalComplex.quasiIso B (ComplexShape.up ℤ)) _ _

section NatTrans

variable {F G : A ⥤ B} [F.Additive] [G.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- A natural transformation between exact functors induces one on derived categories. -/
def NatTrans.mapDerived (α : F ⟶ G) : F.mapDerivedCategory ⟶ G.mapDerivedCategory :=
  Localization.liftNatTrans DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (F.mapHomologicalComplex _ ⋙ DerivedCategory.Q) (G.mapHomologicalComplex _ ⋙ DerivedCategory.Q)
    _ _ (Functor.whiskerRight (NatTrans.mapHomologicalComplex α _) _)

/-- The induced transformation on the class of a complex. -/
theorem NatTrans.mapDerived_app (α : F ⟶ G) (K : CochainComplex A ℤ) :
    (NatTrans.mapDerived α).app (DerivedCategory.Q.obj K) =
      F.mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α _).app K) ≫
          G.mapDerivedCategoryFactors.inv.app K :=
  Localization.liftNatTrans_app ..

/-- A natural isomorphism between exact functors induces one on derived categories. -/
def NatIso.mapDerived (α : F ≅ G) : F.mapDerivedCategory ≅ G.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (F.mapHomologicalComplex _ ⋙ DerivedCategory.Q) (G.mapHomologicalComplex _ ⋙ DerivedCategory.Q)
    _ _ (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex α _) _)

end NatTrans

/-- The functor induced by a composite of exact functors is the composite of the induced
functors. -/
def Functor.mapDerivedComp (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] [PreservesFiniteLimits (F ⋙ G)]
    [PreservesFiniteColimits (F ⋙ G)] :
    (F ⋙ G).mapDerivedCategory ≅ F.mapDerivedCategory ⋙ G.mapDerivedCategory :=
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
      ((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      (F.mapDerivedCategory ⋙ G.mapDerivedCategory) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.mapDerivedCategoryFactors _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ G.mapDerivedCategoryFactors ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (NatIso.ofComponents fun _ ↦ Iso.refl _) _⟩
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    ((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    ((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    _ _ (Iso.refl _)

end CategoryTheory
