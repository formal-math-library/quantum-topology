import Canon.ClassicalLanglands.Hypercohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.CohomologyRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.PointSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.UniversalElement
import Mathlib.Algebra.Homology.ShortComplex.Linear

/-!
# Hypercohomology and the constant sheaf

Hypercohomology classes of degree `t` of a complex of sheaves are the maps to it from the constant
sheaf in degree `t`.  Hypercohomology is linear, and that of a direct image is that of the complex.
-/

universe w w' u

open CategoryTheory Limits Pretriangulated DerivedCategory TopCat.Sheaf.Microlocal

noncomputable section

namespace StatementNotions.WebsterWilliamson

theorem linear_homologyFunctor {R C : Type*} [Ring R] [Category* C] [Abelian C] [Linear R C]
    [HasDerivedCategory.{w} C] (n : ℤ) : (homologyFunctor C n).Linear R := by
  have h : (HomologicalComplex.homologyFunctor C (.up ℤ) n).Linear R :=
    ⟨fun f r => ShortComplex.homologyMap_smul
      ((HomologicalComplex.shortComplexFunctor C (.up ℤ) n).map f) r⟩
  let : Localization.Lifting Q (HomologicalComplex.quasiIso C (.up ℤ))
    (HomologicalComplex.homologyFunctor C (.up ℤ) n) (homologyFunctor C n) :=
      ⟨homologyFunctorFactors C n⟩
  exact (Localization.functor_linear_iff Q (HomologicalComplex.quasiIso C (.up ℤ)) R
    (HomologicalComplex.homologyFunctor C (.up ℤ) n) _).1 h

/-- A right adjoint of a linear functor is linear. -/
theorem linear_of_adjunction_right {k C D : Type*} [Ring k] [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] {F : C ⥤ D} {G : D ⥤ C} [F.Additive]
    [G.Additive] [F.Linear k] (adj : F ⊣ G) : G.Linear k where
  map_smul f r := by
    apply (adj.homEquiv _ _).symm.injective
    simp [Adjunction.homEquiv_counit]

section Shift

variable {k : Type u} [Ring k] {C : Type*} [Category* C]

/-- A universal element gives one of every shift of the functor. -/
theorem HasUniversalElement.shift [HasShift C ℤ] {H : C ⥤ ModuleCat.{w} k} [H.ShiftSequence ℤ]
    {P : C} (h : HasUniversalElement H P) (n : ℤ) :
    HasUniversalElement (H.shift n) (P⟦-n⟧) :=
  ((h.of_natIso (H.isoShiftZero ℤ).symm).of_adjunction (shiftEquiv C n).symm.toAdjunction).of_natIso
    (H.shiftIso n 0 n (add_zero n))

end Shift

section Plus

variable (k : Type u) [Ring k] [HasDerivedCategory.{w} (ModuleCat.{u} k)]

/-- Cohomology in degree zero has a universal element on the ring, also on complexes that are
bounded below. -/
theorem hasUniversalElement_plus :
    HasUniversalElement (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} k) 0)
      ((DerivedCategory.Plus.singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)) :=
  ((hasUniversalElement_homologyFunctor k).of_iso
    ((DerivedCategory.Plus.singleFunctorιIso _ 0).app _).symm).of_fullyFaithful
      (DerivedCategory.TStructure.t.plus.fullyFaithfulι)

end Plus

section Space

variable (k : Type u) [CommRing k] (X : TopCat.{u})

attribute [local instance] sheafLinear

instance : PreservesFiniteLimits (pointSheaf k) :=
  inferInstanceAs (PreservesFiniteLimits (Functor.const _ ⋙ presheafToSheaf _ _))

/-- Constant sheaves on a space, as inverse images from the point, are left adjoint to global
sections. -/
def constantAdjunction :
    pointSheaf k ⋙ TopCat.Sheaf.pullback (ModuleCat.{u} k) (toPoint X) ⊣
      ClassicalLanglands.globalSections k X :=
  ((pointAdjunction k).comp
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) (toPoint X))).ofNatIsoRight
      (Iso.refl _)

variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} k)]

instance : PreservesFiniteLimits
    (pointSheaf k ⋙ TopCat.Sheaf.pullback (ModuleCat.{u} k) (toPoint X)) :=
  comp_preservesFiniteLimits _ _

instance : PreservesFiniteColimits
    (pointSheaf k ⋙ TopCat.Sheaf.pullback (ModuleCat.{u} k) (toPoint X)) :=
  have := (constantAdjunction k X).leftAdjoint_preservesColimits
  inferInstance

instance : PreservesFiniteColimits (pointSheaf k) :=
  have := (pointAdjunction k).leftAdjoint_preservesColimits
  inferInstance

/-- The derived functor of constant sheaves on the ring. -/
def derivedConstantIso :
    (pointSheaf k ⋙ TopCat.Sheaf.pullback (ModuleCat.{u} k) (toPoint X)).mapDerivedPlus.obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (ModuleCat.of k k)) ≅ constantPlus k X :=
  (derivedPlusCompIso (F := pointSheaf k)
    (G := TopCat.Sheaf.pullback (ModuleCat.{u} k) (toPoint X)) (Iso.refl _)).symm.app _ ≪≫
    (inverseImagePlus k (toPoint X)).mapIso
      (DerivedCategory.TStructure.t.plus.fullyFaithfulι.preimageIso
        ((pointSheaf k).mapDerivedCategory.mapIso
          ((DerivedCategory.Plus.singleFunctorιIso _ 0).app (ModuleCat.of k k)) ≪≫
          ((pointSheaf k).mapDerivedCategorySingleFunctor 0).app (ModuleCat.of k k) ≪≫
          ((DerivedCategory.Plus.singleFunctorιIso _ 0).app _).symm))

instance : (ClassicalLanglands.globalSections k X).rightDerivedFunctorPlus.Additive :=
  (constantAdjunction k X).derivedPlus.right_adjoint_additive

instance : (ClassicalLanglands.globalSections k X).rightDerivedFunctorPlus.Linear k := by
  have : (pointSections k).Linear k := ⟨fun _ _ => rfl⟩
  have : (pointSheaf k).Linear k := linear_of_adjunction (pointAdjunction k)
  have : (pointSheaf k ⋙
      TopCat.Sheaf.pullback (ModuleCat.{u} k) (toPoint X)).mapDerivedPlus.Linear k :=
    ⟨fun a r => by
      apply DerivedCategory.Plus.ι.map_injective
      exact (pointSheaf k ⋙ TopCat.Sheaf.pullback (ModuleCat.{u} k)
        (toPoint X)).mapDerivedCategory.map_smul r a.hom⟩
  exact linear_of_adjunction_right (constantAdjunction k X).derivedPlus

instance (t : ℤ) : (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} k) t).Linear k :=
  have := linear_homologyFunctor (R := k) (C := ModuleCat.{u} k) t
  inferInstanceAs ((DerivedCategory.Plus.ι ⋙ homologyFunctor (ModuleCat.{u} k) t).Linear k)

/-- **Hypercohomology classes of degree `t` are the maps from the constant sheaf in degree `t`.** -/
theorem hasUniversalElement_hypercohomology (t : ℤ) :
    HasUniversalElement ((ClassicalLanglands.globalSections k X).rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor _ t) ((constantPlus k X)⟦-t⟧) :=
  (((hasUniversalElement_plus k).shift t).of_adjunction
    (constantAdjunction k X).derivedPlus).of_iso
      (((pointSheaf k ⋙ TopCat.Sheaf.pullback (ModuleCat.{u} k)
        (toPoint X)).mapDerivedPlus.commShiftIso (-t)).app _ ≪≫
          (shiftFunctor _ (-t)).mapIso (derivedConstantIso k X))

variable {X} {Y : TopCat.{u}} (f : X ⟶ Y)

/-- The derived functor of constant sheaves commutes with inverse images. -/
def constantInverseImageIso :
    (pointSheaf k ⋙ TopCat.Sheaf.pullback (ModuleCat.{u} k) (toPoint Y)).mapDerivedPlus ⋙
        inverseImagePlus k f ≅
      (pointSheaf k ⋙ TopCat.Sheaf.pullback (ModuleCat.{u} k) (toPoint X)).mapDerivedPlus :=
  derivedPlusCompIso (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (pointSheaf k) (pullbackCompIso k f (toPoint Y)))

/-- The derived global sections of a direct image are those of the object. -/
def directImageGlobalSectionsIso :
    directImagePlus k f ⋙ (ClassicalLanglands.globalSections k Y).rightDerivedFunctorPlus ≅
      (ClassicalLanglands.globalSections k X).rightDerivedFunctorPlus :=
  (((constantAdjunction k Y).derivedPlus.comp (directImageAdjunction k f)).ofNatIsoLeft
    (constantInverseImageIso k f)).rightAdjointUniq (constantAdjunction k X).derivedPlus

end Space

end StatementNotions.WebsterWilliamson
