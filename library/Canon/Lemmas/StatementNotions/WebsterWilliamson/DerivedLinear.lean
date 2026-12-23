import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedAdditive
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.ShortComplex.Linear

/-!
# Right derived functors are linear

The right derived functor of a linear functor, on bounded below derived categories, is linear. So
are the homology functors.
-/

noncomputable section

open CategoryTheory

namespace WebsterWilliamson

variable {R : Type*} [Ring R]

section

variable {C : Type*} [Category* C] [Abelian C] [Linear R C]

variable [HasDerivedCategory C]

instance (n : ℤ) : (DerivedCategory.homologyFunctor C n).Linear R := by
  let W := HomologicalComplex.quasiIso C (ComplexShape.up ℤ)
  have : (HomologicalComplex.homologyFunctor C (.up ℤ) n).Linear R := ⟨fun f r ↦
    ShortComplex.homologyMap_smul ((HomologicalComplex.shortComplexFunctor C (.up ℤ) n).map f) r⟩
  have : Localization.Lifting DerivedCategory.Q W (HomologicalComplex.homologyFunctor C _ n)
    (DerivedCategory.homologyFunctor C n) := ⟨DerivedCategory.homologyFunctorFactors C n⟩
  exact (Localization.functor_linear_iff DerivedCategory.Q W R
    (HomologicalComplex.homologyFunctor C _ n) _).1 inferInstance

instance (n : ℤ) : (DerivedCategory.Plus.homologyFunctor C n).Linear R :=
  inferInstanceAs ((_ ⋙ _).Linear R)

end

section

instance {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
    [CategoryTheory.Linear R A] [CategoryTheory.Linear R B] (F : A ⥤ B) [F.Additive] [F.Linear R] :
    F.mapHomotopyCategoryPlus.Linear R where
  map_smul f r :=
    ObjectProperty.hom_ext _ ((F.mapHomotopyCategory (ComplexShape.up ℤ)).map_smul r f.hom)

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [CategoryTheory.Linear R C] [CategoryTheory.Linear R D] [HasDerivedCategory C]
  [HasDerivedCategory D]

instance : (DerivedCategory.Plus.Qh (C := C)).Linear R where
  map_smul f r := ObjectProperty.hom_ext _ (DerivedCategory.Qh.map_smul r f.hom)

instance : (DerivedCategory.Plus.modelFunctor C).Linear R :=
  inferInstanceAs ((_ ⋙ _).Linear R)

instance (F : C ⥤ D) [F.Additive] [F.Linear R] [EnoughInjectives C] :
    F.rightDerivedFunctorPlus.Linear R :=
  have : (DerivedCategory.Plus.modelFunctor C ⋙ F.rightDerivedFunctorPlus).Linear R :=
    Functor.linear_of_iso R F.rightDerivedModelIso.symm
  Functor.linear_of_full_essSurj_comp (DerivedCategory.Plus.modelFunctor C) _

variable (G : C ⥤ D) [G.Additive] [Limits.PreservesFiniteLimits G]
  [Limits.PreservesFiniteColimits G] [G.Linear R]

instance : G.mapDerivedCategory.Linear R := by
  let W := HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
  have : Localization.Lifting DerivedCategory.Qh W (G.mapHomotopyCategory _ ⋙ DerivedCategory.Qh)
    G.mapDerivedCategory := ⟨G.mapDerivedCategoryFactorsh⟩
  exact (Localization.functor_linear_iff DerivedCategory.Qh W R
    (G.mapHomotopyCategory _ ⋙ DerivedCategory.Qh) _).1 inferInstance

instance : G.mapDerivedPlus.Linear R where
  map_smul f r := ObjectProperty.hom_ext _ (G.mapDerivedCategory.map_smul r f.hom)

end

end WebsterWilliamson
