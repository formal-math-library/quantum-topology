import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.StatementNotions.WebsterWilliamson.WeightPieces

/-!
# Forgetting Frobenius maps

A complex of sheaves with Frobenius maps is in the derived category a complex of sheaves `E` with a
map from its inverse image to `E`. A functor on complexes of sheaves with Frobenius maps whose
values have an operator often comes from a functor `F` on complexes of sheaves with a transformation
from `F E` to the value of `F` at the inverse image of `E`.
-/

open CategoryTheory Limits TopologicalSpace
open TopCat.Sheaf hiding pullback
open TopCat.Sheaf.Microlocal

noncomputable section

namespace WebsterWilliamson.FrobeniusSheaf

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard

variable {X : TopCat.{0}} (φ : X ⟶ X)

/-- The functor that forgets the Frobenius maps, on complexes. -/
abbrev forgetPlus : DerivedCategory.Plus (FrobeniusSheaf φ) ⥤ DPlus ℂ X :=
  (Endofunctor.Coalgebra.forget (pushforward (ModuleCat.{0} ℂ) φ)).mapDerivedPlus

/-- The Frobenius map, as a map from the inverse image of a sheaf. -/
def inverseStr : Endofunctor.Coalgebra.forget (pushforward (ModuleCat.{0} ℂ) φ) ⋙
    TopCat.Sheaf.pullback _ φ ⟶ Endofunctor.Coalgebra.forget _ :=
  Functor.whiskerRight (StatementNotions.EndofunctorCoalgebra.structureMap _) _ ≫
    Functor.whiskerLeft (Endofunctor.Coalgebra.forget _)
      (pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) φ).counit

/-- The Frobenius map, as a map from the inverse image of a complex. -/
def inversePlus : forgetPlus φ ⋙ inverseImagePlus ℂ φ ⟶ forgetPlus φ :=
  have := comp_preservesFiniteLimits
    (Endofunctor.Coalgebra.forget (pushforward (ModuleCat.{0} ℂ) φ)) (TopCat.Sheaf.pullback _ φ)
  have := comp_preservesFiniteColimits
    (Endofunctor.Coalgebra.forget (pushforward (ModuleCat.{0} ℂ) φ)) (TopCat.Sheaf.pullback _ φ)
  (Functor.mapDerivedPlusComp _ _).inv ≫ NatTrans.mapDerivedPlus (inverseStr φ)

variable (X) in
/-- Hypercohomology in degree `r`. -/
abbrev hypercohomologyPlus (r : ℤ) : DPlus ℂ X ⥤ ModuleCat.{0} ℂ :=
  (ClassicalLanglands.globalSections ℂ X).rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor _ r

/-- A functor `H` to complexes with operators lies over a functor `F` on complexes of sheaves, if
its values without the operators are those of `F`, and the operators come from the Frobenius maps by
a transformation from the values of `F` to those at the inverse images. -/
structure OperatorLift
    (H : DerivedCategory.Plus (FrobeniusSheaf φ) ⥤
      CochainComplex (Endofunctor.Coalgebra (𝟭 (ModuleCat.{0} ℂ))) ℤ)
    (F : DPlus ℂ X ⥤ CochainComplex (ModuleCat.{0} ℂ) ℤ) where
  /-- The values without the operators. -/
  iso : H ⋙ (Endofunctor.Coalgebra.forget _).mapHomologicalComplex _ ≅ forgetPlus φ ⋙ F
  /-- The transformation to the values at the inverse images. -/
  trans : F ⟶ inverseImagePlus ℂ φ ⋙ F
  str_comp (E : DerivedCategory.Plus (FrobeniusSheaf φ)) (p : ℤ) :
    ((H.obj E).X p).str ≫ (iso.hom.app E).f p =
      (iso.hom.app E).f p ≫ (trans.app _).f p ≫ (F.map ((inversePlus φ).app E)).f p

end WebsterWilliamson.FrobeniusSheaf
