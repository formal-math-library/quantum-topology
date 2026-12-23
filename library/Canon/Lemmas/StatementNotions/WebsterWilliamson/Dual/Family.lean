import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedLinear
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedSingle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Adjoint
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Sheaves of maps between objects in degree zero

Let `E X` be exact functors that depend on an object `X` of a site. For objects `K` and `L` in
degree zero, the sheaf of the maps from `E X K` to `L` does not change in the derived category.

## Main definitions

* `WebsterWilliamson.derivedFamily`: the functors `E X` on complexes.
* `WebsterWilliamson.mapsSheafSingle`: the sheaves of maps between objects in degree zero.
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

instance : (Plus.singleFunctor A 0).Full := .of_comp_faithful_iso (Plus.singleFunctorιIso A 0)

instance : (Plus.singleFunctor A 0).Faithful := .of_comp_iso (Plus.singleFunctorιIso A 0)

instance {R : Type*} [Ring R] [Linear R A] : (Plus.singleFunctor A 0).Linear R where
  map_smul f r :=
    have := Functor.linear_of_iso R (Plus.singleFunctorιIso A 0).symm
    Plus.ι.map_injective ((this.map_smul f r).trans (Plus.ι.map_smul r _).symm)

section

variable {C : Type*} [Category* C] (E : C ⥤ A ⥤ A) [∀ X, (E.obj X).Additive]
  [∀ X, PreservesFiniteLimits (E.obj X)] [∀ X, PreservesFiniteColimits (E.obj X)]

/-- Exact functors that depend on an object, on complexes. -/
def derivedFamily : C ⥤ Plus A ⥤ Plus A where
  obj X := (E.obj X).mapDerivedPlus
  map f := NatTrans.mapDerivedPlus (E.map f)
  map_id X := by rw [CategoryTheory.Functor.map_id, mapDerivedPlus_id]
  map_comp f g := by rw [Functor.map_comp, mapDerivedPlus_comp]

/-- The values of exact functors on objects in degree zero. -/
def derivedFamilySingleIso : Plus.singleFunctor A 0 ⋙ (derivedFamily E).flip ≅
    E.flip ⋙ (Functor.whiskeringRight C A (Plus A)).obj (Plus.singleFunctor A 0) :=
  NatIso.ofComponents (fun K ↦ NatIso.ofComponents (fun X ↦ (singlePlusIso (E.obj X)).app K)
      fun f ↦ mapDerivedPlus_app_comp_singlePlusIso K (E.map f))
    fun f ↦ NatTrans.ext (funext fun X ↦ (singlePlusIso (E.obj X)).hom.naturality f)

end

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] (J : GrothendieckTopology C)
  {R : Type} [CommRing R] [Linear R A] [LocallySmall.{0} A] [LocallySmall.{0} (Plus A)]
  (E : C ⥤ A ⥤ A) [∀ X, (E.obj X).Additive] [∀ X, PreservesFiniteLimits (E.obj X)]
  [∀ X, PreservesFiniteColimits (E.obj X)] (L : A)

/-- The sheaves of the maps between objects in degree zero. -/
def mapsSheafSingle : (Plus.singleFunctor A 0).op ⋙
      (mapsSheaf J R (derivedFamily E)).obj ((Plus.singleFunctor A 0).obj L) ≅
    (mapsSheaf J R E).obj L :=
  mapsSheafIso J (derivedFamilySingleIso E) (mapsToFullyFaithful R (Plus.singleFunctor A 0) L)

end WebsterWilliamson
