import Canon.Other.Proofs.Category.Fusion.GrothendieckRing.Multiplicity
import Canon.Other.Proofs.Category.Semisimple
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Small models of semisimple linear categories

A semisimple linear category with finite-dimensional spaces of morphisms over a field in a given
universe, whose classes of simple objects form a small set, is essentially small in that
universe: each object is a finite sum of representatives of the classes.

## Main results

* `Canon.essentiallySmall_of_small_simpleClass`;
* `Canon.isSemisimpleCategory_of_isEquivalence`.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon

universe w v u v' u'

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- A semisimple linear category with small classes of simple objects is essentially small. -/
theorem essentiallySmall_of_small_simpleClass (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Abelian C] [Linear k C] [IsSemisimpleCategory C] [∀ X Y : C, Module.Finite k (X ⟶ Y)]
    [Small.{w} (SimpleClass C)] : EssentiallySmall.{w} C := by
  have hsmall : LocallySmall.{w} C :=
    ⟨fun X Y => small_map (Module.finBasis k (X ⟶ Y)).equivFun.toEquiv⟩
  refine (essentiallySmall_iff C).2 ⟨?_, hsmall⟩
  refine small_of_surjective (α := Σ n : ℕ, Fin n → SimpleClass C)
    (f := fun p => toSkeleton (⨁ fun i => (p.2 i).rep)) fun c => ?_
  obtain ⟨X, rfl⟩ := Quotient.exists_rep c
  obtain ⟨n, f, hf, ⟨e⟩⟩ := exists_iso_biproduct X
  exact ⟨⟨n, fun i => @SimpleClass.mk C _ _ (f i) (hf i)⟩, Quotient.sound
    ⟨(biproduct.mapIso fun i => (@SimpleClass.rep_mk C _ _ (f i) (hf i)).some) ≪≫ e.symm⟩⟩

/-- A category equivalent to a semisimple abelian one by an additive functor is semisimple. -/
theorem isSemisimpleCategory_of_isEquivalence {C : Type u} [Category.{v} C] [Abelian C]
    [IsSemisimpleCategory C] {D : Type u'} [Category.{v'} D] [Preadditive D] (F : C ⥤ D)
    [F.IsEquivalence] [F.Additive] : IsSemisimpleCategory D where
  isSemisimpleObject Y := by
    obtain ⟨n, f, hf, ⟨e⟩⟩ := exists_iso_biproduct (F.objPreimage Y)
    exact ⟨n, fun i => F.obj (f i), fun i => haveI := hf i; simple_obj F (f i),
      F.mapBicone (biproduct.bicone f), ⟨isBilimitOfPreserves F (biproduct.isBilimit f)⟩,
      ⟨(F.objObjPreimageIso Y).symm ≪≫ F.mapIso e⟩⟩
  isIso_of_ne_zero {X Y} hX hY f hf := by
    have : Simple (F.inv.obj X) := simple_obj F.inv X
    have : Simple (F.inv.obj Y) := simple_obj F.inv Y
    have : IsIso (F.inv.map f) :=
      isIso_of_hom_simple fun h => hf (F.inv.map_injective (h.trans (F.inv.map_zero X Y).symm))
    exact isIso_of_reflects_iso f F.inv

end Canon

end
