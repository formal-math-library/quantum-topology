import Canon.Other.Proofs.HopfAlgebra.ModuleCategory
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The abelian category of finite-dimensional modules

For a bialgebra of finite dimension, the finite-dimensional modules are the finitely generated
ones, and so they form an abelian category.
-/

open CategoryTheory Limits

namespace Canon.FinDimModule

noncomputable section

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]

/-- A module of finite dimension over `k` is finitely generated over `H`. -/
instance (X : FinDimModule k H) : Module.Finite H X :=
  Module.Finite.of_restrictScalars_finite k H X

/-- A finite-dimensional module as a finitely generated module over `H`. -/
def toFG : FinDimModule k H ⥤ FGModuleCat.{u} H where
  obj X := FGModuleCat.of H X
  map f := FGModuleCat.ofHom ⟨⟨f.hom.hom.hom, map_add _⟩, comm_apply f⟩

instance : (toFG (k := k) (H := H)).Additive where

instance : (toFG (k := k) (H := H)).Faithful where
  map_injective {_ _ _ _} w := hom_ext <| FGModuleCat.hom_ext <| LinearMap.ext fun x =>
    congrArg (fun m => m.hom.hom x) w

instance : (toFG (k := k) (H := H)).Full where
  map_surjective {X Y} g :=
    let L : X →ₗ[H] Y := g.hom.hom
    ⟨⟨FGModuleCat.ofHom
        { toFun := L
          map_add' := map_add L
          map_smul' := fun c x => by
            simp only [RingHom.id_apply]
            rw [← IsScalarTower.algebraMap_smul H c x, L.map_smul, IsScalarTower.algebraMap_smul] },
      fun h => LinearMap.ext fun x => L.map_smul h x⟩,
      FGModuleCat.hom_ext (LinearMap.ext fun _ => rfl)⟩

variable [FiniteDimensional k H]

instance : (toFG (k := k) (H := H)).EssSurj where
  mem_essImage M := by
    let : Module k M := Module.compHom M (algebraMap k H)
    have : IsScalarTower k H M := ⟨fun c h m => by
      show (c • h) • m = algebraMap k H c • h • m
      rw [Algebra.smul_def, mul_smul]⟩
    have : FiniteDimensional k M := Module.Finite.trans H M
    have : Module.Finite H (of k H M) := Module.Finite.of_restrictScalars_finite k H _
    exact ⟨of k H M, ⟨ObjectProperty.isoMk _ (LinearEquiv.toModuleIso
      { toFun := _root_.id
        invFun := _root_.id
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })⟩⟩

instance : (toFG (k := k) (H := H)).IsEquivalence where

instance hasFiniteProducts : HasFiniteProducts (FinDimModule k H) :=
  haveI : IsNoetherianRing H := IsNoetherianRing.of_finite k H
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (toFG (k := k) (H := H))⟩

/-- Finite-dimensional modules over a bialgebra of finite dimension form an abelian category. -/
instance abelian : Abelian (FinDimModule k H) :=
  haveI : IsNoetherianRing H := IsNoetherianRing.of_finite k H
  abelianOfEquivalence toFG

end

end Canon.FinDimModule
