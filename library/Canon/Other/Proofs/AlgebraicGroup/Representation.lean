import Canon.Other.Proofs.AlgebraicGroup.Points
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Algebraic representations of a group functor

A representation of a group-valued functor `G` on commutative `k`-algebras is a `k`-module `V`
with actions of `G(R)` on `R ⊗ V` by `R`-linear maps, natural in `R`.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace Canon

universe u

variable {k : Type u} [CommRing k]

/-- An algebraic representation of a group functor: a module `V` with, for each commutative algebra
`R`, an action of `G(R)` on `R ⊗ V` by `R`-linear automorphisms, natural in `R`.


-/
structure AlgebraicRep (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) where
  /-- The underlying module. -/
  module : ModuleCat.{u} k
  /-- The action on the extension of scalars to each algebra. -/
  action (R : CommAlgCat.{u} k) : G.obj R →* (R ⊗[k] module ≃ₗ[R] R ⊗[k] module)
  /-- The actions commute with change of algebra. -/
  natural {R S : CommAlgCat.{u} k} (f : R ⟶ S) (g : G.obj R) (x : R ⊗[k] module) :
    f.hom.toLinearMap.rTensor module (action R g x) =
      action S (G.map f g) (f.hom.toLinearMap.rTensor module x)

namespace AlgebraicRep

variable {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- A map of representations: a linear map which commutes with every action.


-/
@[ext]
structure Hom (V W : AlgebraicRep G) where
  /-- The linear map. -/
  hom : V.module →ₗ[k] W.module
  /-- It commutes with the actions. -/
  comm (R : CommAlgCat.{u} k) (g : G.obj R) (x : R ⊗[k] V.module) :
    hom.lTensor R (V.action R g x) = W.action R g (hom.lTensor R x)

/-- Algebraic representations and their maps form a category. -/
instance : Category (AlgebraicRep G) where
  Hom := Hom
  id V := ⟨LinearMap.id, fun R g x ↦ by simp⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun R a x ↦ by
    rw [LinearMap.lTensor_comp_apply, f.comm, g.comm, LinearMap.lTensor_comp_apply]⟩

section Preadditive

variable {U V W : AlgebraicRep G}

@[simp] theorem id_hom (V : AlgebraicRep G) : Hom.hom (𝟙 V) = LinearMap.id := rfl

@[simp] theorem comp_hom (f : U ⟶ V) (g : V ⟶ W) : (f ≫ g).hom = g.hom ∘ₗ f.hom := rfl

@[ext]
theorem hom_ext {f g : V ⟶ W} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

instance : Zero (V ⟶ W) :=
  ⟨⟨0, fun R g x ↦ by simp⟩⟩

instance : Add (V ⟶ W) :=
  ⟨fun f f' ↦ ⟨f.hom + f'.hom, fun R g x ↦ by simp [f.comm, f'.comm]⟩⟩

instance : SMul k (V ⟶ W) :=
  ⟨fun c f ↦ ⟨c • f.hom, fun R g x ↦ by
    simp only [LinearMap.lTensor_smul, LinearMap.smul_apply, f.comm]
    exact ((W.action R g).toLinearMap.map_smul_of_tower c _).symm⟩⟩

instance : Neg (V ⟶ W) :=
  ⟨fun f ↦ ⟨-f.hom, fun R g x ↦ by simp [f.comm]⟩⟩

@[simp] theorem zero_hom : (0 : V ⟶ W).hom = 0 := rfl

@[simp] theorem add_hom (f f' : V ⟶ W) : (f + f').hom = f.hom + f'.hom := rfl

@[simp] theorem neg_hom (f : V ⟶ W) : (-f).hom = -f.hom := rfl

@[simp] theorem smul_hom (c : k) (f : V ⟶ W) : (c • f).hom = c • f.hom := rfl

instance : AddCommGroup (V ⟶ W) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := hom_ext (add_assoc _ _ _)
  zero_add _ := hom_ext (zero_add _)
  add_zero _ := hom_ext (add_zero _)
  neg_add_cancel _ := hom_ext (neg_add_cancel _)
  add_comm _ _ := hom_ext (add_comm _ _)

instance : Module k (V ⟶ W) where
  one_smul _ := hom_ext (one_smul _ _)
  mul_smul _ _ _ := hom_ext (mul_smul _ _ _)
  smul_zero _ := hom_ext (smul_zero _)
  smul_add _ _ _ := hom_ext (smul_add _ _ _)
  add_smul _ _ _ := hom_ext (add_smul _ _ _)
  zero_smul _ := hom_ext (zero_smul _ _)

instance : Preadditive (AlgebraicRep G) where
  add_comp _ _ _ _ _ _ := hom_ext (by simp [LinearMap.comp_add])
  comp_add _ _ _ _ _ _ := hom_ext (by simp [LinearMap.add_comp])

instance : Linear k (AlgebraicRep G) where
  smul_comp _ _ _ _ _ _ := hom_ext (by simp [LinearMap.comp_smul])
  comp_smul _ _ _ _ _ _ := hom_ext (by simp [LinearMap.smul_comp])

end Preadditive

/-- Restriction of representations along a map of group functors. -/
def restrict {H : CommAlgCat.{u} k ⥤ GrpCat.{u}} (α : H ⟶ G) :
    AlgebraicRep G ⥤ AlgebraicRep H where
  obj V :=
    { module := V.module
      action := fun R ↦ (V.action R).comp (α.app R).hom
      natural := fun {R S} f g x ↦ by
        have h : α.app S (H.map f g) = G.map f (α.app R g) :=
          ConcreteCategory.congr_hom (α.naturality f) g
        simpa [h] using V.natural f (α.app R g) x }
  map f := ⟨f.hom, fun R g x ↦ f.comm R (α.app R g) x⟩

instance {H : CommAlgCat.{u} k ⥤ GrpCat.{u}} (α : H ⟶ G) : (restrict α).Additive where

instance {H : CommAlgCat.{u} k ⥤ GrpCat.{u}} (α : H ⟶ G) : (restrict α).Linear k where

end AlgebraicRep

end Canon

end
