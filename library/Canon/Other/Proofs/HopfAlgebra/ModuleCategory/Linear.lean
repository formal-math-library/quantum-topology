import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Hom
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Linear structure on finite-dimensional modules

Morphisms of modules form vector spaces over `k`, and forgetting the action is linear.
-/

open CategoryTheory

namespace Canon.FinDimModule

noncomputable section

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]

variable (k H) in
/-- The functor that forgets the action. -/
@[simps]
def forget : FinDimModule k H ⥤ FGModuleCat.{u} k where
  obj X := X.toFGModuleCat
  map f := f.hom

instance : (forget k H).Faithful where
  map_injective w := hom_ext w

variable {X Y : FinDimModule k H}

variable (X Y) in
/-- A morphism is a map that is linear over `H`, with the vector space structure of such maps. -/
def homEquiv : (X ⟶ Y) ≃ (X →ₗ[H] Y) where
  toFun f := ⟨f.hom.hom.hom.toAddHom, comm_apply f⟩
  invFun g := ⟨FGModuleCat.ofHom (g.restrictScalars k), fun h => LinearMap.ext (g.map_smul h)⟩

instance : AddCommGroup (X ⟶ Y) :=
  (homEquiv X Y).addCommGroup

instance : Module k (X ⟶ Y) :=
  (homEquiv X Y).module k

@[simp] lemma add_hom (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := rfl

@[simp] lemma smul_hom (c : k) (f : X ⟶ Y) : (c • f).hom = c • f.hom := rfl

/-- Morphisms of modules are added pointwise. -/
instance preadditive : Preadditive (FinDimModule k H) where
  add_comp _ _ _ _ _ _ := hom_ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := hom_ext rfl

/-- Morphisms of modules form vector spaces over `k`, the underlying linear maps with the pointwise
operations. -/
instance linear : Linear k (FinDimModule k H) where
  smul_comp _ _ _ _ _ _ := hom_ext (by simp)
  comp_smul _ _ _ _ _ _ := hom_ext rfl

instance : (forget k H).Additive where

instance : (forget k H).Linear k where

end

end Canon.FinDimModule
