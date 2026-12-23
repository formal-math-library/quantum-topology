/-
Two functors from representations to equivariant vector spaces of the trivial action.
-/
import Canon.Lemmas.TensorCat.Gauging.RepVectFunctor

/-!
# Representations as equivariant vector spaces

Beside `vectFunctor`, which keeps the action, the monoidal functor `forgetFunctor` sends a
representation to its space with the trivial action; `vectVectors` reads the vectors of a
representation as morphisms out of the unit space.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

universe u

namespace Equivariant

variable (k : Type u) [Field k] (G : Type u) [Group G]

/-- A representation as a vector space on which every element acts as the identity. -/
noncomputable def forgetObj (V : Rep.FinDim k G) :
    Equivariant (GroupAction.trivial G (FGModuleCat k)) where
  obj := FGModuleCat.of k V.obj.V
  u _ := Iso.refl _
  comm _ _ := by ext x; rfl

/-- The functor sending a representation to its space, forgetting the action. -/
noncomputable def forgetFunctor :
    Rep.FinDim k G ⥤ Equivariant (GroupAction.trivial G (FGModuleCat k)) where
  obj := forgetObj k G
  map f := ⟨FGModuleCat.ofHom f.hom.hom.toLinearMap, fun _ => rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The comparison of units is equivariant. -/
theorem forgetUnit_isHom :
    IsHom (𝟙_ (Equivariant (GroupAction.trivial G (FGModuleCat k))))
      (forgetObj k G (𝟙_ (Rep.FinDim k G))) (unitSpaceIso k G).hom   := fun _ => by
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  rfl

/-- The comparison of tensor products is equivariant. -/
theorem forgetTensor_isHom (V W : Rep.FinDim k G) :
    IsHom (forgetObj k G V ⊗ forgetObj k G W) (forgetObj k G (V ⊗ W))
      (tensorSpaceIso k G V W).hom :=
  fun _ => FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- The forgetful functor of representations is monoidal. -/
noncomputable instance forgetFunctor_monoidal : (forgetFunctor k G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoMk (unitSpaceIso k G) (forgetUnit_isHom k G)
      μIso := fun V W => isoMk (tensorSpaceIso k G V W) (forgetTensor_isHom k G V W)
      μIso_hom_natural_left := fun _ _ => Equivariant.hom_ext (FGModuleCat.hom_ext
        (TensorProduct.ext' fun _ _ => rfl))
      μIso_hom_natural_right := fun _ _ => Equivariant.hom_ext (FGModuleCat.hom_ext
        (TensorProduct.ext' fun _ _ => rfl))
      associativity := fun _ _ _ => Equivariant.hom_ext (FGModuleCat.hom_ext
        (TensorProduct.ext_threefold fun _ _ _ => rfl))
      left_unitality := fun _ => Equivariant.hom_ext (FGModuleCat.hom_ext
        (TensorProduct.ext' fun _ _ => rfl))
      right_unitality := fun _ => Equivariant.hom_ext (FGModuleCat.hom_ext
        (TensorProduct.ext' fun _ _ => rfl)) }

/-- The vectors of a representation as morphisms out of the unit space. -/
noncomputable def vectVectors (V : Rep.FinDim k G) :
    V.obj.V →ₗ[k] (𝟙_ (FGModuleCat k) ⟶ FGModuleCat.of k V.obj.V) where
  toFun x := FGModuleCat.ofHom (LinearMap.toSpanSingleton k V.obj.V x)
  map_add' x y := FGModuleCat.hom_ext (LinearMap.ext_ring (by
    change (1 : k) • (x + y) = (1 : k) • x + (1 : k) • y
    rw [smul_add]))
  map_smul' a x := FGModuleCat.hom_ext (LinearMap.ext_ring (by
    change (1 : k) • a • x = a • (1 : k) • x
    rw [one_smul, one_smul]))

end Equivariant

end TensorCat
