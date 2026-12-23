/-
The duals of a module endofunctor of a finite semisimple module category, as data: its
adjoints.
-/
import Canon.Lemmas.TensorCat.ModuleEndRigid
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The rigid structure of the dual category, with adjoints as duals

Let a rigid monoidal category `C` act on a finite semisimple `k`-linear abelian category `M`.
The functor under a module endofunctor `F` of `M` is a left and a right adjoint. This file
takes Mathlib's adjoints of it, `F.toFunctor.leftAdjoint` and `F.toFunctor.rightAdjoint`, with
the module structures that the adjunctions give them, as the duals of `F` in the dual category:

* `TensorCat.ModuleEnd.hasRightDualOfIsSemisimple`: the left adjoint is a right dual of `F`,
  with the unit `𝟭 ⟶ F ∘ L` as coevaluation and the counit `L ∘ F ⟶ 𝟭` as evaluation;
* `TensorCat.ModuleEnd.hasLeftDualOfIsSemisimple`: the right adjoint is a left dual of `F`,
  with the unit `𝟭 ⟶ G ∘ F` as coevaluation and the counit `F ∘ G ⟶ 𝟭` as evaluation;
* `TensorCat.ModuleEnd.rigidCategoryOfIsSemisimple`: the rigid structure these duals make.

The module structures of the adjoints are determined by the adjunction:

* `TensorCat.eq_δₗ_of_unit`: the module structure of a left adjoint is the only one with which
  the unit commutes;
* `TensorCat.eq_μₗ_of_counit`: the inverse module structure of a right adjoint is the only one
  with which the counit commutes.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe v₁ u₁ v u

section Unique

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u} [Category.{v} M]
  [MonoidalLeftAction C M] {L F : M ⥤ M} [L.LeftLinear C] [F.LeftLinear C] (adj : L ⊣ F)

/-- The module structure of a left adjoint `L` of a module functor `F` is determined by the
unit `u` of the adjunction: if `u` commutes with the module structures of the identity functor
and of `L ⋙ F`, then any morphism `d : L (c ⊙ₗ m) ⟶ c ⊙ₗ L m` with which `u` commutes in the
same way is the module structure of `L`. -/
theorem eq_δₗ_of_unit (u : 𝟭 M ⟶ L ⋙ F) (hu : u = adj.unit) (c : C) (m : M)
    (h : c ⊴ₗ u.app m = u.app (c ⊙ₗ m) ≫ F.map (δₗ L c m) ≫ δₗ F c (L.obj m))
    (d : L.obj (c ⊙ₗ m) ⟶ c ⊙ₗ L.obj m)
    (hd : c ⊴ₗ u.app m = u.app (c ⊙ₗ m) ≫ F.map d ≫ δₗ F c (L.obj m)) : d = δₗ L c m := by
  subst hu
  have key : ∀ g : L.obj (c ⊙ₗ m) ⟶ c ⊙ₗ L.obj m,
      c ⊴ₗ adj.unit.app m = adj.unit.app (c ⊙ₗ m) ≫ F.map g ≫ δₗ F c (L.obj m) →
        adj.unit.app (c ⊙ₗ m) ≫ F.map g = c ⊴ₗ adj.unit.app m ≫ μₗ F c (L.obj m) := by
    intro g hg
    rw [hg, Category.assoc, Category.assoc, δₗ_comp_μₗ, Category.comp_id]
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_unit, adj.homEquiv_unit]
  exact (key d hd).trans (key _ h).symm

/-- The module structure of a right adjoint `F` of a module functor `L` is determined by the
counit `e` of the adjunction: if `e` commutes with the module structures of `F ⋙ L` and of the
identity functor, then any morphism `d : c ⊙ₗ F m ⟶ F (c ⊙ₗ m)` with
`L d ≫ e = δₗ L ≫ c ⊴ₗ e` is the inverse module structure of `F`. -/
theorem eq_μₗ_of_counit (e : F ⋙ L ⟶ 𝟭 M) (he : e = adj.counit) (c : C) (m : M)
    (h : L.map (δₗ F c m) ≫ δₗ L c (F.obj m) ≫ c ⊴ₗ e.app m = e.app (c ⊙ₗ m))
    (d : c ⊙ₗ F.obj m ⟶ F.obj (c ⊙ₗ m))
    (hd : L.map d ≫ e.app (c ⊙ₗ m) = δₗ L c (F.obj m) ≫ c ⊴ₗ e.app m) : d = μₗ F c m := by
  subst he
  apply (adj.homEquiv _ _).symm.injective
  rw [adj.homEquiv_counit, adj.homEquiv_counit, hd, ← h, ← L.map_comp_assoc, μₗ_comp_δₗ,
    L.map_id, Category.id_comp]

end Unique

namespace ModuleEnd

variable {k : Type v} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [IsFiniteAbelian k M] [IsSemisimple M]

/-- The functor under a module endofunctor of a finite semisimple linear abelian category has
a left adjoint. -/
theorem isRightAdjoint_toFunctor (F : ModuleEnd k C M) : F.toFunctor.IsRightAdjoint := by
  obtain ⟨L, ⟨adj⟩, -⟩ := IsFiniteAbelian.exists_leftAdjoint_of_isSemisimple (k := k)
    (F := F.toFunctor) ⟨F.additive, F.linear, F.preservesFiniteColimits⟩
  exact adj.isRightAdjoint

/-- The functor under a module endofunctor of a finite semisimple linear abelian category has
a right adjoint. -/
theorem isLeftAdjoint_toFunctor (F : ModuleEnd k C M) : F.toFunctor.IsLeftAdjoint := by
  obtain ⟨G, ⟨adj⟩, -⟩ := IsFiniteAbelian.exists_rightAdjoint_of_isSemisimple (k := k)
    (F := F.toFunctor) ⟨F.additive, F.linear, F.preservesFiniteColimits⟩
  exact adj.isLeftAdjoint

/-- Every right adjoint of the functor under a module endofunctor of a finite semisimple
linear abelian category is right exact. -/
theorem preservesFiniteColimits_of_adjunction (F : ModuleEnd k C M) {G : M ⥤ M}
    (adj : F.toFunctor ⊣ G) : PreservesFiniteColimits G := by
  obtain ⟨G', ⟨adj'⟩, -, -, hG'⟩ := IsFiniteAbelian.exists_rightAdjoint_of_isSemisimple (k := k)
    (F := F.toFunctor) ⟨F.additive, F.linear, F.preservesFiniteColimits⟩
  have := hG'
  exact preservesFiniteColimits_of_natIso (adj'.rightAdjointUniq adj)

variable [RigidCategory C]

/-- The left adjoint of the functor under a module endofunctor `F` of a finite semisimple
module category over a rigid category, with the module structure that the adjunction gives it,
as a right dual of `F` in the dual category: the coevaluation `𝟙 ⟶ F ⊗ L` is the unit of the
adjunction and the evaluation `L ⊗ F ⟶ 𝟙` is its counit. -/
@[instance_reducible]
noncomputable def hasRightDualOfIsSemisimple (F : ModuleEnd k C M) : HasRightDual F :=
  haveI := isRightAdjoint_toFunctor F
  { rightDual := F.leftAdjoint (Adjunction.ofIsRightAdjoint F.toFunctor)
    exact := F.exactPairingLeftAdjoint (Adjunction.ofIsRightAdjoint F.toFunctor) }

/-- The right adjoint of the functor under a module endofunctor `F` of a finite semisimple
module category over a rigid category, with the module structure that the adjunction gives it,
as a left dual of `F` in the dual category: the coevaluation `𝟙 ⟶ G ⊗ F` is the unit of the
adjunction and the evaluation `F ⊗ G ⟶ 𝟙` is its counit. -/
@[instance_reducible]
noncomputable def hasLeftDualOfIsSemisimple (F : ModuleEnd k C M) : HasLeftDual F :=
  haveI := isLeftAdjoint_toFunctor F
  haveI := preservesFiniteColimits_of_adjunction F (Adjunction.ofIsLeftAdjoint F.toFunctor)
  { leftDual := F.rightAdjoint (Adjunction.ofIsLeftAdjoint F.toFunctor)
    exact := F.exactPairingRightAdjoint (Adjunction.ofIsLeftAdjoint F.toFunctor) }

variable (k C M) in
/-- The rigid structure of the dual category of a finite semisimple module category over a
rigid category: the duals of a module endofunctor are its adjoints. -/
@[instance_reducible]
noncomputable def rigidCategoryOfIsSemisimple : RigidCategory (ModuleEnd k C M) where
  rightDual := hasRightDualOfIsSemisimple
  leftDual := hasLeftDualOfIsSemisimple

end ModuleEnd

end TensorCat
