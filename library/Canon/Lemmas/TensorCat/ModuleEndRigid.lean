/-
The dual category of a finite semisimple module category over a rigid category is rigid.
-/
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain
import Canon.Lemmas.TensorCat.ModuleEndDuals

/-!
# The dual category of a finite semisimple module category is rigid

Let a rigid monoidal category `C` act on a finite semisimple `k`-linear abelian category `M`.
A right exact linear endofunctor of `M` has a right exact linear right adjoint and a left
adjoint. For a module endofunctor these adjoints are module endofunctors, paired with it by
the unit and the counit of the adjunction. Hence every object of the dual category has a left
and a right dual: `TensorCat.ModuleEnd.nonempty_rigidCategory_of_isSemisimple`.
-/

namespace TensorCat.ModuleEnd

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe v₁ u₁ v u

/-- The dual category of a finite semisimple linear abelian category `M` with an action of a
rigid monoidal category is rigid: the duals of a module endofunctor are its adjoints. -/
theorem nonempty_rigidCategory_of_isSemisimple (k : Type v) [Field k] (C : Type u₁)
    [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C] (M : Type u) [Category.{v} M]
    [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [IsFiniteAbelian k M]
    [IsSemisimple M] : Nonempty (RigidCategory (ModuleEnd k C M)) := by
  have hl : ∀ F : ModuleEnd k C M, Nonempty (HasLeftDual F) := fun F => by
    obtain ⟨G, ⟨adj⟩, -, -, hG⟩ := IsFiniteAbelian.exists_rightAdjoint_of_isSemisimple (k := k)
      (F := F.toFunctor) ⟨F.additive, F.linear, F.preservesFiniteColimits⟩
    exact ⟨{ leftDual := F.rightAdjoint adj, exact := F.exactPairingRightAdjoint adj }⟩
  have hr : ∀ F : ModuleEnd k C M, Nonempty (HasRightDual F) := fun F => by
    obtain ⟨L, ⟨adj⟩, -⟩ := IsFiniteAbelian.exists_leftAdjoint_of_isSemisimple (k := k)
      (F := F.toFunctor) ⟨F.additive, F.linear, F.preservesFiniteColimits⟩
    exact ⟨{ rightDual := F.leftAdjoint adj, exact := F.exactPairingLeftAdjoint adj }⟩
  exact ⟨{ rightDual := fun F => (hr F).some, leftDual := fun F => (hl F).some }⟩

end TensorCat.ModuleEnd
