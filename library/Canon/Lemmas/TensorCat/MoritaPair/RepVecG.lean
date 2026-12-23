/-
Representations and graded vector spaces of a finite group are categorically Morita equivalent.
-/
import Canon.Lemmas.TensorCat.FiberDual
import Canon.Lemmas.TensorCat.GroupTheoretical.LagrangianRecognition
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.GroupTheoretical.ModuleEndFusion
import Canon.TensorCat.OppositeDualCategory

/-!
# The Morita pair `Rep G`, `Vec_G`

For a finite group `G` and a field `k` of characteristic zero, vector
spaces with the fibre action form an indecomposable finite semisimple module category over the
representations of `G`, with opposite dual `Vec_G` (EGNO, Example 7.12.19).

* `TensorCat.exists_indecomposable_oppositeDual_fdRep`: the indecomposable module category.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory groupCohomology

universe u

variable (k : Type u) [Field k] [CharZero k] (G : Type u) [Group G] [Finite G]

/-- Representations of a finite group have an indecomposable finite semisimple module category
whose dual with opposite composition is the category of graded vector spaces. -/
theorem exists_indecomposable_oppositeDual_fdRep :
    ∃ (M : Type (u + 1)) (_ : Category.{u} M) (_ : Preadditive M) (_ : Linear k M)
      (_ : MonoidalLeftAction (FDRep k G) M) (_ : IsModuleCategory k (FDRep k G) M),
      IsFiniteAbelian k M ∧ IsSemisimple M ∧
        IsIndecomposableModuleCategory (FDRep k G) M ∧
        IsTensorEquivalent k (VecG k (1 : mulCocycles₃ G kˣ))
          (oppositeDualCat k (FDRep k G) M) := by
  have hne : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  have hFR : IsFusion k (FDRep k G) := fdRep_isFusion k G
  let _ := fiberAction (FGModuleCat.{u} k) G
  have hM : IsExactModuleCategory k (FDRep k G) (FGModuleCat.{u} k) :=
    isExactModuleCategory_fiber k G
  have hss : IsSemisimple (FGModuleCat.{u} k) := fgModuleCat_isSemisimple
  have hVec : IsFusion k (VecG k (1 : mulCocycles₃ G kˣ)) := VecG.isFusion
  have hE := isTensorEquivalent_vecG_mop_moduleEnd_fdRep k G
  have hD : IsFusion k (ModuleEnd k (FDRep k G) (FGModuleCat.{u} k)) :=
    by
    have := hE.isFusion
    exact GroupTheoretical.isFusion_moduleEnd_of_mop
  exact ⟨FGModuleCat k, inferInstance, inferInstance, inferInstance, inferInstance,
    hM.toIsModuleCategory, fgModuleCat_isFiniteAbelian, hss,
    GroupTheoretical.isIndecomposableModuleCategory_of_isFusion hD, hE⟩

end TensorCat
