/-
The inverse of an invertible bimodule category is its opposite category.
-/
import Canon.Lemmas.FurtherTheory.InvertibleExact
import Canon.Lemmas.TensorCat.Dual.DualPairingAdjunction
import Canon.Lemmas.TensorCat.Dual.SemisimpleAdjoint
import Canon.Lemmas.TensorCat.HomotopyTwoCategory.Adjunction
import Canon.TensorCat.BimoduleEquivalent
import Mathlib.CategoryTheory.Bicategory.End

/-!
# The inverse of an invertible bimodule category

Let `M` be a bimodule category over a semisimple finite tensor category `C`, for instance a fusion
category, and let `Mᵒᵖ` be the opposite category, on which `C` acts from both sides through duals.

* `TensorCat.FinBimodCat.isEquivalent_dualOp`: an inverse of `M` is equivalent to `Mᵒᵖ`.
* `TensorCat.FinBimodCat.isInvertible_iff_dualOp`: `M` is invertible exactly when `M ⊠_C Mᵒᵖ ≃ C`
  and `Mᵒᵖ ⊠_C M ≃ C`.
-/

noncomputable section

namespace CategoryTheory

open MonoidalCategory

universe v u

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- A left dual of an invertible object is its inverse. -/
theorem nonempty_leftDual_iso_of_inverse {X Y Z : D} [ExactPairing X Y] (e : Y ⊗ Z ≅ 𝟙_ D)
    (e' : Z ⊗ Y ≅ 𝟙_ D) : Nonempty (X ≅ Z) := by
  let E : D ≌ D := Equivalence.mk (tensorLeft Y) (tensorLeft Z)
    ((leftUnitorNatIso D).symm ≪≫ (tensoringLeft D).mapIso e'.symm ≪≫ tensorLeftTensor Z Y)
    ((tensorLeftTensor Y Z).symm ≪≫ (tensoringLeft D).mapIso e ≪≫ leftUnitorNatIso D)
  exact ⟨(ρ_ X).symm ≪≫ ((tensorLeftAdjunction X Y).rightAdjointUniq E.toAdjunction).app (𝟙_ D) ≪≫
    ρ_ Z⟩

end CategoryTheory

namespace TensorCat.FinBimodCat

open CategoryTheory MonoidalCategory

open HomotopyTwoCategory (hom nonempty_composite_iff)

universe u

variable {k : Type u} [Field k] {C : FinTensorCat.{u, u, u + 1} k} [IsSemisimple C.carrier]

/-- In the 2-category of bimodule categories and classes of bimodule functors the opposite category
of an invertible bimodule category is isomorphic to its inverse. -/
theorem nonempty_dualOp_iso {M N : FinBimodCat k C C} (c : Composite M N (regular C))
    (c' : Composite N M (regular C)) : Nonempty (hom M.dualOp ≅ hom N) := by
  have := FurtherTheory.isExactModuleCategory_of_isInvertible (M := M) ⟨N, ⟨c⟩, ⟨c'⟩⟩
  obtain ⟨D⟩ := M.nonempty_dualPairing_dualOp fun P m hP =>
    IsExactModuleCategory.projective_actionObj (k := k) P m hP
  obtain ⟨GF, ⟨cGF⟩⟩ := exists_composite M.dualOp M
  obtain ⟨FG, ⟨cFG⟩⟩ := exists_composite M M.dualOp
  obtain ⟨adj, -, -⟩ := D.exists_adjunction cGF cFG
  obtain ⟨adj⟩ := HomotopyTwoCategory.nonempty_adjunction_iff.1 ⟨adj⟩
  have : ExactPairing (hom M.dualOp) (hom M) := ⟨adj.unit, adj.counit,
    (Bicategory.rightZigzag_eq _ _).symm.trans adj.right_triangle,
    (Bicategory.leftZigzag_eq _ _).symm.trans adj.left_triangle⟩
  obtain ⟨e⟩ := nonempty_composite_iff.1 ⟨c⟩
  obtain ⟨e'⟩ := nonempty_composite_iff.1 ⟨c'⟩
  exact nonempty_leftDual_iso_of_inverse (Y := hom M) e e'

/-- An inverse of a bimodule category is equivalent to its opposite category. -/
theorem isEquivalent_dualOp {M N : FinBimodCat k C C} (c : Composite M N (regular C))
    (c' : Composite N M (regular C)) : M.dualOp.IsEquivalent N :=
  let ⟨i⟩ := nonempty_dualOp_iso c c'
  HomotopyTwoCategory.exists_isEquivalence i

/-- **A bimodule category `M` is invertible exactly when `M ⊠_C Mᵒᵖ ≃ C` and `Mᵒᵖ ⊠_C M ≃ C`**, as
bimodule categories, over a semisimple finite tensor category `C`. -/
theorem isInvertible_iff_dualOp (M : FinBimodCat k C C) : M.IsInvertible ↔
    Nonempty (Composite M M.dualOp (regular C)) ∧
      Nonempty (Composite M.dualOp M (regular C)) := by
  refine ⟨fun ⟨N, ⟨c⟩, ⟨c'⟩⟩ => ?_, fun h => ⟨M.dualOp, h⟩⟩
  obtain ⟨i⟩ := nonempty_dualOp_iso c c'
  obtain ⟨e⟩ := nonempty_composite_iff.1 ⟨c⟩
  obtain ⟨e'⟩ := nonempty_composite_iff.1 ⟨c'⟩
  exact ⟨nonempty_composite_iff.2 ⟨whiskerLeftIso _ i ≪≫ e⟩,
    nonempty_composite_iff.2 ⟨whiskerRightIso i _ ≪≫ e'⟩⟩

end TensorCat.FinBimodCat
