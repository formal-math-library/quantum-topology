/-
The natural module of the Lie algebra of `SL₂`.
-/
import Canon.Lemmas.Published5.GroupRootDatum.SlTwo
import Canon.Published5.GroupRootDatum
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.Weights.Basic

/-!
# The natural module of `SL₂`

The root datum of the group `SL₂` of matrices, and the weights of its natural module.
-/

namespace Published5.GroupRootDatum

open LinearAlgebraicGroup QuantumGroup ReductiveDatum.lieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The root datum of `SL₂`**: the weights are the multiples of the first diagonal entry, the
root is twice that weight, and in the trace form the weight `1` has square length `1 / 2`. -/
theorem isRootDatumOf_slTwo : IsRootDatumOf slTwo slTwoTorus slTwoForm ReductiveDatum.sl2
    slTwoWeight slTwoHom halfMul where
  range_weight := range_slTwoWeight
  bijective := bijective_slTwoHom
  apply_h μ := by
    refine ⟨slTwoCoroot (μ 1), Subtype.ext ?_, fun x => ?_⟩
    · rw [coe_slTwoHom, sl2Rep_h, coe_slTwoCoroot]
    · rw [slTwoWeight_apply, slTwoEntry_apply, coe_slTwoCoroot,
        show μ x = x * μ 1 by rw [← smul_eq_mul, ← map_zsmul, smul_eq_mul, mul_one]]
      simp
  form_apply x y := by rw [halfMul_apply, dualForm_slTwoWeight]

/-- An element of the Lie algebra of the torus of `SL₂` on the natural module. -/
theorem torus_lie_natural (H : lieSubalgebra slTwo slTwoTorus) (x y : ℂ) :
    ⁅(H : lieAlgebra slTwo), ![x, y]⁆ = ![slTwoEntry 0 H * x, -(slTwoEntry 0 H * y)] := by
  rw [eq_slTwoCoroot H]
  change !![_, 0; 0, _].mulVec ![x, y] = _
  ext i
  fin_cases i <;> simp [slTwoEntry_apply, coe_slTwoCoroot, Matrix.vecHead, Matrix.vecTail, mul_comm]

/-- The Chevalley generator `e` of `SL₂` on the natural module. -/
theorem e_lie_natural (x y : ℂ) :
    ⁅slTwoHom (e ReductiveDatum.sl2 ℂ 0), ![x, y]⁆ = ![y, 0] := by
  change (sl2Rep ℂ (e ReductiveDatum.sl2 ℂ 0)).mulVec ![x, y] = _
  rw [sl2Rep_e]
  ext i
  fin_cases i <;> simp

/-- The Chevalley generator `f` of `SL₂` on the natural module. -/
theorem f_lie_natural (x y : ℂ) :
    ⁅slTwoHom (f ReductiveDatum.sl2 ℂ 0), ![x, y]⁆ = ![0, x] := by
  change (sl2Rep ℂ (f ReductiveDatum.sl2 ℂ 0)).mulVec ![x, y] = _
  rw [sl2Rep_f]
  ext i
  fin_cases i <;> simp

/-- The natural module of `SL₂` is spanned by vectors of the weights `1` and `-1`. -/
theorem iSup_weightSpace_natural :
    ⨆ l ∈ characterLattice slTwo slTwoTorus, LieModule.weightSpace (Fin 2 → ℂ) l = ⊤ := by
  have hl : ∀ m, slTwoWeight m ∈ characterLattice slTwo slTwoTorus := fun m =>
    range_slTwoWeight ▸ ⟨m, rfl⟩
  refine eq_top_iff.2 fun v _ => ?_
  rw [show v = ![v 0, 0] + ![0, v 1] by ext i; fin_cases i <;> simp]
  refine add_mem ?_ ?_
  · refine (le_iSup₂ (f := fun l (_ : l ∈ characterLattice slTwo slTwoTorus) =>
      LieModule.weightSpace (Fin 2 → ℂ) l) (slTwoWeight 1) (hl 1))
        ((LieModule.mem_weightSpace _ _).2 fun H => (torus_lie_natural H _ _).trans ?_)
    ext i
    fin_cases i <;> simp [slTwoWeight_apply]
  · refine (le_iSup₂ (f := fun l (_ : l ∈ characterLattice slTwo slTwoTorus) =>
      LieModule.weightSpace (Fin 2 → ℂ) l) (slTwoWeight (-1)) (hl (-1)))
        ((LieModule.mem_weightSpace _ _).2 fun H => (torus_lie_natural H _ _).trans ?_)
    ext i
    fin_cases i <;> simp [slTwoWeight_apply]

/-- The natural module of `SL₂` is locally finite-dimensional. -/
theorem exists_finite_natural (v : Fin 2 → ℂ) :
    ∃ N : LieSubmodule ℂ (lieAlgebra slTwo) (Fin 2 → ℂ), v ∈ N ∧ Module.Finite ℂ N :=
  ⟨⊤, LieSubmodule.mem_top v, (inferInstance : Module.Finite ℂ (⊤ : Submodule ℂ (Fin 2 → ℂ)))⟩

end Published5.GroupRootDatum
