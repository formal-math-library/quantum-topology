/-
The real weights of the root datum of `SL₂`.
-/
import Canon.Lemmas.RootSystem.SlTwoDatum
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Real weights of `SL₂`

For the root datum `RootDatumSl2.sl2`, with weight lattice `ℤ` and base `{α}`, the only positive
root is `α`, and every point of `ℝ ⊗ ℤ` is `r ⊗ 1` for a unique real number `r`.
-/

namespace RootDatumSl2

open scoped TensorProduct

open RootPairing

/-- For the base `{α}` of `sl2` the only positive root is `α`. -/
theorem sl2Base_isPos_iff (u : ℤˣ) : sl2Base.IsPos u ↔ u = 1 := by
  rcases units_int_cases u with rfl | rfl
  · exact ⟨fun _ => rfl, fun _ => sl2Base.isPos_of_mem_support (by simp [sl2Base])⟩
  · refine ⟨fun h => ?_, fun h => absurd h (by decide)⟩
    rw [Base.isPos_iff, sl2Base_height_neg_one] at h
    exact absurd h (by decide)

/-- The set of positive roots of `sl2` is `{α}`. -/
theorem filter_isPos_sl2Base [DecidablePred sl2Base.IsPos] :
    Finset.univ.filter sl2Base.IsPos = {1} := by
  ext u
  rw [Finset.mem_filter, Finset.mem_singleton, sl2Base_isPos_iff]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The root `α` of `sl2` is `2`. -/
theorem sl2_root_one : sl2.root 1 = 2 := by
  simp [sl2]

/-- Every point of `ℝ ⊗ ℤ` is `r ⊗ 1` for a real number `r`. -/
theorem exists_eq_tmul_one (x : ℝ ⊗[ℤ] ℤ) : ∃ r : ℝ, x = r ⊗ₜ[ℤ] (1 : ℤ) :=
  ⟨TensorProduct.rid ℤ ℝ x, by
    rw [← TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply]⟩

/-- The map `r ↦ r ⊗ 1` from `ℝ` to `ℝ ⊗ ℤ` is injective. -/
theorem tmul_one_injective : Function.Injective fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ) := by
  intro r s h
  have h1 := congrArg (TensorProduct.rid ℤ ℝ) h
  simpa using h1

end RootDatumSl2
