import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-!
# Injective maps of finite index between lattices

An injective map of lattices has finite index if and only if the ranks are equal. So its transpose
is injective of finite index, too.

## Main results

* `MainEquivalence.finite_quotient_range_iff`: the criterion by ranks.
* `MainEquivalence.injective_dualMap`, `MainEquivalence.finite_quotient_range_dualMap`: transposes.
-/

open Module

namespace MainEquivalence

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] {f : M →+ N}

/-- An injective map to a lattice has finite index if and only if the ranks are equal. -/
theorem finite_quotient_range_iff [Free ℤ N] [Module.Finite ℤ N] (hf : Function.Injective f) :
    Finite (N ⧸ f.range) ↔ finrank ℤ M = finrank ℤ N :=
  (Submodule.finiteQuotient_iff (LinearMap.range f.toIntLinearMap)).trans <| by
    rw [LinearMap.finrank_range_of_inj hf]

/-- The transpose of a map of finite index is injective. -/
theorem injective_dualMap [Finite (N ⧸ f.range)] :
    Function.Injective f.toIntLinearMap.dualMap := fun l m h => LinearMap.ext fun x => by
  obtain ⟨y, hy⟩ := f.range.nsmul_index_mem x
  have h := DFunLike.congr_fun h y
  have key (l : Dual ℤ N) : f.toIntLinearMap.dualMap l y = f.range.index * l x := by
    rw [LinearMap.dualMap_apply, AddMonoidHom.coe_toIntLinearMap, hy, map_nsmul, nsmul_eq_mul]
  rw [key, key] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 AddSubgroup.index_ne_zero_of_finite) h

/-- The transpose of an injective map of finite index has finite index. -/
theorem finite_quotient_range_dualMap [Free ℤ M] [Module.Finite ℤ M] [Free ℤ N]
    [Module.Finite ℤ N] (hf : Function.Injective f) [h : Finite (N ⧸ f.range)] :
    Finite (Dual ℤ M ⧸ f.toIntLinearMap.dualMap.toAddMonoidHom.range) := by
  refine (finite_quotient_range_iff injective_dualMap).2 ?_
  rw [finrank_linearMap, finrank_linearMap, (finite_quotient_range_iff hf).1 h]

end MainEquivalence
