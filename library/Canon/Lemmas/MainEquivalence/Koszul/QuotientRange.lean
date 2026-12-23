import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Quotients by the ranges of powers

For an endomorphism `g` of `M` with `ker g ^ n ≤ g M`, as for injective ones, the quotient of `M`
by `g ^ (n + 1) M` is an extension of that by `g ^ n M` by that by `g M`.
-/

namespace Module.End

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The quotient by `g ^ (n + 1) M` is an extension of those by `g ^ n M` and by `g M`. -/
theorem exists_exact_quotient_range_pow (g : Module.End R M) {n : ℕ}
    (h : LinearMap.ker (g ^ n) ≤ LinearMap.range g) :
    ∃ (a : M ⧸ LinearMap.range g →ₗ[R] M ⧸ LinearMap.range (g ^ (n + 1)))
      (b : M ⧸ LinearMap.range (g ^ (n + 1)) →ₗ[R] M ⧸ LinearMap.range (g ^ n)),
      Function.Injective a ∧ Function.Surjective b ∧ Function.Exact a b := by
  have hle : LinearMap.range (g ^ (n + 1)) ≤ LinearMap.range (g ^ n) := by
    rw [pow_succ]
    exact LinearMap.range_comp_le_range _ _
  have hg : LinearMap.range g ≤ (LinearMap.range (g ^ (n + 1))).comap (g ^ n) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨y, by rw [pow_succ, mul_apply]⟩
  refine ⟨Submodule.mapQ _ _ (g ^ n) hg, Submodule.factor hle, ?_, Submodule.factor_surjective hle,
    fun x => ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 hx)
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have := h (LinearMap.mem_ker.2
      (show (g ^ n) (x - g y) = 0 by rw [map_sub, ← hy, pow_succ, mul_apply, sub_self]))
    simpa using add_mem this (LinearMap.mem_range_self g y)
  · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
      exact ⟨Submodule.Quotient.mk y, congrArg Submodule.Quotient.mk hy⟩
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [← hy]
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨y, rfl⟩

end Module.End
