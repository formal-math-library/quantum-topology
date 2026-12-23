import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.PID

/-!
# Traces on joint eigenspaces

Where polynomials `p`, `q` of two commuting endomorphisms are killed by `X - a`, `X - b` and take
the value one at `a`, `b`, their product projects onto the joint eigenspace of `a` and `b`. So an
endomorphism preserving that space has on it the same trace as its product with this projection.

## Main results

* `LinearMap.trace_mul_aeval_mul_aeval`
-/

open Polynomial

namespace LinearMap

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The trace on a joint eigenspace is that of the product with the two interpolated
projections. -/
theorem trace_mul_aeval_mul_aeval (T₁ T₂ : Module.End k V) {a b : k} {p q : k[X]}
    (hcomm : Commute T₁ T₂) (hp : aeval T₁ ((X - C a) * p) = 0) (hpa : p.eval a = 1)
    (hq : aeval T₂ ((X - C b) * q) = 0) (hqb : q.eval b = 1) (U : Module.End k V)
    (hU : ∀ v ∈ Module.End.eigenspace T₁ a ⊓ Module.End.eigenspace T₂ b,
      U v ∈ Module.End.eigenspace T₁ a ⊓ Module.End.eigenspace T₂ b) :
    LinearMap.trace k V (U * (aeval T₁ p * aeval T₂ q)) = LinearMap.trace k _ (U.restrict hU) := by
  set W := Module.End.eigenspace T₁ a ⊓ Module.End.eigenspace T₂ b
  set E := aeval T₁ p * aeval T₂ q
  have hrange : ∀ v, E v ∈ W := fun v => by
    refine ⟨?_, ?_⟩ <;> rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, ← sub_eq_zero]
    · have h := LinearMap.congr_fun hp (aeval T₂ q v)
      simpa [map_mul, E, sub_smul, Module.algebraMap_end_apply] using h
    · have h := LinearMap.congr_fun hq (aeval T₁ p v)
      have hc : aeval T₁ p * aeval T₂ q = aeval T₂ q * aeval T₁ p := by
        refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute
          (aeval_mem_adjoin_singleton k T₂) fun x hx => ?_
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact (Algebra.commute_of_mem_adjoin_singleton_of_commute
          (aeval_mem_adjoin_singleton k T₁) hcomm.symm).symm
      simpa [map_mul, E, hc, Module.algebraMap_end_apply] using h
  have hfix : ∀ v ∈ W, E v = v := fun v hv => by
    obtain ⟨h₁, h₂⟩ := Submodule.mem_inf.1 hv
    rw [Module.End.mem_eigenspace_iff] at h₁ h₂
    simp only [E, Module.End.mul_apply]
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    rw [Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 h₂, hv0⟩, hqb,
      one_smul, Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 h₁, hv0⟩,
      hpa, one_smul]
  rw [← trace_restrict_eq_of_forall_mem W (U * E) fun v => hU _ (hrange v)]
  refine congrArg _ (LinearMap.ext fun v => Subtype.ext ?_)
  show U (E v) = U v
  rw [hfix v v.2]

end LinearMap
