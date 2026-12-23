import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Unipotent exchanges of subspaces

An operator that exchanges two subspaces and is unipotent on their vectors shows that both agree.

## Main results

* `SatakeTheory.MainEquivalence.mem_of_exchange`: vectors of one subspace lie in the other.
-/

namespace SatakeTheory.MainEquivalence

/-- If an operator exchanges two subspaces, then a vector of one on which it is unipotent lies in
the other. -/
theorem mem_of_exchange {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    {U : Module.End K V} {S T : Submodule K V} (hS : ∀ x ∈ S, U x ∈ T) (hT : ∀ x ∈ T, U x ∈ S)
    {x : V} (hx : x ∈ S) {n : ℕ} (h : ((U - 1) ^ n) x = 0) : x ∈ T := by
  induction n generalizing x with
  | zero => exact (show x = 0 from h) ▸ T.zero_mem
  | succ n ih =>
    have hy : U (U x) - x ∈ S ⊓ T := by
      have hy := S.sub_mem (hT _ (hS x hx)) hx
      refine ⟨hy, ih hy ?_⟩
      have : (U - 1) ^ n * (U * U - 1) = (U + 1) * (U - 1) ^ (n + 1) := by
        have hc : Commute (U - 1) (U + 1) := by
          rw [commute_iff_eq]
          noncomm_ring
        rw [pow_succ, ← mul_assoc, ← (hc.pow_left n).eq, mul_assoc]
        congr 1
        noncomm_ring
      simpa [h] using LinearMap.congr_fun this x
    have key (m : ℕ) : ((U - 1) ^ (m + 1)) x - (-2 : K) ^ m • (U x - x) ∈ S ⊓ T := by
      induction m with
      | zero => simp
      | succ m hm =>
        have h₁ : (U - 1) (((U - 1) ^ (m + 1)) x - (-2 : K) ^ m • (U x - x)) ∈ S ⊓ T :=
          (S ⊓ T).sub_mem ⟨hT _ hm.2, hS _ hm.1⟩ hm
        have h₂ := (S ⊓ T).add_mem h₁ ((S ⊓ T).smul_mem ((-2 : K) ^ m) hy)
        convert h₂ using 1
        rw [pow_succ', Module.End.mul_apply, map_sub, map_smul]
        simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]
        module
    have h₁ := key n
    rw [h, zero_sub, neg_mem_iff, Submodule.smul_mem_iff _ (pow_ne_zero n (by simp))] at h₁
    simpa using T.sub_mem (hS x hx) h₁.2

end SatakeTheory.MainEquivalence
