/-
Chains modulo the powers of a permutation without finite orbits.
-/
import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Chains modulo a permutation

For a permutation without finite orbits and the map to its orbits, the finite rational chains
killed by that map are the differences of a chain and its image, and that chain is unique.

## Main results

* `TorusTheorem.exists_sub_eq_of_mapDomain_eq_zero`, `TorusTheorem.eq_zero_of_sub_eq_zero`: the
  kernel of the map to the orbits.
-/

open Finsupp

namespace TorusTheorem

variable {S S' : Type*} {π : S → S'} {σ : Equiv.Perm S}

/-- The push forward of chains by a map, as a linear map. -/
noncomputable abbrev push (f : S → S') : (S →₀ ℚ) →ₗ[ℚ] S' →₀ ℚ :=
  Finsupp.lmapDomain ℚ ℚ f

/-- A chain killed by the map to the orbits is the difference of a chain and its image. -/
theorem exists_sub_eq_of_mapDomain_eq_zero
    (hfib : ∀ x y, π x = π y → ∃ n : ℤ, (σ ^ n) x = y) {f : S →₀ ℚ}
    (hf : push π f = 0) : ∃ g : S →₀ ℚ, g - push σ g = f := by
  classical
  let D : (S →₀ ℚ) →ₗ[ℚ] S →₀ ℚ := LinearMap.id - push σ
  suffices h : f ∈ LinearMap.range D by
    obtain ⟨g, hg⟩ := h
    exact ⟨g, hg⟩
  have hstep : ∀ x : S, single x (1 : ℚ) - single (σ x) 1 ∈ LinearMap.range D := fun x =>
    ⟨single x 1, by simp [D]⟩
  have hpow : ∀ (n : ℤ) (x : S), single x (1 : ℚ) - single ((σ ^ n) x) 1 ∈ LinearMap.range D := by
    intro n
    induction n using Int.induction_on with
    | zero => exact fun x => by simp
    | succ n ih =>
      intro x
      have h := Submodule.add_mem _ (hstep x) (ih (σ x))
      rwa [sub_add_sub_cancel, ← Equiv.Perm.mul_apply, ← zpow_add_one] at h
    | pred n ih =>
      intro x
      have h := Submodule.sub_mem _ (ih (σ⁻¹ x)) (hstep (σ⁻¹ x))
      rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, sub_sub_sub_cancel_left,
        ← Equiv.Perm.coe_inv, ← Equiv.Perm.mul_apply, ← zpow_sub_one] at h
      exact h
  cases isEmpty_or_nonempty S with
  | inl hS => rw [Subsingleton.elim f 0]; exact Submodule.zero_mem _
  | inr hS =>
    let R : (S →₀ ℚ) →ₗ[ℚ] S →₀ ℚ :=
      LinearMap.id - (push (Function.invFun π)).comp (push π)
    have hR : ∀ g, R g ∈ LinearMap.range D := fun g => by
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g g' hg hg' => rw [map_add]; exact Submodule.add_mem _ hg hg'
      | single x c =>
        obtain ⟨n, hn⟩ := hfib x (Function.invFun π (π x))
          (Function.invFun_eq ⟨x, rfl⟩).symm
        have h := Submodule.smul_mem _ c (hpow n x)
        rw [hn, smul_sub, smul_single, smul_single, smul_eq_mul, mul_one] at h
        simpa [R] using h
    simpa [R, show Finsupp.mapDomain π f = 0 from hf] using hR f

/-- A chain equal to its image is zero, as the orbits are infinite. -/
theorem eq_zero_of_sub_eq_zero (hfree : ∀ (x : S) (n : ℤ), (σ ^ n) x = x → n = 0) {g : S →₀ ℚ}
    (hg : g - push σ g = 0) : g = 0 := by
  classical
  by_contra hne
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.2 hne
  have hfix : ∀ y, g (σ y) = g y := fun y => by
    conv_lhs => rw [sub_eq_zero.1 hg]
    exact Finsupp.mapDomain_apply σ.injective g y
  have hall : ∀ n : ℕ, (σ ^ (n : ℤ)) x ∈ g.support := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Finsupp.mem_support_iff] at ih ⊢
      rw [zpow_natCast] at ih ⊢
      rwa [pow_succ', Equiv.Perm.mul_apply, hfix]
  have hinj : Function.Injective fun n : ℕ => (σ ^ (n : ℤ)) x := by
    intro n m h
    have h' : (σ ^ ((m : ℤ) - n)) ((σ ^ (n : ℤ)) x) = (σ ^ (n : ℤ)) x := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]
      exact h.symm
    have := hfree _ _ h'
    omega
  exact (Set.infinite_of_injective_forall_mem hinj hall) g.support.finite_toSet

end TorusTheorem
