/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Vanishing
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Maps from noetherian modules to injective modules

Let `J` be an injective module.

* Let `z` be an endomorphism of a noetherian module `M`, and consider the maps `M → J` that vanish
  on a given set. If they are stable under composition with `z`, then composition with `z` is onto
  on them up to elements killed by a power of it.
* Over a noetherian commutative ring, linear forms on a finitely generated module `N` separate the
  elements of `N ⊗ J`.

## Main results

* `SatakeTheory.MainEquivalence.exists_comp_pow_eq`
* `SatakeTheory.MainEquivalence.sum_tmul_eq_zero`
-/

open scoped TensorProduct

universe u

namespace SatakeTheory.MainEquivalence

section Extension

variable {D M M' J : Type u} [Ring D] [AddCommGroup M] [Module D M] [AddCommGroup M']
  [Module D M'] [AddCommGroup J] [Module D J] [Module.Injective D J]

/-- A map to an injective module that vanishes on the kernel of `f` factors through `f`. -/
theorem exists_comp_eq_of_ker_le (f : M →ₗ[D] M') (g : M →ₗ[D] J)
    (h : LinearMap.ker f ≤ LinearMap.ker g) : ∃ e : M' →ₗ[D] J, e ∘ₗ f = g := by
  obtain ⟨e, he⟩ := Module.Injective.extension_property D J _ _
    ((LinearMap.ker f).liftQ f le_rfl)
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
    ((LinearMap.ker f).liftQ g h)
  refine ⟨e, ?_⟩
  rw [← (LinearMap.ker f).liftQ_mkQ f le_rfl, ← LinearMap.comp_assoc, he, Submodule.liftQ_mkQ]

/-- Let the maps from a noetherian module to an injective one that vanish on a set be stable under
composition with `z`. Then each such map `e` satisfies `e z ^ n = e' z ^ (n + 1)` for some `n` and
another such map `e'`. -/
theorem exists_comp_pow_eq [IsNoetherian D M] (z : Module.End D M) (X : Set M)
    (hX : ∀ e : M →ₗ[D] J, (∀ x ∈ X, e x = 0) → ∀ x ∈ X, e (z x) = 0) (e : M →ₗ[D] J)
    (he : ∀ x ∈ X, e x = 0) : ∃ (n : ℕ) (e' : M →ₗ[D] J),
      (∀ x ∈ X, e' x = 0) ∧ e ∘ₗ z ^ n = e' ∘ₗ z ^ (n + 1) := by
  let S : Submodule D M := ⨅ e : {e : M →ₗ[D] J // ∀ x ∈ X, e x = 0}, LinearMap.ker e.1
  have hS (x) : x ∈ S ↔ ∀ e : M →ₗ[D] J, (∀ x ∈ X, e x = 0) → e x = 0 := by simp [S]
  have hz {x} (hx : x ∈ S) : z x ∈ S := (hS _).2 fun e he => (hS x).1 hx (e ∘ₗ z) (hX e he)
  let K : ℕ →o Submodule D M := ⟨fun n => S.comap (z ^ n), monotone_nat_of_le_succ fun n x hx => by
    simpa [pow_succ'] using hz hx⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr ‹_› K
  obtain ⟨f, hf⟩ := exists_comp_eq_of_ker_le (S.mkQ ∘ₗ z ^ (n + 1)) (e ∘ₗ z ^ n) (by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    change K (n + 1) ≤ _
    rw [← hn _ n.le_succ]
    exact fun x hx => (hS _).1 hx e he)
  refine ⟨n, f ∘ₗ S.mkQ, fun x hx => ?_, hf.symm⟩
  rw [LinearMap.comp_apply, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero S).2 ((hS x).2 fun e he => he x hx), map_zero]

end Extension

section Dual

variable {A N J : Type u} [CommRing A] [AddCommGroup N] [Module A N] [AddCommGroup J]
  [Module A J] {r : ℕ} {n : Fin r → N}

/-- A relation in a tensor product may be contracted with a linear form. -/
theorem sum_smul_eq_zero {y : Fin r → J} (h : ∑ a, n a ⊗ₜ[A] y a = 0) (l : N →ₗ[A] A) :
    ∑ a, l (n a) • y a = 0 := by
  simpa using congrArg (TensorProduct.lid A J ∘ l.rTensor J) h

/-- Elements of a tensor product in terms of generators of the first factor. -/
theorem exists_eq_sum_tmul (hn : Submodule.span A (Set.range n) = ⊤) (x : N ⊗[A] J) :
    ∃ y : Fin r → J, x = ∑ a, n a ⊗ₜ y a := by
  induction x with
  | zero => exact ⟨0, by simp⟩
  | tmul m e =>
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp
      (hn ▸ Submodule.mem_top (x := m))
    exact ⟨fun a => c a • e, by simp [TensorProduct.sum_tmul, TensorProduct.smul_tmul]⟩
  | add x y hx hy =>
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := hy
    exact ⟨v + w, by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩

/-- Linear forms separate the elements of the tensor product of a finitely generated module and an
injective one. -/
theorem sum_tmul_eq_zero [IsNoetherianRing A] [Module.Injective A J]
    (hn : Submodule.span A (Set.range n) = ⊤) {y : Fin r → J}
    (h : ∀ l : N →ₗ[A] A, ∑ a, l (n a) • y a = 0) : ∑ a, n a ⊗ₜ[A] y a = 0 := by
  let f : (Fin r → A) →ₗ[A] N := Fintype.linearCombination A n
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hn]
  obtain ⟨s, p, hp⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (LinearMap.ker f))
  obtain ⟨w, hw⟩ := exists_comp_eq_of_ker_le (Matrix.of p).mulVecLin (Fintype.linearCombination A y)
    fun v hv => by
      have hk : LinearMap.ker f ≤ LinearMap.ker (Fintype.linearCombination A v) := by
        rw [← hp, Submodule.span_le, Set.range_subset_iff]
        exact fun l => congrFun hv l
      have hl (a) : (LinearMap.ker f).liftQ _ hk ((f.quotKerEquivOfSurjective hf).symm (n a)) =
          v a := by
        have : n a = f.quotKerEquivOfSurjective hf (Submodule.Quotient.mk (Pi.single a 1)) := by
          simp [f]
        rw [this, LinearEquiv.symm_apply_apply]
        simp
      simpa [hl, Fintype.linearCombination_apply] using
        h ((LinearMap.ker f).liftQ _ hk ∘ₗ (f.quotKerEquivOfSurjective hf).symm)
  refine TensorProduct.sum_tmul_eq_zero_of_vanishesTrivially A
    ⟨s, fun a l => p l a, fun l => w fun j => if l = j then 1 else 0, fun a => ?_, fun l => ?_⟩
  · have := LinearMap.congr_fun hw (Pi.single a 1)
    rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
      Fintype.linearCombination_apply_single, one_smul] at this
    exact this ▸ LinearMap.pi_apply_eq_sum_univ w _
  · have : p l ∈ LinearMap.ker f := hp ▸ Submodule.subset_span ⟨l, rfl⟩
    exact this

end Dual

end SatakeTheory.MainEquivalence
