/-
Retracts of complexes of finite-dimensional vector spaces.
-/
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Retracts of complexes of vector spaces

A complex of finite-dimensional vector spaces is a retract of another one when its differentials
have at most the same ranks and its cohomology at most the same dimensions.

## Main results

* `LinearMap.exists_retraction_of_finrank_le`

This file contains lemmas only.
-/

open Module

namespace LinearMap

variable {K : Type*} [Field K]

/-- A space with a linear map `f` is the sum of a given subspace `B` of the kernel, of a further
part `H` of the kernel and of the image. -/
theorem exists_equiv_prod_range {V U : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup U] [Module K U] {f : V →ₗ[K] U} {B : Submodule K V}
    (hB : B ≤ ker f) {C : Submodule K U} (hC : C = range f) :
    ∃ (H : Submodule K V) (θ : V ≃ₗ[K] B × H × C), finrank K B + finrank K H = finrank K (ker f) ∧
      (∀ b : B, θ b = (b, 0, 0)) ∧ ∀ v, ((θ v).2.2 : U) = f v := by
  obtain ⟨H₀, hH₀⟩ := B.exists_isCompl
  have hsup : B ⊔ H₀ ⊓ ker f = ker f := by
    rw [← sup_inf_assoc_of_le _ hB, hH₀.sup_eq_top, top_inf_eq]
  have hinf : B ⊓ (H₀ ⊓ ker f) = ⊥ := by rw [← inf_assoc, hH₀.inf_eq_bot, bot_inf_eq]
  subst hC
  obtain ⟨τ, hτ⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have hτ' (c : range f) : f (τ c) = c := congrArg Subtype.val (congr($hτ c))
  let θ : (B × (H₀ ⊓ ker f : Submodule K V) × range f) →ₗ[K] V :=
    coprod B.subtype (coprod (Submodule.subtype _) τ)
  have hθ (z) : θ z = z.1 + (z.2.1 + τ z.2.2) := rfl
  have hfθ (z) : f (θ z) = z.2.2 := by
    rw [hθ, map_add, map_add, hB z.1.2, z.2.1.2.2, hτ', zero_add, zero_add]
  have hbij : Function.Bijective θ := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun v => ?_⟩
    · have h3 : z.2.2 = 0 := Subtype.ext ((hfθ z).symm.trans (by rw [hz, map_zero]; rfl))
      rw [hθ, h3, map_zero, add_zero] at hz
      have h1 : (z.1 : V) ∈ B ⊓ (H₀ ⊓ ker f) :=
        ⟨z.1.2, eq_neg_of_add_eq_zero_left hz ▸ neg_mem z.2.1.2⟩
      rw [hinf, Submodule.mem_bot] at h1
      rw [h1, zero_add] at hz
      exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext hz) h3)
    · have hv : v - τ ⟨f v, v, rfl⟩ ∈ B ⊔ H₀ ⊓ ker f := by
        rw [hsup, mem_ker, map_sub, hτ', sub_self]
      obtain ⟨b, hb, h, hh, e⟩ := Submodule.mem_sup.1 hv
      refine ⟨(⟨b, hb⟩, ⟨h, hh⟩, ⟨f v, v, rfl⟩), ?_⟩
      rw [hθ, ← add_assoc]
      exact add_eq_of_eq_sub e
  refine ⟨_, (LinearEquiv.ofBijective θ hbij).symm, ?_, fun b => ?_, fun v => ?_⟩
  · rw [← Submodule.finrank_sup_add_finrank_inf_eq, hsup, hinf, finrank_bot, add_zero]
  · rw [LinearEquiv.symm_apply_eq]
    simp [hθ]
  · obtain ⟨z, rfl⟩ := hbij.2 v
    rw [hfθ]
    exact congrArg (fun z => (z.2.2 : U)) ((LinearEquiv.ofBijective θ hbij).symm_apply_apply z)

/-- A smaller space is a retract. -/
theorem exists_leftInverse_of_finrank_le {V V' : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
    (h : finrank K V' ≤ finrank K V) :
    ∃ (i : V' →ₗ[K] V) (r : V →ₗ[K] V'), ∀ x, r (i x) = x := by
  obtain ⟨i, hi⟩ := finrank_le_iff_exists_linearMap.1 h
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (ker_eq_bot.2 hi)
  exact ⟨i, r, fun x => congr($hr x)⟩

/-- **Retracts of complexes**: a complex is a retract of another one when its boundaries and its
cohomology have at most the same dimensions. -/
theorem exists_retraction_of_finrank_le {X X' : ℕ → Type*} [∀ p, AddCommGroup (X p)]
    [∀ p, Module K (X p)] [∀ p, FiniteDimensional K (X p)] [∀ p, AddCommGroup (X' p)]
    [∀ p, Module K (X' p)] [∀ p, FiniteDimensional K (X' p)] {d : ∀ p, X p →ₗ[K] X (p + 1)}
    {d' : ∀ p, X' p →ₗ[K] X' (p + 1)} {B : ∀ p, Submodule K (X p)} {B' : ∀ p, Submodule K (X' p)}
    (hB : ∀ p, B (p + 1) = range (d p)) (hBd : ∀ p, B p ≤ ker (d p))
    (hB' : ∀ p, B' (p + 1) = range (d' p)) (hBd' : ∀ p, B' p ≤ ker (d' p))
    (h : ∀ p, finrank K (B' p) ≤ finrank K (B p))
    (hH : ∀ p, finrank K (ker (d' p)) + finrank K (B p) ≤
      finrank K (ker (d p)) + finrank K (B' p)) :
    ∃ (E : ∀ p, X' p →ₗ[K] X p) (F : ∀ p, X p →ₗ[K] X' p), (∀ p x, F p (E p x) = x) ∧
      (∀ p x, d p (E p x) = E (p + 1) (d' p x)) ∧
        ∀ p x, d' p (F p x) = F (p + 1) (d p x) := by
  choose H θ hHB hθB hθd using fun p => exists_equiv_prod_range (hBd p) (hB p)
  choose H' θ' hHB' hθB' hθd' using fun p => exists_equiv_prod_range (hBd' p) (hB' p)
  choose i r hir using fun p => exists_leftInverse_of_finrank_le (h p)
  have hHH (p) : finrank K (H' p) ≤ finrank K (H p) := by
    have h1 := hH p
    rw [← hHB, ← hHB'] at h1
    omega
  choose j s hjs using fun p => exists_leftInverse_of_finrank_le (hHH p)
  have hd (p x) : θ (p + 1) (d p x) = ((θ p x).2.2, 0, 0) := by rw [← hθd, hθB]
  have hd' (p x) : θ' (p + 1) (d' p x) = ((θ' p x).2.2, 0, 0) := by rw [← hθd', hθB']
  refine ⟨fun p => (θ p).symm.toLinearMap ∘ₗ prodMap (i p) (prodMap (j p) (i (p + 1))) ∘ₗ
    (θ' p).toLinearMap, fun p => (θ' p).symm.toLinearMap ∘ₗ
      prodMap (r p) (prodMap (s p) (r (p + 1))) ∘ₗ (θ p).toLinearMap, fun p x => ?_,
    fun p x => (θ (p + 1)).injective ?_, fun p x => (θ' (p + 1)).injective ?_⟩
  · simp [hir, hjs]
  · simp [hd, hd']
  · simp [hd, hd']

end LinearMap
