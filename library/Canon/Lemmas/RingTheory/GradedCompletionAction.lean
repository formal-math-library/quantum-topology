/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/RingTheory/MvPowerSeries/Basic.lean
  Copyright (c) 2019 Johan Commelin. Authors: Johan Commelin, Kenny Lau
-/
import Canon.RingTheory.GradedCompletion
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.LinearAlgebra.Pi

/-!
# Sequences of homogeneous elements and graded bilinear maps

For a family `ℳ : ℕ → Submodule R M`, the formal sums `x₀ + x₁ + x₂ + ⋯` with `x_d ∈ ℳ d` are the
elements of the product `(d : ℕ) → ℳ d`.  A bilinear map `B : A → M → N` that adds degrees,
`B (𝒜 p) (ℳ q) ⊆ 𝒩 (p + q)`, extends to such formal sums by collecting the terms of equal
degree: `(B a x)_n = ∑_{p + q = n} B a_p x_q`.  This file constructs that extension and proves
the identities (unit, associativity, commutativity) that it inherits from `B`.
-/

open Finset

namespace GradedBilin

variable {R A C E M N N' P : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [AddCommMonoid C] [Module R C] [AddCommMonoid E] [Module R E]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']
  [AddCommMonoid P] [Module R P]

/-- The degree `n` term of the extension of a degree-adding bilinear map `B` to formal sums of
homogeneous elements: `∑_{p + q = n} B a_p x_q`, which lies in `𝒩 n`. -/
def term (𝒜 : ℕ → Submodule R A) (ℳ : ℕ → Submodule R M) (𝒩 : ℕ → Submodule R N)
    (B : A →ₗ[R] M →ₗ[R] N) (hB : ∀ p q, ∀ a ∈ 𝒜 p, ∀ x ∈ ℳ q, B a x ∈ 𝒩 (p + q))
    (a : (d : ℕ) → 𝒜 d) (x : (d : ℕ) → ℳ d) (n : ℕ) : 𝒩 n :=
  ⟨∑ p ∈ antidiagonal n, B (a p.1) (x p.2), Submodule.sum_mem _ fun p hp => by
    have h := hB p.1 p.2 _ (a p.1).2 _ (x p.2).2
    rwa [mem_antidiagonal.mp hp] at h⟩

/-- The extension of a degree-adding bilinear map `B : A → M → N` to formal sums of homogeneous
elements, `(a, x) ↦ (n ↦ ∑_{p + q = n} B a_p x_q)`, as a bilinear map. -/
def extend (𝒜 : ℕ → Submodule R A) (ℳ : ℕ → Submodule R M) (𝒩 : ℕ → Submodule R N)
    (B : A →ₗ[R] M →ₗ[R] N) (hB : ∀ p q, ∀ a ∈ 𝒜 p, ∀ x ∈ ℳ q, B a x ∈ 𝒩 (p + q)) :
    ((d : ℕ) → 𝒜 d) →ₗ[R] ((d : ℕ) → ℳ d) →ₗ[R] ((d : ℕ) → 𝒩 d) :=
  LinearMap.mk₂ R (fun a x n => term 𝒜 ℳ 𝒩 B hB a x n)
    (fun a a' x => by
      funext n
      apply Subtype.ext
      simp [term, sum_add_distrib])
    (fun c a x => by
      funext n
      apply Subtype.ext
      simp [term, smul_sum])
    (fun a x x' => by
      funext n
      apply Subtype.ext
      simp [term, sum_add_distrib])
    (fun c a x => by
      funext n
      apply Subtype.ext
      simp [term, smul_sum])

/-- The degree `n` term of the extension is `∑_{p + q = n} B a_p x_q`. -/
theorem extend_apply (𝒜 : ℕ → Submodule R A) (ℳ : ℕ → Submodule R M) (𝒩 : ℕ → Submodule R N)
    (B : A →ₗ[R] M →ₗ[R] N) (hB : ∀ p q, ∀ a ∈ 𝒜 p, ∀ x ∈ ℳ q, B a x ∈ 𝒩 (p + q))
    (a : (d : ℕ) → 𝒜 d) (x : (d : ℕ) → ℳ d) (n : ℕ) :
    ((extend 𝒜 ℳ 𝒩 B hB a x n : 𝒩 n) : N) = ∑ p ∈ antidiagonal n, B (a p.1) (x p.2) :=
  rfl

/-- Associativity passes to the extensions: if `B₂ c (B₁ a x) = B₄ (B₃ c a) x` for all elements,
then the same identity holds for formal sums of homogeneous elements. -/
theorem extend_extend_assoc (𝒜 : ℕ → Submodule R A) (𝒞 : ℕ → Submodule R C)
    (ℰ : ℕ → Submodule R E) (ℳ : ℕ → Submodule R M) (𝒩 : ℕ → Submodule R N)
    (𝒬 : ℕ → Submodule R P)
    (B₁ : A →ₗ[R] M →ₗ[R] N) (h₁ : ∀ p q, ∀ a ∈ 𝒜 p, ∀ x ∈ ℳ q, B₁ a x ∈ 𝒩 (p + q))
    (B₂ : C →ₗ[R] N →ₗ[R] P) (h₂ : ∀ p q, ∀ a ∈ 𝒞 p, ∀ x ∈ 𝒩 q, B₂ a x ∈ 𝒬 (p + q))
    (B₃ : C →ₗ[R] A →ₗ[R] E) (h₃ : ∀ p q, ∀ a ∈ 𝒞 p, ∀ x ∈ 𝒜 q, B₃ a x ∈ ℰ (p + q))
    (B₄ : E →ₗ[R] M →ₗ[R] P) (h₄ : ∀ p q, ∀ a ∈ ℰ p, ∀ x ∈ ℳ q, B₄ a x ∈ 𝒬 (p + q))
    (h : ∀ c a x, B₂ c (B₁ a x) = B₄ (B₃ c a) x)
    (c : (d : ℕ) → 𝒞 d) (a : (d : ℕ) → 𝒜 d) (x : (d : ℕ) → ℳ d) :
    extend 𝒞 𝒩 𝒬 B₂ h₂ c (extend 𝒜 ℳ 𝒩 B₁ h₁ a x) =
      extend ℰ ℳ 𝒬 B₄ h₄ (extend 𝒞 𝒜 ℰ B₃ h₃ c a) x := by
  funext n
  apply Subtype.ext
  simp only [extend_apply, map_sum, LinearMap.sum_apply, Finset.sum_sigma']
  apply Finset.sum_nbij' (fun ⟨⟨i, _j⟩, ⟨k, l⟩⟩ ↦ ⟨(i + k, l), (i, k)⟩)
    (fun ⟨⟨_i, j⟩, ⟨k, l⟩⟩ ↦ ⟨(k, l + j), (l, j)⟩) <;> aesop (add simp [add_assoc, h])

/-- Commutation passes to the extensions: if `B₂ c (B₁ a x) = B₄ a (B₃ c x)` for all elements,
then the same identity holds for formal sums of homogeneous elements. -/
theorem extend_extend_comm (𝒜 : ℕ → Submodule R A) (𝒞 : ℕ → Submodule R C)
    (ℳ : ℕ → Submodule R M) (𝒩 : ℕ → Submodule R N) (𝒩' : ℕ → Submodule R N')
    (𝒬 : ℕ → Submodule R P)
    (B₁ : A →ₗ[R] M →ₗ[R] N) (h₁ : ∀ p q, ∀ a ∈ 𝒜 p, ∀ x ∈ ℳ q, B₁ a x ∈ 𝒩 (p + q))
    (B₂ : C →ₗ[R] N →ₗ[R] P) (h₂ : ∀ p q, ∀ a ∈ 𝒞 p, ∀ x ∈ 𝒩 q, B₂ a x ∈ 𝒬 (p + q))
    (B₃ : C →ₗ[R] M →ₗ[R] N') (h₃ : ∀ p q, ∀ a ∈ 𝒞 p, ∀ x ∈ ℳ q, B₃ a x ∈ 𝒩' (p + q))
    (B₄ : A →ₗ[R] N' →ₗ[R] P) (h₄ : ∀ p q, ∀ a ∈ 𝒜 p, ∀ x ∈ 𝒩' q, B₄ a x ∈ 𝒬 (p + q))
    (h : ∀ c a x, B₂ c (B₁ a x) = B₄ a (B₃ c x))
    (c : (d : ℕ) → 𝒞 d) (a : (d : ℕ) → 𝒜 d) (x : (d : ℕ) → ℳ d) :
    extend 𝒞 𝒩 𝒬 B₂ h₂ c (extend 𝒜 ℳ 𝒩 B₁ h₁ a x) =
      extend 𝒜 𝒩' 𝒬 B₄ h₄ a (extend 𝒞 ℳ 𝒩' B₃ h₃ c x) := by
  funext n
  apply Subtype.ext
  simp only [extend_apply, map_sum, Finset.sum_sigma']
  apply Finset.sum_nbij' (fun ⟨⟨i, _j⟩, ⟨k, l⟩⟩ ↦ ⟨(k, i + l), (i, l)⟩)
    (fun ⟨⟨i, _j⟩, ⟨k, l⟩⟩ ↦ ⟨(k, i + l), (i, l)⟩) <;> aesop (add simp [add_left_comm, h])

/-- Extending against a formal sum concentrated in degree `0` applies `B u` term by term. -/
theorem extend_single_zero (𝒜 : ℕ → Submodule R A) (ℳ : ℕ → Submodule R M)
    (𝒩 : ℕ → Submodule R N)
    (B : A →ₗ[R] M →ₗ[R] N) (hB : ∀ p q, ∀ a ∈ 𝒜 p, ∀ x ∈ ℳ q, B a x ∈ 𝒩 (p + q))
    (u : 𝒜 0) (x : (d : ℕ) → ℳ d) (n : ℕ) :
    ((extend 𝒜 ℳ 𝒩 B hB (Pi.single 0 u) x n : 𝒩 n) : N) = B u (x n) := by
  rw [extend_apply, Finset.sum_eq_single (0, n)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    have hi : i ≠ 0 := by
      rintro rfl
      simp only [mem_antidiagonal, zero_add] at hij
      exact hne (by rw [hij])
    simp [Pi.single_eq_of_ne hi]
  · intro h
    exact absurd (mem_antidiagonal.mpr (zero_add n)) h

end GradedBilin
