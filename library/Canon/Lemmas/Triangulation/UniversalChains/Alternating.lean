/-
Alternating functions on chains of tuples.
-/
import Canon.Lemmas.SingularHomology.Subdivision
import Mathlib.GroupTheory.Perm.Fin

/-!
# Alternating functions on chains of tuples

A linear function on the chains of ordered tuples of a type is alternating if a permutation of
the entries of a tuple multiplies its value by the sign. The boundary of tuples turns alternating
functions into alternating functions, and an alternating function with values in a group without
elements of order two vanishes on tuples with a repeated entry.

* `TupleComplex.IsAlternating`: the property.
* `TupleComplex.IsAlternating.comp_bdry`: it passes through the boundary.
* `TupleComplex.IsAlternating.apply_eq_zero`: repeated entries give zero.
-/

namespace TupleComplex

open Finsupp Equiv

variable {V A : Type*} [AddCommGroup A]

/-- A linear function on chains of `k`-tuples is alternating if permuting the entries of a tuple
multiplies its value by the sign of the permutation. -/
def IsAlternating {k : ℕ} (φ : Chain V k →ₗ[ℤ] A) : Prop :=
  ∀ (w : Fin k → V) (σ : Perm (Fin k)),
    φ (single (w ∘ σ) 1) = (Perm.sign σ : ℤ) • φ (single w 1)

/-- A permutation carries the tuple without its `i`-th entry to the permuted tuple without the
`σ i`-th entry, by a permutation whose sign is `(-1) ^ (i + σ i)` times the sign of `σ`. -/
theorem exists_perm_succAbove {k : ℕ} (σ : Perm (Fin (k + 1))) (i : Fin (k + 1)) :
    ∃ τ : Perm (Fin k), (∀ j, σ (i.succAbove j) = (σ i).succAbove (τ j)) ∧
      (-1 : ℤ) ^ (i : ℕ) * Perm.sign τ = (-1 : ℤ) ^ ((σ i : Fin (k + 1)) : ℕ) * Perm.sign σ := by
  set π : Perm (Fin (k + 1)) := Fin.cycleRange (σ i) * σ * (Fin.cycleRange i).symm with hπ
  obtain ⟨⟨p, τ⟩, hτ⟩ := Perm.decomposeFin.symm.surjective π
  have hπ0 : π 0 = 0 := by simp [hπ]
  obtain rfl : p = 0 := by
    rw [← hτ, Perm.decomposeFin_symm_apply_zero] at hπ0
    exact hπ0
  refine ⟨τ, fun j => ?_, ?_⟩
  · have h1 : π j.succ = (τ j).succ := by
      rw [← hτ, Perm.decomposeFin_symm_apply_succ, Equiv.swap_self]
      rfl
    simp only [hπ, Perm.mul_apply, Fin.cycleRange_symm_succ] at h1
    rw [← Fin.cycleRange_symm_succ (σ i), ← h1, Equiv.symm_apply_apply]
  · have h2 : Perm.sign π = Perm.sign τ := by
      rw [← hτ, Perm.decomposeFin.symm_sign, if_pos rfl, one_mul]
    rw [← h2, hπ, Perm.sign_mul, Perm.sign_mul, Perm.sign_symm, Fin.sign_cycleRange,
      Fin.sign_cycleRange]
    push_cast
    rcases neg_one_pow_eq_or ℤ (i : ℕ) with hi | hi <;> rw [hi] <;> ring

/-- The boundary carries alternating functions to alternating functions. -/
theorem IsAlternating.comp_bdry {k : ℕ} {φ : Chain V k →ₗ[ℤ] A} (hφ : IsAlternating φ) :
    IsAlternating (φ ∘ₗ bdry V k) := by
  intro w σ
  simp only [LinearMap.comp_apply, bdry_single, map_sum, map_smul]
  rw [Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨τ, hτ, hsign⟩ := exists_perm_succAbove σ i
  have h : (w ∘ σ) ∘ i.succAbove = (w ∘ (σ i).succAbove) ∘ τ := funext fun j => by
    simp only [Function.comp_apply, hτ]
  rw [h, hφ, smul_smul, smul_smul, hsign, mul_comm]

/-- An alternating function vanishes on a tuple with two equal entries if the group has no
element of order two. -/
theorem IsAlternating.apply_eq_zero {k : ℕ} {φ : Chain V k →ₗ[ℤ] A} (hφ : IsAlternating φ)
    (hA : ∀ a : A, a = -a → a = 0) {w : Fin k → V} {i j : Fin k} (hij : i ≠ j)
    (hw : w i = w j) : φ (single w 1) = 0 := by
  refine hA _ ?_
  have h : w ∘ Equiv.swap i j = w := funext fun l => by
    simp only [Function.comp_apply]
    rcases eq_or_ne l i with rfl | hli
    · rw [Equiv.swap_apply_left, hw]
    · rcases eq_or_ne l j with rfl | hlj
      · rw [Equiv.swap_apply_right, hw]
      · rw [Equiv.swap_apply_of_ne_of_ne hli hlj]
  have h2 := hφ w (Equiv.swap i j)
  rw [h, Perm.sign_swap hij] at h2
  simpa using h2

end TupleComplex
