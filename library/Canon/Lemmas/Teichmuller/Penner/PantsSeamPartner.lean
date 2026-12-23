/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# The two turns next to a boundary element

The partner of a boundary element `N` of a pair of pants is the next of the three generators
`A`, `B`, `(A * B)⁻¹`, up to orientation.  It or its inverse, and its product with `N`, are
conjugates of generators or their inverses, and with `N` it generates the conjugate group.

## Main statements

* `Teichmuller.Penner.exists_turns_of_partner`: **the two turns of a seam pair**.
-/

namespace Teichmuller.Penner

open Subgroup

/-- **The two turns of a seam pair.** -/
theorem exists_turns_of_partner {H : Type*} [Group H] {A B γ N h X Y : H}
    (hXY : (X, Y) ∈ ({(A, B), (B, A), (A * B, A)} : Set (H × H)))
    (hN : N = γ * X * γ⁻¹ ∨ N = γ * X⁻¹ * γ⁻¹) (hh : h = γ * Y * γ⁻¹) :
    ∃ h', (h' = h ∨ h' = h⁻¹) ∧
      (∀ Z ∈ ({h', N * h'} : Set H), ∃ σ ∈ closure ({A, B} : Set H), ∃ k : Fin 3,
        Z = γ * σ * ![A, B, (A * B)⁻¹] k * (γ * σ)⁻¹ ∨
          Z = γ * σ * (![A, B, (A * B)⁻¹] k)⁻¹ * (γ * σ)⁻¹) ∧
      ∀ σ ∈ closure ({A, B} : Set H), γ * σ * γ⁻¹ ∈ closure ({N, h'} : Set H) := by
  have hA : A ∈ closure ({A, B} : Set H) := subset_closure (by simp)
  have hB : B ∈ closure ({A, B} : Set H) := subset_closure (by simp)
  subst hh
  have close : ∀ {h' : H}, γ * A * γ⁻¹ ∈ closure ({N, h'} : Set H) →
      γ * B * γ⁻¹ ∈ closure ({N, h'} : Set H) →
      ∀ σ ∈ closure ({A, B} : Set H), γ * σ * γ⁻¹ ∈ closure ({N, h'} : Set H) := by
    intro h' hA' hB' σ hσ
    induction hσ using closure_induction with
    | mem x hx => rcases hx with rfl | rfl <;> assumption
    | one => simp
    | mul x y _ _ hx hy => simpa [mul_assoc] using mul_mem hx hy
    | inv x _ hx => simpa [mul_assoc] using inv_mem hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hXY
  rcases hXY with ⟨eX, eY⟩ | ⟨eX, eY⟩ | ⟨eX, eY⟩ <;> subst X <;> subst Y <;>
    rcases hN with rfl | rfl
  · refine ⟨_, Or.inl rfl, ?_, close (subset_closure (by simp)) (subset_closure (by simp))⟩
    rintro Z (rfl | rfl)
    · exact ⟨1, one_mem _, 1, Or.inl (by simp)⟩
    · exact ⟨1, one_mem _, 2, Or.inr (by simp; group)⟩
  · refine ⟨_, Or.inr rfl, ?_, close ?_ ?_⟩
    · rintro Z (rfl | rfl)
      · exact ⟨1, one_mem _, 1, Or.inr (by simp [mul_assoc])⟩
      · exact ⟨_, hB, 2, Or.inl (by simp [mul_assoc])⟩
    · exact inv_mem_iff.1 (subset_closure (by simp [mul_assoc]))
    · exact inv_mem_iff.1 (subset_closure (by simp [mul_assoc]))
  · refine ⟨_, Or.inl rfl, ?_, close (subset_closure (by simp)) (subset_closure (by simp))⟩
    rintro Z (rfl | rfl)
    · exact ⟨1, one_mem _, 0, Or.inl (by simp)⟩
    · exact ⟨_, hB, 2, Or.inr (by simp; group)⟩
  · refine ⟨_, Or.inr rfl, ?_, close ?_ ?_⟩
    · rintro Z (rfl | rfl)
      · exact ⟨1, one_mem _, 0, Or.inr (by simp; group)⟩
      · exact ⟨1, one_mem _, 2, Or.inl (by simp; group)⟩
    · exact inv_mem_iff.1 (subset_closure (by simp [mul_assoc]))
    · exact inv_mem_iff.1 (subset_closure (by simp [mul_assoc]))
  · have h1 : γ * A * γ⁻¹ ∈
        closure ({γ * (A * B) * γ⁻¹, (γ * A * γ⁻¹)⁻¹} : Set H) :=
      inv_mem_iff.1 (subset_closure (by simp))
    refine ⟨_, Or.inr rfl, ?_, close h1 ?_⟩
    · rintro Z (rfl | rfl)
      · exact ⟨1, one_mem _, 0, Or.inr (by simp; group)⟩
      · exact ⟨_, hA, 1, Or.inl (by simp; group)⟩
    · simpa [mul_assoc] using mul_mem (inv_mem h1)
        (subset_closure (by simp : γ * (A * B) * γ⁻¹ ∈ _))
  · have h1 : γ * A * γ⁻¹ ∈ closure ({γ * (A * B)⁻¹ * γ⁻¹, γ * A * γ⁻¹} : Set H) :=
      subset_closure (by simp)
    refine ⟨_, Or.inl rfl, ?_, close h1 ?_⟩
    · rintro Z (rfl | rfl)
      · exact ⟨1, one_mem _, 0, Or.inl (by simp)⟩
      · exact ⟨1, one_mem _, 1, Or.inr (by simp; group)⟩
    · simpa [mul_assoc] using mul_mem (inv_mem h1)
        (inv_mem (subset_closure (by simp : γ * (A * B)⁻¹ * γ⁻¹ ∈ _)))

end Teichmuller.Penner
