/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumGroup.CompactMatrix.Antipode
import Canon.QuantumGroup.CompactMatrix

/-!
# Compact matrix quantum groups with a unitary matrix

Woronowicz first defined a compact matrix quantum group by an antipode on the `*`-algebra which the
entries of the fundamental matrix generate.  With a unitary fundamental matrix these are the objects
of `CompactMatrixQuantumGroup`.

## Main result

* `CompactMatrixQuantumGroup.exists_eq_iff_exists_antipode`
-/

open Matrix CStarAlgebra CStarMinTensor

universe u

namespace CompactMatrixQuantumGroup

/-- **Compact matrix quantum groups with a unitary matrix, by the antipode.**  A C*-algebra `A` with
`Δ` and `u` is a `CompactMatrixQuantumGroup` if and only if `u` is unitary, its entries generate a
dense `*`-subalgebra, `Δ u_ij = ∑ k, u_ik ⊗ u_kj`, and this subalgebra has an antipode: a linear
antimultiplicative map `κ` with `κ (κ (a*)*) = a` that takes `u` to its inverse. -/
theorem exists_eq_iff_exists_antipode {n : ℕ} (hn : 0 < n) {A : Type u} [a : CStarAlgebra A]
    [Nontrivial A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {u : Matrix (Fin n) (Fin n) A} :
    (∃ G : CompactMatrixQuantumGroup.{u} n, (⟨G.carrier, G.cstarAlgebra, G.comul, G.fund⟩ :
      (A : Type u) × (_ : CStarAlgebra A) × (_ : A →⋆ₐ[ℂ] CStarMinTensor A A) ×
        Matrix (Fin n) (Fin n) A) = ⟨A, a, Δ, u⟩) ↔
      u ∈ unitary (Matrix (Fin n) (Fin n) A) ∧ Dense (entryAlgebra u : Set A) ∧
      (∀ i j, Δ (u i j) = ∑ k, tmul (u i k) (u k j)) ∧
      ∃ κ : entryAlgebra u →ₗ[ℂ] entryAlgebra u,
        (∀ a b, κ (a * b) = κ b * κ a) ∧ (∀ a, κ (star (κ (star a))) = a) ∧
        (entryMatrix u).map κ * entryMatrix u = 1 ∧ entryMatrix u * (entryMatrix u).map κ = 1 := by
  rw [← isCompactMatrixQuantumGroup_iff_exists_antipode hn]
  constructor
  · rintro ⟨G, h⟩
    cases h
    exact ⟨G.fund_mem_unitary, hn, inferInstance, G.dense_adjoin, G.comul_fund,
      Unitary.isUnit_coe (U := ⟨G.fund, G.fund_mem_unitary⟩), G.isUnit_transpose⟩
  · exact fun ⟨hu, h⟩ => ⟨⟨A, u, hu, h.isUnit_transpose, h.dense_adjoin, Δ, h.comul_apply⟩, rfl⟩

end CompactMatrixQuantumGroup
