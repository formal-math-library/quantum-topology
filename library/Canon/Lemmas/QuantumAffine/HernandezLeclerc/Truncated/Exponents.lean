/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.Spaces

/-!
# The exponents of a truncation

For a monomial `m` in the variables of `C_1` the exponent of a node `k` is the order at
`q ^ (ξ k + 1)` of its eigenvalue series, counted with the sign of the part of the node, and the
edges go from `I₀` to the other part.

## Main definitions

* `QuantumGroup.QuantumAffine.truncationExponents`: the exponents.
* `QuantumGroup.QuantumAffine.bipartiteEdges`: the edges out of `I₀`.

## Main statements

* `QuantumGroup.QuantumAffine.exists_nat_eq_truncationExponents`.
-/

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {n : ℕ}

/-- The exponents of the truncation of the simple module with highest monomial `m`:
`m (k, q⁰) - m (k, q²)` on `I₀` and `m (k, q³) - m (k, q¹)` off it. -/
noncomputable def truncationExponents (q : ℂˣ) (I₀ : Finset (Fin n))
    (m : Fin n × ℂˣ →₀ ℤ) : Fin n → ℤ :=
  fun k => if k ∈ I₀ then m (k, q ^ (0 : ℤ)) - m (k, q ^ (2 : ℤ))
    else m (k, q ^ (3 : ℤ)) - m (k, q ^ (1 : ℤ))

/-- The edges of the diagram, leaving `I₀`. -/
def bipartiteEdges (C : CartanDatum (Fin n)) (I₀ : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => e.1 ∈ I₀ ∧ C.cartan e.1 e.2 < 0

/-- The membership in `bipartiteEdges`. -/
theorem mem_bipartiteEdges {C : CartanDatum (Fin n)} {I₀ : Finset (Fin n)}
    {e : Fin n × Fin n} : e ∈ bipartiteEdges C I₀ ↔ e.1 ∈ I₀ ∧ C.cartan e.1 e.2 < 0 := by
  simp [bipartiteEdges]

/-- An edge out of `I₀` ends outside it. -/
theorem notMem_of_mem_bipartiteEdges {C : CartanDatum (Fin n)} {I₀ : Finset (Fin n)}
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) {e : Fin n × Fin n}
    (he : e ∈ bipartiteEdges C I₀) : e.2 ∉ I₀ :=
  (hI₀ _ _ (mem_bipartiteEdges.mp he).2).mp (mem_bipartiteEdges.mp he).1

/-- The two multiplicities of a node give its exponent: their difference on `I₀`, the opposite
difference off it. -/
theorem exists_nat_eq_truncationExponents {q : ℂˣ} (I₀ : Finset (Fin n))
    {m : Fin n × ℂˣ →₀ ℤ} (hnn : ∀ x, 0 ≤ m x) (k : Fin n) :
    ∃ a b : ℕ, m (k, q ^ bipartiteHeight I₀ k) = a ∧ m (k, q ^ (bipartiteHeight I₀ k + 2)) = b ∧
      truncationExponents q I₀ m k = if k ∈ I₀ then (a : ℤ) - b else (b : ℤ) - a := by
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (hnn (k, q ^ bipartiteHeight I₀ k))
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (hnn (k, q ^ (bipartiteHeight I₀ k + 2)))
  refine ⟨a, b, ha, hb, ?_⟩
  rw [truncationExponents]
  split_ifs with h
  all_goals
    simp only [bipartiteHeight, h, if_true, if_false, show (0 : ℤ) + 2 = 2 by norm_num,
      show (1 : ℤ) + 2 = 3 by norm_num] at ha hb
    rw [ha, hb]

end QuantumGroup.QuantumAffine
