/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Quantum.Stabilizer.Correctable
import Canon.Quantum.Stabilizer.EnergyBarrier

/-!
# The energy cost of a Pauli operator as an energy

Let the Hamiltonian be `H = -∑ Sₐ` for `N` Pauli operators `Sₐ` that fix a unit vector `ψ`. Every
`Sₐ` commutes or anticommutes with a Pauli operator `E`, so that the expectation of `H` in the state
`E ψ` is `-N`, the energy of `ψ`, plus twice the number of the `Sₐ` that anticommute with `E`.

## Main results

* `Quantum.inner_hamiltonian_eq_energyCost`: the energy of `E ψ` is `-N + ε(E)`.
-/

namespace Quantum

open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- No Pauli operators commute and anticommute. -/
theorem not_commute_of_mul_eq_neg {P Q : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (h : (P : QubitSpace ι →L[ℂ] QubitSpace ι) * Q = -((Q : QubitSpace ι →L[ℂ] QubitSpace ι) * P)) :
    ¬Commute P Q := fun hc => by
  have h1 : ((Q * P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
      QubitSpace ι →L[ℂ] QubitSpace ι) = 0 := by
    have h2 := (congrArg Subtype.val hc.eq).symm.trans h
    refine (smul_eq_zero.1 ?_).resolve_left (two_ne_zero (α := ℂ))
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 h2
  have h2 := Unitary.coe_star_mul_self (Q * P)
  rw [h1, mul_zero] at h2
  exact zero_ne_one h2

/-- **The energy cost is an energy.** In the state `E ψ`, for a Pauli operator `E` and a unit code
vector `ψ`, the Hamiltonian `-∑ g i` has the expectation `-N + ε(E)`. -/
theorem inner_hamiltonian_eq_energyCost {N : ℕ}
    {g : Fin N → unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hg : ∀ i, g i ∈ pauliGroup ι)
    {E : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hE : E ∈ pauliGroup ι) {ψ : QubitSpace ι}
    (hψ : ψ ∈ stabilizerCodeSpace (Subgroup.closure (Set.range g))) (h1 : ‖ψ‖ = 1) :
    ⟪(E : QubitSpace ι →L[ℂ] QubitSpace ι) ψ,
      (-∑ i, (g i : QubitSpace ι →L[ℂ] QubitSpace ι)) ((E : QubitSpace ι →L[ℂ] QubitSpace ι) ψ)⟫_ℂ =
      -N + energyCost g E := by
  classical
  have hn : ⟪(E : QubitSpace ι →L[ℂ] QubitSpace ι) ψ, (E : QubitSpace ι →L[ℂ] QubitSpace ι) ψ⟫_ℂ =
      1 := by
    rw [ContinuousLinearMap.inner_map_map_of_mem_unitary E.2, inner_self_eq_norm_sq_to_K, h1]
    simp
  have key : ∀ i, ⟪(E : QubitSpace ι →L[ℂ] QubitSpace ι) ψ,
      (g i : QubitSpace ι →L[ℂ] QubitSpace ι) ((E : QubitSpace ι →L[ℂ] QubitSpace ι) ψ)⟫_ℂ =
        1 - 2 * if (g i : QubitSpace ι →L[ℂ] QubitSpace ι) * E =
          -((E : QubitSpace ι →L[ℂ] QubitSpace ι) * g i) then 1 else 0 := fun i => by
    have hi : (g i : QubitSpace ι →L[ℂ] QubitSpace ι) ψ = ψ :=
      (mem_stabilizerCodeSpace_iff ψ).1 hψ _ (Subgroup.subset_closure ⟨i, rfl⟩)
    by_cases hc : Commute (g i) E
    · have h : (g i : QubitSpace ι →L[ℂ] QubitSpace ι) ((E : QubitSpace ι →L[ℂ] QubitSpace ι) ψ) =
          (E : QubitSpace ι →L[ℂ] QubitSpace ι) ((g i : QubitSpace ι →L[ℂ] QubitSpace ι) ψ) :=
        DFunLike.congr_fun (congrArg Subtype.val hc.eq) ψ
      rw [if_neg fun h' => not_commute_of_mul_eq_neg h' hc, h, hi, hn]
      norm_num
    · have h' := mul_eq_neg_one_smul_mul_of_not_commute (hg i) hE hc
      have h : (g i : QubitSpace ι →L[ℂ] QubitSpace ι) ((E : QubitSpace ι →L[ℂ] QubitSpace ι) ψ) =
          (-1 : ℂ) •
            (E : QubitSpace ι →L[ℂ] QubitSpace ι) ((g i : QubitSpace ι →L[ℂ] QubitSpace ι) ψ) :=
        DFunLike.congr_fun h' ψ
      rw [if_pos (h'.trans (neg_one_smul ℂ ((E : QubitSpace ι →L[ℂ] QubitSpace ι) * g i))), h, hi,
        inner_smul_right, hn]
      norm_num
  rw [neg_apply, sum_apply, inner_neg_right, inner_sum, Finset.sum_congr rfl fun i _ => key i,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, energyCost,
    Set.ncard_eq_toFinset_card']
  simp
  ring

end Quantum
