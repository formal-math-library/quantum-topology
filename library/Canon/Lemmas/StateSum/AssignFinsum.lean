/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.AssignSum
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Sums over assignments as sums over a type

## Main results

* `StateSum.assignSum_eq_finsum`
-/

open Set

open scoped Classical in
/-- **Assignments named by a type.** -/
theorem StateSum.assignSum_eq_finsum {W J M Z : Type*} [AddCommMonoid M] {col : W → Finset J}
    {E : Finset W} {b : W → J} {F : (W → J) → M} {B : Set Z} {v : Z → W → J}
    (hv : BijOn v B {χ | (∀ x ∈ E, χ x ∈ col x) ∧ ∀ x ∉ E, χ x = b x}) {G : Z → M}
    (hG : ∀ z ∈ B, F (v z) = G z) (h₀ : ∀ z ∉ B, G z = 0) : assignSum col E b F = ∑ᶠ z, G z := by
  let u (f : ∀ x ∈ E, J) (x : W) : J := if h : x ∈ E then f x h else b x
  have hu : BijOn u (E.pi col) {χ | (∀ x ∈ E, χ x ∈ col x) ∧ ∀ x ∉ E, χ x = b x} := by
    refine ⟨fun f hf => ⟨fun x hx => ?_, fun x hx => dif_neg hx⟩, fun f _ g _ h => ?_,
      fun χ h => ?_⟩
    · exact (congrArg (· ∈ col x) (dif_pos hx)).mpr (Finset.mem_pi.1 hf x hx)
    · exact funext fun x => funext fun hx =>
        (dif_pos hx).symm.trans ((congrFun h x).trans (dif_pos hx))
    · refine ⟨fun x _ => χ x, Finset.mem_pi.2 h.1, funext fun x => ?_⟩
      by_cases hx : x ∈ E
      · exact dif_pos hx
      · exact (dif_neg hx).trans (h.2 x hx).symm
  rw [assignSum, ← finsum_mem_coe_finset, finsum_mem_eq_of_bijOn u hu fun f _ => rfl,
    ← finsum_mem_eq_of_bijOn v hv fun z hz => (hG z hz).symm]
  exact (finsum_mem_inter_support_eq' G B univ fun z hz =>
    iff_of_true (by_contra fun h => hz (h₀ z h)) trivial).trans (finsum_mem_univ G)
