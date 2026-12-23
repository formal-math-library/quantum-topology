/-
The closed components without crossings of two tangles that differ by a bigon.
-/
import Canon.Lemmas.Tangle.BigonCrossings

/-!
# The closed components without crossings at a bigon

Let the tangle `T'` be the tangle `T` with the strand of one window pushed over the strand of
another (`TangleB.IsBigonChange`).  The closed components of `T'` without crossings are those of
`T` that carry neither window, so that `T` has, besides, at most two more: the components of the
two windows, if they are closed and have no crossing in `T`, counted once if the two windows lie
on the same component.

## Main results

* `TangleB.card_subtype_and_exists_fin_two`: the number of indices with a property among two
  listed ones.
* `TangleB.IsBigonChange.card_free_circles`: the count of the closed components without
  crossings.
-/

open Set

namespace TangleB

variable {k l : ℕ}

/-- The number of indices `j` with the property `P` for which `Sum.inr j` is one of two listed
elements `x 0`, `x 1` of a sum: one for `x 0`, if it is of this form, and one for `x 1`, if it is
of this form and different from `x 0`. -/
theorem card_subtype_and_exists_fin_two (x : Fin 2 → Fin k ⊕ Fin l) (P : Fin l → Prop)
    [Decidable (∃ c, x 0 = Sum.inr c ∧ P c)]
    [Decidable ((∃ c, x 1 = Sum.inr c ∧ P c) ∧ x 0 ≠ x 1)] :
    Nat.card {j : Fin l // P j ∧ ∃ i, x i = Sum.inr j} =
      (if ∃ c, x 0 = Sum.inr c ∧ P c then 1 else 0) +
        (if (∃ c, x 1 = Sum.inr c ∧ P c) ∧ x 0 ≠ x 1 then 1 else 0) := by
  have hcard : Nat.card {j : Fin l // P j ∧ ∃ i, x i = Sum.inr j} =
      Set.ncard {j : Fin l | P j ∧ ∃ i, x i = Sum.inr j} :=
    Nat.card_coe_set_eq _
  have hfin : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rw [hcard]
  by_cases h0 : ∃ c, x 0 = Sum.inr c ∧ P c <;>
    by_cases h1 : (∃ c, x 1 = Sum.inr c ∧ P c) ∧ x 0 ≠ x 1
  · rw [if_pos h0, if_pos h1]
    obtain ⟨c₀, hc₀, hP₀⟩ := h0
    obtain ⟨⟨c₁, hc₁, hP₁⟩, hne⟩ := h1
    have hcc : c₀ ≠ c₁ := fun hcc => hne (by rw [hc₀, hc₁, hcc])
    have hS : {j : Fin l | P j ∧ ∃ i, x i = Sum.inr j} = {c₀, c₁} := by
      ext j
      constructor
      · rintro ⟨-, i, hi⟩
        rcases hfin i with rfl | rfl
        · exact Or.inl (Sum.inr_injective (hi.symm.trans hc₀))
        · exact Or.inr (Sum.inr_injective (hi.symm.trans hc₁))
      · rintro (rfl | rfl)
        · exact ⟨hP₀, 0, hc₀⟩
        · exact ⟨hP₁, 1, hc₁⟩
    rw [hS, Set.ncard_pair hcc]
  · rw [if_pos h0, if_neg h1]
    obtain ⟨c₀, hc₀, hP₀⟩ := h0
    have hS : {j : Fin l | P j ∧ ∃ i, x i = Sum.inr j} = {c₀} := by
      ext j
      constructor
      · rintro ⟨hP, i, hi⟩
        rcases hfin i with rfl | rfl
        · exact Sum.inr_injective (hi.symm.trans hc₀)
        · have h01 : x 0 = x 1 := by
            by_contra hne
            exact h1 ⟨⟨j, hi, hP⟩, hne⟩
          exact Sum.inr_injective (hi.symm.trans (h01.symm.trans hc₀))
      · rintro rfl
        exact ⟨hP₀, 0, hc₀⟩
    rw [hS, Set.ncard_singleton]
  · rw [if_neg h0, if_pos h1]
    obtain ⟨⟨c₁, hc₁, hP₁⟩, hne⟩ := h1
    have hS : {j : Fin l | P j ∧ ∃ i, x i = Sum.inr j} = {c₁} := by
      ext j
      constructor
      · rintro ⟨hP, i, hi⟩
        rcases hfin i with rfl | rfl
        · exact absurd ⟨j, hi, hP⟩ h0
        · exact Sum.inr_injective (hi.symm.trans hc₁)
      · rintro rfl
        exact ⟨hP₁, 1, hc₁⟩
    rw [hS, Set.ncard_singleton]
  · rw [if_neg h0, if_neg h1]
    have hS : {j : Fin l | P j ∧ ∃ i, x i = Sum.inr j} = ∅ := by
      ext j
      constructor
      · rintro ⟨hP, i, hi⟩
        rcases hfin i with rfl | rfl
        · exact absurd ⟨j, hi, hP⟩ h0
        · have h01 : x 0 = x 1 := by
            by_contra hne
            exact h1 ⟨⟨j, hi, hP⟩, hne⟩
          exact absurd ⟨j, h01.trans hi, hP⟩ h0
      · exact fun hj => absurd hj (Set.notMem_empty j)
    rw [hS, Set.ncard_empty]

namespace IsBigonChange

variable {T T' : TangleB k l} {x : Fin 2 → Fin k ⊕ Fin l} {lo hi σ τ : Fin 2 → ℝ}

/-- **The closed components without crossings.**  The first tangle has the closed components
without crossings of the second and, besides, the components of the two windows that are closed
and have no crossing in the first tangle. -/
theorem card_free_circles (h : IsBigonChange T T' x lo hi σ τ)
    [Decidable (∃ c, x 0 = Sum.inr c ∧ ∀ t, proj (T.circle c t) ∉ T.crossings)]
    [Decidable ((∃ c, x 1 = Sum.inr c ∧ ∀ t, proj (T.circle c t) ∉ T.crossings) ∧ x 0 ≠ x 1)] :
    Nat.card {j : Fin l // ∀ t, proj (T.circle j t) ∉ T.crossings} =
      Nat.card {j : Fin l // ∀ t, proj (T'.circle j t) ∉ T'.crossings} +
        (if ∃ c, x 0 = Sum.inr c ∧ ∀ t, proj (T.circle c t) ∉ T.crossings then 1 else 0) +
        (if (∃ c, x 1 = Sum.inr c ∧ ∀ t, proj (T.circle c t) ∉ T.crossings) ∧ x 0 ≠ x 1
          then 1 else 0) := by
  have hwin : ∀ j, ∃ s, proj (T'.curve (x j) s) ∈ T'.crossings := by
    intro j
    rcases fin_two_cases j with rfl | rfl
    · exact ⟨σ 0, h.proj_sigma_mem_crossings 0⟩
    · exact ⟨τ 0, h.proj_tau_mem_crossings 0⟩
  rw [h.base.card_free_circles (fun y t ht hc => (h.of_mem_crossings ht hc).1) hwin, add_assoc,
    card_subtype_and_exists_fin_two x fun j => ∀ t, proj (T.circle j t) ∉ T.crossings]

end IsBigonChange

end TangleB
