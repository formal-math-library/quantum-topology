import Mathlib.Data.Finset.Card

namespace ThreeSetPairs

variable {α : Type*} [DecidableEq α]

/-- Two different two-element subsets of a three-element set `P` cover `P`.
See more: none printed; finite-set helper.

Catalogue: none; auxiliary to qt-def-pentagon-relation-pentagon-identity. -/
theorem mem_or_mem {P S₁ S₂ : Finset α} (hP : P.card = 3) (h₁ : S₁ ⊆ P) (h₂ : S₂ ⊆ P)
    (c₁ : S₁.card = 2) (c₂ : S₂.card = 2) (hne : S₁ ≠ S₂) {g : α} (hg : g ∈ P) :
    g ∈ S₁ ∨ g ∈ S₂ := by
  by_contra hno
  rw [not_or] at hno
  have hc : (P.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg, hP]
  have sub : ∀ S : Finset α, S ⊆ P → g ∉ S → S ⊆ P.erase g := fun S hS hgS x hx =>
    Finset.mem_erase.2 ⟨fun e => hgS (e ▸ hx), hS hx⟩
  have e₁ := Finset.eq_of_subset_of_card_le (sub S₁ h₁ hno.1) (by rw [hc, c₁])
  have e₂ := Finset.eq_of_subset_of_card_le (sub S₂ h₂ hno.2) (by rw [hc, c₂])
  exact hne (e₁.trans e₂.symm)

/-- Two different two-element subsets `S₁`, `S₂` of a three-element set `P` tell the elements of
`P` apart: two elements of `P` lying in the same ones of `S₁`, `S₂` are equal.
See more: none printed; finite-set helper.

Catalogue: none; auxiliary to qt-def-pentagon-relation-pentagon-identity. -/
theorem eq_of_mem_iff {P S₁ S₂ : Finset α} (hP : P.card = 3) (h₁ : S₁ ⊆ P) (h₂ : S₂ ⊆ P)
    (c₁ : S₁.card = 2) (c₂ : S₂.card = 2) (hne : S₁ ≠ S₂) {g g' : α} (hg : g ∈ P)
    (hg' : g' ∈ P) (i₁ : g ∈ S₁ ↔ g' ∈ S₁) (i₂ : g ∈ S₂ ↔ g' ∈ S₂) : g = g' := by
  by_contra hgg
  have hc : ((P.erase g).erase g').card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hgg, hg'⟩),
      Finset.card_erase_of_mem hg, hP]
  have small : ∀ S : Finset α, S ⊆ P → S.card = 2 → g ∉ S → g' ∉ S → False :=
    fun S hS cS hgS hgS' => by
      have : S ⊆ (P.erase g).erase g' := fun x hx =>
        Finset.mem_erase.2 ⟨fun e => hgS' (e ▸ hx),
          Finset.mem_erase.2 ⟨fun e => hgS (e ▸ hx), hS hx⟩⟩
      have := Finset.card_le_card this
      omega
  have pair : ∀ S : Finset α, S.card = 2 → g ∈ S → g' ∈ S → S = {g, g'} := fun S cS hgS hgS' =>
    (Finset.eq_of_subset_of_card_le (Finset.insert_subset hgS (Finset.singleton_subset_iff.2 hgS'))
      (by rw [cS, Finset.card_pair hgg])).symm
  by_cases m₁ : g ∈ S₁ <;> by_cases m₂ : g ∈ S₂
  · exact hne ((pair S₁ c₁ m₁ (i₁.1 m₁)).trans (pair S₂ c₂ m₂ (i₂.1 m₂)).symm)
  · exact small S₂ h₂ c₂ m₂ (fun h => m₂ (i₂.2 h))
  · exact small S₁ h₁ c₁ m₁ (fun h => m₁ (i₁.2 h))
  · exact small S₁ h₁ c₁ m₁ (fun h => m₁ (i₁.2 h))

end ThreeSetPairs
