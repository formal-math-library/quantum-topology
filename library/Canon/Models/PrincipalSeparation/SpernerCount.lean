import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.EquivFin

open Finset

namespace PrincipalSeparation

/-- The doors of one labelled simplex: their number is odd exactly when every label occurs. -/
theorem card_doors_mod_two {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (hcard : Fintype.card α = Fintype.card β) (f : α → β) (b : β) :
    ((univ.filter fun j ↦ (univ.erase j).image f = univ.erase b).card : ZMod 2) =
      if univ.image f = univ then 1 else 0 := by
  split_ifs with h
  · have hs : Function.Surjective f := fun y ↦ by
      have hy : y ∈ univ.image f := h ▸ mem_univ y
      obtain ⟨x, -, hx⟩ := mem_image.1 hy
      exact ⟨x, hx⟩
    have hinj : Function.Injective f :=
      ((Fintype.bijective_iff_surjective_and_card f).2 ⟨hs, hcard⟩).1
    obtain ⟨a, ha⟩ := hs b
    have hD : (univ.filter fun j ↦ (univ.erase j).image f = univ.erase b) = {a} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      rw [image_erase hinj, h]
      constructor
      · intro he
        by_contra hne
        have hfj : f j ≠ b := fun hb ↦ hne (hinj (hb.trans ha.symm))
        have h1 : f j ∈ univ.erase b := mem_erase.2 ⟨hfj, mem_univ _⟩
        rw [← he] at h1
        exact (notMem_erase (f j) univ) h1
      · rintro rfl
        rw [ha]
    rw [hD, card_singleton, Nat.cast_one]
  ·
    by_cases hT : univ.image f = univ.erase b
    · have hαpos : 0 < Fintype.card α := by
        rw [hcard]
        exact Fintype.card_pos_iff.2 ⟨b⟩
      have hlt : (univ.image f).card < (univ : Finset α).card := by
        rw [hT, card_erase_of_mem (mem_univ b), card_univ, card_univ, hcard]
        omega
      obtain ⟨j₁, -, j₂, -, hne, heq⟩ :=
        exists_ne_map_eq_of_card_lt_of_maps_to hlt fun x _ ↦ mem_image_of_mem f (mem_univ x)
      have himg : (univ.erase j₁).image f = univ.image f := by
        refine Subset.antisymm (image_subset_image (erase_subset _ _)) fun y hy ↦ ?_
        obtain ⟨x, -, rfl⟩ := mem_image.1 hy
        by_cases hx : x = j₁
        · subst hx
          exact mem_image.2 ⟨j₂, mem_erase.2 ⟨hne.symm, mem_univ _⟩, heq.symm⟩
        · exact mem_image.2 ⟨x, mem_erase.2 ⟨hx, mem_univ _⟩, rfl⟩
      have hinjOn : Set.InjOn f (univ.erase j₁ : Finset α) := by
        refine card_image_iff.1 ?_
        rw [himg, hT, card_erase_of_mem (mem_univ _), card_erase_of_mem (mem_univ _), card_univ,
          card_univ, hcard]
      have hD : (univ.filter fun j ↦ (univ.erase j).image f = univ.erase b) = {j₁, j₂} := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · intro he
          by_contra hj
          push Not at hj
          have hfj : f j ∈ (univ.erase j).image f := by
            rw [he, ← hT]
            exact mem_image_of_mem f (mem_univ j)
          obtain ⟨j', hj', hfj'⟩ := mem_image.1 hfj
          have hj'j : j' ≠ j := (mem_erase.1 hj').1
          by_cases h1 : j' = j₁
          · subst h1
            exact hj.2 (hinjOn (mem_erase.2 ⟨hj.1, mem_univ _⟩)
              (mem_erase.2 ⟨hne.symm, mem_univ _⟩) (hfj'.symm.trans heq))
          · exact hj'j (hinjOn (mem_erase.2 ⟨h1, mem_univ _⟩)
              (mem_erase.2 ⟨hj.1, mem_univ _⟩) hfj')
        · have hsub : ∀ j, j = j₁ ∨ j = j₂ → (univ.erase j).image f = univ.image f := by
            rintro j (rfl | rfl)
            · exact himg
            · refine Subset.antisymm (image_subset_image (erase_subset _ _)) fun y hy ↦ ?_
              obtain ⟨x, -, rfl⟩ := mem_image.1 hy
              by_cases hx : x = j
              · subst hx
                exact mem_image.2 ⟨j₁, mem_erase.2 ⟨hne, mem_univ _⟩, heq⟩
              · exact mem_image.2 ⟨x, mem_erase.2 ⟨hx, mem_univ _⟩, rfl⟩
          intro hj
          rw [hsub j hj, hT]
      rw [hD, card_pair hne]
      rfl
    · have hD : (univ.filter fun j ↦ (univ.erase j).image f = univ.erase b) = ∅ := by
        refine filter_eq_empty_iff.2 fun j _ he ↦ ?_
        have hsub : univ.erase b ⊆ univ.image f := he ▸ image_subset_image (erase_subset _ _)
        have hb : b ∉ univ.image f := fun hb ↦ h (eq_univ_of_forall fun y ↦ by
          by_cases hy : y = b
          · exact hy ▸ hb
          · exact hsub (mem_erase.2 ⟨hy, mem_univ y⟩))
        refine hT (Subset.antisymm (fun y hy ↦ mem_erase.2 ⟨?_, mem_univ y⟩) hsub)
        rintro rfl
        exact hb hy
      rw [hD, card_empty, Nat.cast_zero]

end PrincipalSeparation
