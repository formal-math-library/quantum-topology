import Canon.Lemmas.Soergel.Singular.CableModel
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LevelMove

/-!
# The slots of a coloured letter

The colours of the strands divide the indices into intervals, the slots of a cable. In the middle of
a letter, only the indices of one interval have changed their slot.

## Main results

* `WebsterWilliamson.intervals_colourStarts_eq_iff`: the intervals are the slots of the cable.
* `WebsterWilliamson.cableBlock_levelColours`: the slots in the middle of a letter.
-/

open Soergel Braid

namespace WebsterWilliamson

variable {n N : ℕ} {μ : Fin n → ℕ} (hN : ∑ a, μ a = N)

theorem exists_val_eq (x : Fin N) : ∃ i < μ (cableBlock μ hN x),
    (x : ℕ) = ∑ r ∈ Finset.Iio (cableBlock μ hN x), μ r + i := by
  obtain ⟨⟨a, i⟩, rfl⟩ := (cableSlot μ hN (.refl _)).surjective x
  rw [cableBlock, Equiv.symm_apply_apply]
  refine ⟨i, i.2, (cableSlot_val ..).trans ?_⟩
  rw [cableOffset]
  congr 1
  refine Finset.sum_nbij (fun k ↦ Fin.castLE a.2.le k) (fun k _ ↦ Finset.mem_Iio.2 k.2)
    (fun k _ l _ h ↦ Fin.castLE_injective _ h) (fun r hr ↦ ?_) fun _ _ ↦ rfl
  exact ⟨⟨r, Fin.lt_def.1 (by simpa using hr)⟩, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩

omit hN in
theorem sum_Iio_add_le {r s : Fin n} (h : r < s) :
    ∑ t ∈ Finset.Iio r, μ t + μ r ≤ ∑ t ∈ Finset.Iio s, μ t := by
  rw [← sum_Iic]
  exact Finset.sum_le_sum_of_subset fun t ht ↦ Finset.mem_Iio.2 ((Finset.mem_Iic.1 ht).trans_lt h)

theorem le_cableBlock_iff {s : Fin n} {x : Fin N} :
    s ≤ cableBlock μ hN x ↔ ∑ r ∈ Finset.Iio s, μ r ≤ (x : ℕ) := by
  obtain ⟨i, hi, hx⟩ := exists_val_eq hN x
  refine ⟨fun h ↦ ((Finset.sum_le_sum_of_subset (Finset.Iio_subset_Iio h)).trans
    (Nat.le_add_right _ _)).trans_eq hx.symm, fun h ↦ ?_⟩
  by_contra! h'
  have := sum_Iio_add_le (μ := μ) h'
  omega

/-- A slot of the cable is an interval. -/
theorem cableBlock_eq_iff {s : Fin n} {x : Fin N} : cableBlock μ hN x = s ↔
    ∑ r ∈ Finset.Iio s, μ r ≤ (x : ℕ) ∧ (x : ℕ) < ∑ r ∈ Finset.Iio s, μ r + μ s := by
  obtain ⟨i, hi, hx⟩ := exists_val_eq hN x
  refine ⟨?_, fun h ↦ ((le_cableBlock_iff hN).2 h.1).eq_of_not_lt' fun h' ↦ ?_⟩
  · rintro rfl
    omega
  · have := sum_Iio_add_le (μ := μ) h'
    omega

/-- The intervals of the colours are the slots of the cable. -/
theorem intervals_colourStarts_eq_iff {x y : Fin N} :
    intervals (colourStarts μ) x = intervals (colourStarts μ) y ↔
      cableBlock μ hN x = cableBlock μ hN y := by
  rw [intervals_eq_iff]
  refine ⟨fun h ↦ eq_of_forall_le_iff fun s ↦ ?_, ?_⟩
  · rw [le_cableBlock_iff, le_cableBlock_iff]
    exact h _ ⟨s, rfl⟩
  · rintro h _ ⟨s, rfl⟩
    exact (le_cableBlock_iff hN).symm.trans (h ▸ le_cableBlock_iff hN)

section Letter

open BraidGroup

variable {j : Fin (n - 1)} {i : ℕ}

/-- The colours in the middle of a letter are the same from both sides. -/
theorem levelColours_adjSwap : levelColours (μ ∘ adjSwap n j) j i = levelColours μ j i := by
  funext s
  by_cases hl : s = lo n j
  · rw [hl, levelColours_lo, levelColours_lo]
  by_cases hh : s = hi n j
  · rw [hh, levelColours_hi, levelColours_hi, Singular.colour_swap_lo, Singular.colour_swap_hi,
      add_comm]
  · rw [levelColours_of_ne _ _ _ hl hh, levelColours_of_ne _ _ _ hl hh, Function.comp_apply,
      Singular.adjSwap_apply_of_ne j hl hh]

include hN in
/-- The colours in the middle of a letter have the same sum. -/
theorem sum_univ_levelColours (h : i ≤ μ (lo n j) + μ (hi n j)) :
    ∑ a, levelColours μ j i a = N := by
  have hl : lo n j ∈ Finset.univ.erase (hi n j) :=
    Finset.mem_erase.2 ⟨lo_ne_hi n j, Finset.mem_univ _⟩
  have h' : ∑ r ∈ (Finset.univ.erase (hi n j)).erase (lo n j), levelColours μ j i r =
      ∑ r ∈ (Finset.univ.erase (hi n j)).erase (lo n j), μ r := Finset.sum_congr rfl fun r hr ↦
    levelColours_of_ne _ _ _ (Finset.ne_of_mem_erase hr)
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr))
  rw [← hN, ← Finset.add_sum_erase _ _ (Finset.mem_univ (hi n j)), ← Finset.add_sum_erase _ _ hl,
    ← Finset.add_sum_erase _ μ (Finset.mem_univ (hi n j)), ← Finset.add_sum_erase _ μ hl,
    levelColours_lo, levelColours_hi, h']
  omega

/-- In the middle of a letter, an index has the same slot as before it, or it has moved from the
lower slot of the letter to the upper one. -/
theorem cableBlock_levelColours {ν : Fin n → ℕ} (hν : ν = levelColours μ j i)
    (hN' : ∑ a, ν a = N) (h : i ≤ μ (lo n j)) (x : Fin N) :
    cableBlock ν hN' x = cableBlock μ hN x ∨
      cableBlock μ hN x = lo n j ∧ cableBlock ν hN' x = hi n j := by
  subst hν
  have h₀ {s : Fin n} (hs : s ≠ hi n j) : s ≤ cableBlock (levelColours μ j i) hN' x ↔
      s ≤ cableBlock μ hN x := by
    rw [le_cableBlock_iff, le_cableBlock_iff, sum_levelColours (by omega) hs]
  have h₁ (hx : hi n j ≤ cableBlock μ hN x) : hi n j ≤ cableBlock (levelColours μ j i) hN' x := by
    rw [le_cableBlock_iff, sum_Iio_hi] at hx ⊢
    rw [sum_levelColours (by omega) (lo_ne_hi n j), levelColours_lo]
    omega
  generalize cableBlock μ hN x = s at *
  generalize cableBlock (levelColours μ j i) hN' x = t at *
  by_cases h₂ : hi n j ≤ t ∧ ¬ hi n j ≤ s
  · have ht : t = hi n j := by
      by_contra ht
      exact h₂.2 (h₂.1.trans ((h₀ ht).1 le_rfl))
    have hs : lo n j ≤ s := (h₀ (lo_ne_hi n j)).1 (ht ▸ Fin.le_def.2 (Nat.le_succ _))
    have hs' : s ≤ lo n j := Fin.le_def.2 (Nat.lt_succ_iff.1 (Fin.lt_def.1 (not_le.1 h₂.2)))
    exact .inr ⟨le_antisymm hs' hs, ht⟩
  · refine .inl (eq_of_forall_le_iff fun u ↦ ?_)
    obtain rfl | hu := eq_or_ne u (hi n j)
    · exact ⟨fun h ↦ not_not.1 fun h' ↦ h₂ ⟨h, h'⟩, h₁⟩
    · exact h₀ hu

end Letter

end WebsterWilliamson
