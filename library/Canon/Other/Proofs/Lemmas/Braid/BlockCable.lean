import Canon.Other.Proofs.Lemmas.Braid.Word.NatLetters

/-!
# The block cable of a braid word

A block of parallels in place of the strand at each position: the sizes of the blocks are given at
the top of the word and travel with the strands, and each letter becomes the grid of crossings of
its two blocks, all with its sign.

## Main definitions

* `Canon.BraidWord.blockLetters`: the letters of the block cable.
* `Canon.BraidWord.blockCable`: the block cable as a word.
-/

noncomputable section

namespace Canon.BraidWord

open BraidGroup CableFormula Finset

variable {n : ℕ}

/-- The first position of the block in place of `p`. -/
def blockStart (s : Fin n → ℕ) (p : Fin n) : ℕ := ∑ q ∈ Iio p, s q

/-- The letters of the crossings of the two blocks at a letter. -/
def blockGrid (s : Fin n → ℕ) (a : Fin (n - 1) × Bool) : List (ℕ × Bool) :=
  ((gridLetters (s (left a.1)) (s (right a.1))).map (·, a.2)).map
    (Prod.map (blockStart s (left a.1) + ·) id)

/-- The letters of the block cable of a word with blocks of sizes `s` at its top. -/
def blockLetters : BraidWord n → (Fin n → ℕ) → List (ℕ × Bool)
  | [], _ => []
  | a :: w, s => blockGrid s a ++ blockLetters w (s ∘ Equiv.swap (left a.1) (right a.1))

/-- The block cable of a word with blocks of sizes `s` at its top. -/
def blockCable (w : BraidWord n) (s : Fin n → ℕ) : BraidWord (∑ p, s p) :=
  toWord _ (blockLetters w s)

@[simp] theorem blockLetters_nil (s : Fin n → ℕ) : blockLetters [] s = [] := rfl

theorem blockLetters_cons (a : Fin (n - 1) × Bool) (w : BraidWord n) (s : Fin n → ℕ) :
    blockLetters (a :: w) s =
      blockGrid s a ++ blockLetters w (s ∘ Equiv.swap (left a.1) (right a.1)) :=
  rfl

/-- The block cable of a product. -/
theorem blockLetters_append : ∀ (u v : BraidWord n) (s : Fin n → ℕ),
    blockLetters (u ++ v : BraidWord n) s =
      blockLetters u s ++ blockLetters v (s ∘ toPerm (ofWord u))
  | [], v, s => by
    rw [ofWord_nil, map_one]
    rfl
  | a :: u, v, s => by
    rw [List.cons_append, blockLetters_cons, blockLetters_cons, blockLetters_append u v,
      List.append_assoc, toPerm_ofWord_cons, Equiv.Perm.coe_mul, Function.comp_assoc]

theorem add_le_sum (s : Fin n → ℕ) (p : Fin n) : blockStart s p + s p ≤ ∑ q, s q := by
  rw [blockStart, add_comm, ← Finset.sum_insert (show p ∉ Iio p by simp)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem blockStart_right (s : Fin n → ℕ) (i : Fin (n - 1)) :
    blockStart s (right i) = blockStart s (left i) + s (left i) := by
  have h : Iio (right i) = insert (left i) (Iio (left i)) := by
    ext p
    simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, left, right]
    simp
    omega
  rw [blockStart, blockStart, h, Finset.sum_insert (by simp), add_comm]

/-- The exchange of two neighbouring places moves no other block. -/
theorem blockStart_comp_swap (s : Fin n → ℕ) (i : Fin (n - 1)) {p : Fin n} (hp : p ≠ right i) :
    blockStart (s ∘ Equiv.swap (left i) (right i)) p = blockStart s p := by
  refine Finset.sum_equiv (Equiv.swap (left i) (right i)) (fun q => ?_) fun q _ => rfl
  simp only [Finset.mem_Iio, Equiv.swap_apply_def]
  split_ifs <;> simp only [ne_eq, Fin.ext_iff, Fin.lt_def, left, right] at * <;> omega

theorem sum_comp_swap (s : Fin n → ℕ) (i : Fin (n - 1)) :
    ∑ p, (s ∘ Equiv.swap (left i) (right i)) p = ∑ p, s p :=
  Equiv.sum_comp (Equiv.swap (left i) (right i)) s

theorem add_two_le_of_mem_blockGrid {s : Fin n → ℕ} {a : Fin (n - 1) × Bool} {b : ℕ × Bool}
    (hb : b ∈ blockGrid s a) : b.1 + 2 ≤ ∑ p, s p := by
  simp only [blockGrid, List.mem_map] at hb
  obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := hb
  have h1 := add_two_le_of_mem_gridLetters hi
  have h2 := add_le_sum s (right a.1)
  rw [blockStart_right] at h2
  simp only [Prod.map_fst]
  omega

theorem add_two_le_of_mem_blockLetters : ∀ {w : BraidWord n} {s : Fin n → ℕ} {b : ℕ × Bool},
    b ∈ blockLetters w s → b.1 + 2 ≤ ∑ p, s p
  | a :: w, s, b, hb => by
    rcases List.mem_append.1 hb with hb | hb
    · exact add_two_le_of_mem_blockGrid hb
    · exact (add_two_le_of_mem_blockLetters hb).trans (sum_comp_swap s a.1).le

theorem natLetters_blockCable (w : BraidWord n) (s : Fin n → ℕ) :
    natLetters (blockCable w s) = blockLetters w s :=
  natLetters_toWord fun _ => add_two_le_of_mem_blockLetters

end Canon.BraidWord

end
