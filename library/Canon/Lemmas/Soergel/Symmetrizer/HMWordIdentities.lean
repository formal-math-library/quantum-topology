/-
The braid identities of the rules of Hogancamp and Mellit, for the words of the pairs.
-/
import Canon.Lemmas.Soergel.Symmetrizer.HMWords
import Canon.Lemmas.Soergel.Symmetrizer.HMRules

/-!
# The words of the pairs satisfy the identities of the rules

The rules of the induction of Hogancamp and Mellit are derived in
`Canon.Lemmas.Soergel.Symmetrizer.HMRules` for a family of words that satisfies the identities
`Soergel.Symmetrizer.HMWordIdentities`. The words `Garside.hmWord v w` satisfy them
(`Soergel.Symmetrizer.hmWordIdentities`): each field is one of the identities between the braids
of these words, with the words that it asks for written out.

With `l` ones in both sequences, `m` zeros in `v`, `n` zeros in `w`, `X a p q` the word
`Garside.blockCrossingWord a p q` of a crossing of cables, and `B`, `A` the words
`Garside.hmUnsortWord w`, `Garside.hmSortWord v`:

* for `(v1, w0)` the conjugating words are `X (l + 1) (n + 1) m` and the inverse of
  `X (l + 1) n m`, and the word in the middle is `B A X l (n + 1) m`;
* for `(v0, w0)` the conjugating word is the inverse of `σ_{l+m+n} ⋯ σ_{l+m+1}`, and the two
  words around the generator of the last two strands are
  `X l n (m + 1) B A (σ_{l+m+n-1} ⋯ σ_{l+m})⁻¹` and `σ_{l+m+n-1} ⋯ σ_l`; for `(0v, 0w)` they are
  `σ_{l+m} ⋯ σ_{l+m+n-1}` and `X l (n + 1) m B A`, and the last conjugation is by
  `σ_{l+m-1} ⋯ σ_l`.
-/

namespace Soergel

namespace Symmetrizer

open Garside Braid

/-- A letter of the inverse word has the index of a letter of the word. -/
theorem exists_fst_eq_of_mem_inv {u : List (ℕ × Bool)} {x : ℕ × Bool}
    (hx : x ∈ Symmetrizer.inv u) : ∃ y ∈ u, y.1 = x.1 := by
  obtain ⟨y, hy, rfl⟩ := mem_invWord.1 hx
  exact ⟨y, hy, rfl⟩

/-- **The words of the pairs of Hogancamp and Mellit satisfy the identities of the rules.** -/
theorem hmWordIdentities : HMWordIdentities hmWord where
  bound v w hvw x hx := by
    have := (mem_hmWord hvw hx).1
    omega
  nil_left n := by rw [hmWord_nil_replicate_false, evalWord_nil]
  nil_right m := by rw [hmWord_replicate_false_nil, evalWord_nil]
  tt v w _ := by rw [hmWord_append_true_true]
  ft v w h := by
    rw [← mk_word, ← mk_word]
    exact mk_word_hmWord_append_false_true (by simpa using h) le_rfl
  tf v w h := by
    have hvw : w.count true = v.count true + 1 := by simpa using h.symm
    have hv := List.count_true_add_count_false v
    have hw := List.count_true_add_count_false w
    refine ⟨blockCrossingWord (v.count true + 1) (w.count false + 1) (v.count false),
      Symmetrizer.inv (blockCrossingWord (v.count true + 1) (w.count false) (v.count false)),
      hmUnsortWord w ++ hmSortWord v ++
        blockCrossingWord (v.count true) (w.count false + 1) (v.count false), ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have := (mem_blockCrossingWord hx).1
      omega
    · intro x hx
      obtain ⟨y, hy, hyx⟩ := exists_fst_eq_of_mem_inv hx
      have := (mem_blockCrossingWord hy).1
      omega
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · have := (mem_hmUnsortWord hx).1
          omega
        · have := (mem_hmSortWord hx).1
          omega
      · have := (mem_blockCrossingWord hx).2.1
        omega
    · rw [← mk_word, ← mk_word, hvw]
      exact mk_word_hmWord_append_true_false _ hvw
    · rw [← mk_word, ← mk_word]
      exact mk_word_hmWord_true_cons_conj w (by omega)
  ff v w hvw _ := by
    have hv := List.count_true_add_count_false v
    have hw := List.count_true_add_count_false w
    have hN : v.length + 1 + w.count false - 1 = v.count true + v.count false + w.count false := by
      omega
    refine ⟨Symmetrizer.inv (fallingNat (v.count true + v.count false + 1) (w.count false) true),
      blockCrossingWord (v.count true) (w.count false) (v.count false + 1) ++
        hmUnsortWord w ++ hmSortWord v ++
        risingNat (v.count true + v.count false) (w.count false) false,
      fallingNat (v.count true + v.count false) (w.count false) true ++
        fallingNat (v.count true) (v.count false) true,
      risingNat (v.count true + v.count false) (w.count false) true,
      blockCrossingWord (v.count true) (w.count false + 1) (v.count false) ++
        hmUnsortWord w ++ hmSortWord v,
      fallingNat (v.count true) (v.count false) true, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, hyx⟩ := exists_fst_eq_of_mem_inv hx
      rw [fallingNat_true] at hy
      have := (mem_descWord.1 hy).1
      omega
    · intro x hx
      rw [fallingNat_true] at hx
      exact (mem_descWord.1 hx).1
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · rcases List.mem_append.1 hx with hx | hx
          · have := (mem_blockCrossingWord hx).2.1
            omega
          · have := (mem_hmUnsortWord hx).1
            omega
        · have := (mem_hmSortWord hx).1
          omega
      · rw [risingNat_false] at hx
        obtain ⟨y, hy, hyx⟩ := exists_fst_eq_of_mem_inv hx
        have := (mem_descWord.1 hy).2.1
        omega
    · intro x hx
      rw [fallingNat_true, fallingNat_true] at hx
      rcases List.mem_append.1 hx with hx | hx
      · have := (mem_descWord.1 hx).2.1
        omega
      · have := (mem_descWord.1 hx).2.1
        omega
    · intro x hx
      rw [risingNat_true] at hx
      have := (mem_ascWord.1 hx).2.1
      omega
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · have := (mem_blockCrossingWord hx).2.1
          omega
        · have := (mem_hmUnsortWord hx).1
          omega
      · have := (mem_hmSortWord hx).1
        omega
    · rw [hN, ← mk_word, ← mk_word, mk_word_hmWord_append_false_false hvw (by omega),
        mk_word, mk_word]
      have key := mk_word_append_fallingNat_conj (N := v.length + 1 + w.count false + 1)
        (blockCrossingWord (v.count true) (w.count false) (v.count false + 1) ++
          hmUnsortWord w ++ hmSortWord v) (a := v.count true) (j := v.count false)
        (k := w.count false) (by omega)
      rw [mk_word, mk_word] at key
      rw [evalWord_append, evalWord_append, key]
      simp only [evalWord_append, evalWord_invWord, inv_inv, mul_assoc]
    · rw [← mk_word, ← mk_word]
      exact mk_word_hmWord_true_cons_true_cons hvw (by omega)
    · rw [hN, ← mk_word, ← mk_word]
      exact mk_word_hmWord_false_cons_false_cons hvw (by omega)
    · rw [← mk_word, ← mk_word, mk_word_hmWord_true_cons_true_cons_conj hvw (by omega),
        mk_word, mk_word, evalWord_append, evalWord_append, evalWord_append, evalWord_append,
        ← mk_word _ (_ ++ _), mk_word_hmWord_true_cons_true_cons hvw (by omega), mk_word]
  zeros m n := by
    have hv : (List.replicate m false).count true = 0 := List.count_eq_zero.2 (by simp)
    have hw : (List.replicate n false).count true = 0 := List.count_eq_zero.2 (by simp)
    have hvw : (List.replicate m false).count true = (List.replicate n false).count true := by
      rw [hv, hw]
    have h1 := mk_word_hmWord_false_cons_false_cons (N := m + 1 + n + 1) hvw (by simp)
    have h2 := mk_word_hmWord_true_cons_true_cons_conj (N := m + 1 + n) hvw (by simp)
    simp only [hv, List.count_replicate_self, Nat.zero_add] at h1 h2
    refine ⟨risingNat m n true,
      blockCrossingWord 0 (n + 1) m ++ hmUnsortWord (List.replicate n false) ++
        hmSortWord (List.replicate m false),
      fallingNat 0 m true, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [risingNat_true] at hx
      have := (mem_ascWord.1 hx).2.1
      omega
    · intro x hx
      rw [hmSortWord_replicate_false, hmUnsortWord_replicate_false, List.append_nil,
        List.append_nil] at hx
      have := (mem_blockCrossingWord hx).2.1
      omega
    · rw [← mk_word, ← mk_word, List.replicate_succ, List.replicate_succ, h1,
        show m + 1 + n - 1 = m + n by omega]
    · rw [← mk_word, ← mk_word]
      exact h2

end Symmetrizer

end Soergel
