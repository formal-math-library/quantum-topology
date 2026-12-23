/-
Moving the smallest letter across a word, by the Hecke algebra acting on words.
-/
import Canon.Lemmas.Hecke.ShiftOne
import Canon.Lemmas.KazhdanWenzl.WordComoduleTower

/-!
# Moving a letter across a word

The Hecke algebra with the parameter `q ^ 2` acts on the words in `n` letters. The product
`T_(m-1) ⋯ T_0` of the generators moves the first letter of a word of length `m + 1` to the end.
When this letter is the smallest one, the result is a multiple of a single word.

* `Published5.wordRep_braidElt_cons`: the word `a w` goes to a multiple of the word `w a`.
* `Published5.wordRep_braidElt_cons_perm`: the multiple is `q ^ (n + 1)` when every letter occurs
  once in `w`.
-/

universe u

namespace Published5

open QuantumGroup.OqSL HeckeAlgebraB HeckeAlgebraB.TensorRep

variable {k : Type u} [Field k] (q : kˣ) {n : ℕ}

/-- On a word with letters `a ≤ b` at two positions, the exchange operator is the exchange times
`q ^ 2` if `a = b` and times `q` if `a < b`. -/
theorem op_bas_of_le {P : Type*} [DecidableEq P] (u v : P) (f : P → Fin n) (h : f u ≤ f v) :
    op ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) u v (bas f) =
      (if f u = f v then (q : k) ^ 2 else (q : k)) • bas (f ∘ Equiv.swap u v) := by
  rw [op_bas]
  rcases h.eq_or_lt with h | h
  · have hf : f ∘ Equiv.swap u v = f := by
      funext p
      rcases eq_or_ne p u with rfl | hu
      · simp [h]
      · rcases eq_or_ne p v with rfl | hv
        · simp [h]
        · simp [Equiv.swap_apply_of_ne_of_ne hu hv]
    rw [hf, if_pos h, h, alpha_self, beta_self, zero_smul, add_zero]
  · rw [if_neg h.ne, alpha_of_lt _ _ h, beta_of_lt _ h, zero_smul, zero_add]

/-- **Moving the smallest letter across a word.** The product of the generators sends the word
`a w`, for a letter `a` that is at most all letters of `w`, to the word `w a`, times `q ^ 2` for
each letter of `w` equal to `a` and times `q` for each other letter. -/
theorem wordRep_braidElt_cons (a : Fin n) : ∀ (m : ℕ) (w : Fin m → Fin n), (∀ i, a ≤ w i) →
    wordRep q n (m + 1) (braidElt ((q : k) ^ 2 - 1) ((q : k) ^ 2) m)
        (bas (Fin.cons a w : Fin (m + 1) → Fin n)) =
      (∏ i, if a = w i then (q : k) ^ 2 else (q : k)) • bas (Fin.snoc w a : Fin (m + 1) → Fin n)
  | 0, w, _ => by
    have h : (Fin.cons a w : Fin 1 → Fin n) = Fin.snoc w a := by
      funext i
      obtain rfl : i = 0 := Fin.ext (by omega)
      rfl
    rw [braidElt_zero, map_one, Finset.univ_eq_empty, Finset.prod_empty, one_smul, h]
    rfl
  | m + 1, w, hw => by
    obtain ⟨⟨b, w⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (m + 1) => Fin n).surjective w
    change ∀ i, a ≤ (Fin.snoc w b : Fin (m + 1) → Fin n) i at hw
    change wordRep q n (m + 2) _ (bas (Fin.cons a (Fin.snoc w b : Fin (m + 1) → Fin n) :
      Fin (m + 2) → Fin n)) = (∏ i, if a = (Fin.snoc w b : Fin (m + 1) → Fin n) i then _ else _) •
        bas (Fin.snoc (Fin.snoc w b : Fin (m + 1) → Fin n) a : Fin (m + 2) → Fin n)
    have h1 : ∀ i, a ≤ w i := fun i => by simpa using hw i.castSucc
    have h2 : a ≤ b := by simpa using hw (Fin.last m)
    have h3 : (bas (Fin.cons a (Fin.snoc w b : Fin (m + 1) → Fin n) : Fin (m + 2) → Fin n) :
        (Fin (m + 2) → Fin n) →₀ k) = app (m + 1) b (bas (Fin.cons a w : Fin (m + 1) → Fin n)) := by
      rw [app_bas, Fin.cons_snoc_eq_snoc_cons]
    have h4 := op_bas_of_le q (posL (n := m + 2) ⟨m, by omega⟩) (posR (n := m + 2) ⟨m, by omega⟩)
      (Fin.snoc (Fin.snoc w a : Fin (m + 1) → Fin n) b : Fin (m + 2) → Fin n)
    have e1 : posL (n := m + 2) ⟨m, by omega⟩ = (Fin.last m).castSucc := rfl
    have e2 : posR (n := m + 2) ⟨m, by omega⟩ = Fin.last (m + 1) := rfl
    rw [e1, e2, snoc_snoc_comp_swap, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last] at h4
    rw [braidElt_succ, map_mul, Module.End.mul_apply, h3, rep_incl_app,
      wordRep_braidElt_cons a m w h1, map_smul, map_smul, app_bas, rep_T, e1, e2, h4 h2, smul_smul,
      Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Moving the smallest letter across a word in which every letter occurs once. -/
theorem wordRep_braidElt_cons_perm {a : Fin n} (ha : ∀ b, a ≤ b) {w : Fin n → Fin n}
    (hw : Function.Injective w) :
    wordRep q n (n + 1) (braidElt ((q : k) ^ 2 - 1) ((q : k) ^ 2) n)
        (bas (Fin.cons a w : Fin (n + 1) → Fin n)) =
      (q : k) ^ (n + 1) • bas (Fin.snoc w a : Fin (n + 1) → Fin n) := by
  rw [wordRep_braidElt_cons q a n w fun i => ha (w i)]
  congr 1
  have hb : Function.Bijective w := Finite.injective_iff_bijective.1 hw
  rw [hb.prod_comp fun b => if a = b then (q : k) ^ 2 else (q : k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), if_pos rfl]
  rw [Finset.prod_congr rfl fun b hb => if_neg (Finset.ne_of_mem_erase hb).symm, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin, ← pow_add]
  congr 1
  have := a.isLt
  omega

end Published5
