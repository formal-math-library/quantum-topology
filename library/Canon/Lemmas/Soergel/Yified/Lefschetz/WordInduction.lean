/-
An induction principle for braid words from a skein relation and the Markov moves.
-/
import Canon.Lemmas.Braid.WordInduction

/-!
# Induction on braid words through crossing changes

A property of braid words that depends only on the braid, is invariant under rotation of the
word, passes to a split strand and to a stabilisation, and passes, for a word `w` that has it,
between the two signs of a letter put in front of `w`, holds for every word.

The proof is an induction on the number of strands and on the words of indices. When the words
with fewer letters have the property, it depends only on the sequence of indices, so by
`Braid.forall_list_of_count_last_le_one` it is enough to know it for positive words that use the
last generator at most once, which come from one strand less.

## Main results

* `Braid.word_induction`: the induction principle.
-/

namespace Braid

variable {P : ∀ n : ℕ, List (Fin (n - 1) × Bool) → Prop}

/-- Rotation of any number of letters. -/
theorem rotate_append_of_rotate (hrot : ∀ n a w, P n (a :: w) → P n (w ++ [a])) {n : ℕ} :
    ∀ u v : List (Fin (n - 1) × Bool), P n (u ++ v) → P n (v ++ u)
  | [], v, h => by simpa using h
  | a :: u, v, h => by
    have h1 := rotate_append_of_rotate hrot u (v ++ [a]) (by simpa using hrot n a _ h)
    simpa using h1

/-- A word has the property with another word of the same indices, as soon as the words of their
proper sublists have it. -/
theorem of_map_fst_eq (hrot : ∀ n a w, P n (a :: w) → P n (w ++ [a]))
    (hskein : ∀ n i e w, P n w → P n ((i, e) :: w) → P n ((i, !e) :: w)) {n : ℕ}
    {s : List (Fin (n - 1))}
    (hdel : ∀ w : List (Fin (n - 1) × Bool),
      (w.map Prod.fst).Sublist s → w.map Prod.fst ≠ s → P n w) :
    ∀ v u v' : List (Fin (n - 1) × Bool), (u ++ v).map Prod.fst = s →
      v'.map Prod.fst = v.map Prod.fst → P n (u ++ v) → P n (u ++ v') := by
  intro v
  induction v with
  | nil =>
    intro u v' _ hv h
    rw [List.map_eq_nil_iff.1 hv]
    exact h
  | cons x v ih =>
    rintro u (_ | ⟨y, v'⟩) hs hv h
    · simp at hv
    simp only [List.map_cons, List.cons.injEq] at hv
    have hy : P n (u ++ y :: v) := by
      have h1 : P n (x :: (v ++ u)) := rotate_append_of_rotate hrot u (x :: v) h
      obtain ⟨i, e⟩ := x
      obtain ⟨j, f⟩ := y
      obtain rfl : j = i := hv.1
      have h2 : P n ((j, f) :: (v ++ u)) := by
        by_cases hf : f = e
        · exact hf ▸ h1
        · rw [Bool.eq_not_of_ne hf]
          have hrest : P n (u ++ v) := by
            refine hdel _ (hs ▸ ?_) fun e' => ?_
            · exact ((List.Sublist.refl u).append (List.sublist_cons_self _ v)).map _
            · have := congrArg List.length (hs.trans e'.symm)
              simp at this
          exact hskein n j e _ (rotate_append_of_rotate hrot u v hrest) h1
      exact rotate_append_of_rotate hrot ((j, f) :: v) u h2
    simpa using ih (u ++ [y]) v' (by simpa [hv.1] using hs) hv.2 (by simpa using hy)

/-- **Induction on braid words.** A property of words that depends only on the braid, is
invariant under rotation, passes between the signs of a first letter when the rest has it, and
passes to a split strand and to a stabilisation holds for every word. -/
theorem word_induction (hzero : P 0 [])
    (heq : ∀ n w w', BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w') →
      P n w → P n w')
    (hrot : ∀ n a w, P n (a :: w) → P n (w ++ [a]))
    (hskein : ∀ n i e w, P n w → P n ((i, e) :: w) → P n ((i, !e) :: w))
    (hadd : ∀ n w, P n w →
      P (n + 1) (w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2)))
    (hstab : ∀ (n : ℕ) (hn : 0 < n) w e, P n w →
      P (n + 1) (((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), e) ::
        w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2))) :
    ∀ n w, P n w := by
  intro n
  induction n with
  | zero =>
    rintro (_ | ⟨⟨i, e⟩, w⟩)
    · exact hzero
    · exact i.elim0
  | succ n ihn =>
    intro w
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun x _ => by
        have := x.1.isLt
        omega
      exact hadd 0 [] (ihn [])
    suffices H : ∀ v : List (Fin (n + 1 - 1)), ∀ x : List (Fin (n + 1 - 1) × Bool),
        x.map Prod.fst = v → P (n + 1) x from H _ w rfl
    have change : ∀ (v : List (Fin (n + 1 - 1))) (x : List (Fin (n + 1 - 1) × Bool)),
        (∀ u : List (Fin (n + 1 - 1)), u.Sublist v → u ≠ v → ∀ y, y.map Prod.fst = u →
          P (n + 1) y) →
        x.map Prod.fst = v → P (n + 1) x →
        ∀ y : List (Fin (n + 1 - 1) × Bool), y.map Prod.fst = v → P (n + 1) y := by
      intro v x hu hx h y hy
      simpa using of_map_fst_eq hrot hskein (s := v) (fun z hz hne => hu _ hz hne z rfl) x [] y
        (by simpa using hx) (hy.trans hx.symm) (by simpa using h)
    refine forall_list_of_count_last_le_one _ (fun v => ?_) fun x x' hxx hx' hdel => ?_
    · induction hL : v.length using Nat.strong_induction_on generalizing v with
      | _ L ihL =>
        intro hv
        let a : Fin (n + 1 - 1) := ⟨n - 1, by omega⟩
        have lift : ∀ l : List (Fin (n + 1 - 1)), a ∉ l → ∃ w₀ : List (Fin (n - 1) × Bool),
            (l.map fun i => (i, true))
              = w₀.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2) := by
          intro l
          induction l with
          | nil => exact fun _ => ⟨[], rfl⟩
          | cons i l ih =>
            intro hni
            simp only [List.mem_cons, not_or] at hni
            obtain ⟨w₀, hw₀⟩ := ih hni.2
            have hi : i.val < n - 1 := by
              have h1 : i.val ≠ n - 1 := fun e => hni.1 (Fin.ext e.symm)
              omega
            refine ⟨(⟨i.val, hi⟩, true) :: w₀, ?_⟩
            rw [List.map_cons, List.map_cons, hw₀]
        refine change v (v.map fun i => (i, true)) (fun u hu hne => ?_)
          (by simp [Function.comp_def]) ?_
        · exact ihL u.length (hL ▸ lt_of_le_of_ne hu.length_le fun h => hne (hu.eq_of_length h))
            u rfl fun t ht => (hu.count_le t).trans (hv t ht)
        by_cases ha : a ∈ v
        · obtain ⟨p, q, hpq, hp⟩ := List.eq_append_cons_of_mem ha
          rw [hpq] at hv ⊢
          have hq : a ∉ q ++ p := by
            refine List.count_eq_zero.1 ?_
            have hc := hv a (show n - 1 + 2 = n + 1 by omega)
            simp [List.count_eq_zero.2 hp] at hc ⊢
            omega
          obtain ⟨w₀, hw₀⟩ := lift _ hq
          have h1 := hstab n hn w₀ true (ihn w₀)
          rw [← hw₀] at h1
          have h2 := rotate_append_of_rotate hrot
            ((a, true) :: q.map fun i => (i, true)) (p.map fun i => (i, true))
            (by simpa [a] using h1)
          simpa using h2
        · obtain ⟨w₀, hw₀⟩ := lift v ha
          exact hw₀ ▸ hadd n w₀ (ihn w₀)
    · exact change _ x hdel rfl (heq _ x' x hxx.symm (hx' _ (List.Sublist.refl _) x' rfl))

end Braid
