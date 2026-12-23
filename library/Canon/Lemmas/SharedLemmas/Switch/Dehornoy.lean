import Canon.Lemmas.SharedLemmas.Switch.Dehornoy.Conjugates
import Canon.Lemmas.SharedLemmas.Switch.Dehornoy.Order
import Canon.Lemmas.Braid.Dehornoy.SignFunction
import Canon.OrderedGroup.Orderable

/-!
# The Dehornoy ordering left-orders the braid groups

The first proof in the library compares two braid words by a function of its own. Here the Dehornoy
ordering itself is shown to be a primitive recursive relation of the words, and it is shown to be a
limit of its conjugates, so that there are uncountably many left-orderings.

## Main results

* `SharedLemmas.Dehornoy.primrecRel_dehornoyLT`: the ordering is a primitive recursive relation.
* `Braid.BraidGroup.dehornoyLT_isStrictTotalOrder_switched`: the Dehornoy ordering is a computable
  left-ordering, one of uncountably many from three strands on.
-/

namespace SharedLemmas.Dehornoy

open Braid Braid.BraidGroup

variable {n : ℕ}

/-- The braid of a word is `σ`-positive exactly when the sign function is `1` on the word. -/
theorem isSigmaPositive_mk_iff (w : List (Fin (n - 1) × Bool)) :
    (mk n (FreeGroup.mk w)).IsSigmaPositive ↔
      dehornoySign n (w.map (Prod.map Fin.val id)) = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨i, w', ⟨h1, h2, h3⟩, h4⟩ := isSigmaPositive_iff.1 h
    exact dehornoySign_eq_one h3 h1 h2 h4
  · rcases mk_mk_eq_one_or_exists_pos n w with
      h1 | ⟨i, w', h1, h2, h3, h4⟩ | ⟨i, w', h1, h2, h3, h4⟩
    · simp [dehornoySign_eq_zero h1] at h
    · exact isSigmaPositive_iff.2 ⟨i, w', ⟨h1, h2, h3⟩, h4⟩
    · simp [dehornoySign_eq_neg_one h3 h1 h2 h4] at h

/-- The Dehornoy ordering of the braids of two words is a primitive recursive relation of the
words. -/
theorem primrecRel_dehornoyLT (n : ℕ) :
    PrimrecRel fun u v : List (Fin (n - 1) × Bool) =>
      DehornoyLT (mk n (FreeGroup.mk u)) (mk n (FreeGroup.mk v)) := by
  have hmap : Primrec fun w : List (Fin (n - 1) × Bool) => w.map (Prod.map Fin.val id) :=
    Primrec.list_map Primrec.id (Primrec.pair (Primrec.fin_val.comp
      (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))
  have hinv : Primrec (FreeGroup.invRev : List (Fin (n - 1) × Bool) → _) :=
    Primrec.list_reverse.comp (Primrec.list_map Primrec.id (Primrec.pair
      (Primrec.fst.comp Primrec.snd) (Primrec.not.comp (Primrec.snd.comp Primrec.snd))))
  refine (Primrec.eq.comp (primrec₂_dehornoySign.comp (Primrec.const n) (hmap.comp
    (Primrec.list_append.comp (hinv.comp Primrec.fst) Primrec.snd)))
    (Primrec.const 1)).of_eq fun p => ?_
  rw [← isSigmaPositive_mk_iff, mk_mk_append, mk_mk_invRev]
  rfl

/-- The Dehornoy ordering is computable from words whose letters are indexed by natural
numbers. -/
theorem exists_computable₂_dehornoyLT (n : ℕ) :
    ∃ f : List (ℕ × Bool) → List (ℕ × Bool) → Bool, Computable₂ f ∧
      ∀ u v : List (Fin (n - 1) × Bool),
        f (u.map (Prod.map Fin.val id)) (v.map (Prod.map Fin.val id)) = true ↔
          DehornoyLT (mk n (FreeGroup.mk u)) (mk n (FreeGroup.mk v)) := by
  classical
  let r : List (ℕ × Bool) → List (Fin (n - 1) × Bool) :=
    fun w => w.filterMap fun p => (Encodable.decode p.1).map (·, p.2)
  have hr : ∀ w : List (Fin (n - 1) × Bool), r (w.map (Prod.map Fin.val id)) = w := fun w => by
    have h : ∀ p : Fin (n - 1) × Bool, (Encodable.decode p.1.val).map (·, p.2) = some p :=
      fun p => congrArg (Option.map (·, p.2)) (Encodable.encodek p.1)
    simp only [r, List.filterMap_map, Function.comp_def, Prod.map_fst, Prod.map_snd, id, h,
      List.filterMap_some]
  have hr' : Primrec r := Primrec.listFilterMap Primrec.id
    (Primrec.option_map (Primrec.decode.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.pair Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  refine ⟨fun u v => decide (DehornoyLT (mk n (FreeGroup.mk (r u))) (mk n (FreeGroup.mk (r v)))),
    ?_, fun u v => by simp only [hr, decide_eq_true_iff]⟩
  exact ((primrecRel_dehornoyLT n).comp (hr'.comp Primrec.fst)
    (hr'.comp Primrec.snd)).decide.to_comp

end SharedLemmas.Dehornoy

namespace Braid.BraidGroup

open SharedLemmas SharedLemmas.Dehornoy

/-- The braid group is left-orderable, the Dehornoy ordering is a computable left-ordering of
it, and from three strands on it has uncountably many left-orderings.

Route: the order axioms are Property A and Property C for `σ`-positive words
(`SharedLemmas.Dehornoy.isStrictTotalOrder_dehornoyLT`). The ordering is a primitive recursive
relation of the words, because the sign function of braid words detects the `σ`-positive braids
(`SharedLemmas.Dehornoy.primrecRel_dehornoyLT`). From three strands on it is a limit of its other
conjugates (`SharedLemmas.Dehornoy.exists_conj_isSigmaPositive`), and then the left-orderings are
uncountably many, by Baire's theorem (`SharedLemmas.not_countable_leftInvariant`). -/
theorem dehornoyLT_isStrictTotalOrder_switched (n : ℕ) :
    IsStrictTotalOrder (BraidGroup n) DehornoyLT ∧
      (∀ α β β' : BraidGroup n, DehornoyLT β β' → DehornoyLT (α * β) (α * β')) ∧
        Group.LeftOrderable (BraidGroup n) ∧
          (∃ f : List (ℕ × Bool) → List (ℕ × Bool) → Bool,
            Computable₂ f ∧
              ∀ (w w' : List (Fin (n - 1) × Bool)) (β β' : BraidGroup n),
                (w.map fun p => cond p.2 (σ p.1) (σ p.1)⁻¹).prod = β →
                  (w'.map fun p => cond p.2 (σ p.1) (σ p.1)⁻¹).prod = β' →
                    (f (w.map (Prod.map Fin.val id)) (w'.map (Prod.map Fin.val id)) = true ↔
                      DehornoyLT β β')) ∧
            (3 ≤ n →
              ¬Set.Countable {lt : BraidGroup n → BraidGroup n → Prop |
                IsStrictTotalOrder (BraidGroup n) lt ∧
                  ∀ α β β' : BraidGroup n, lt β β' → lt (α * β) (α * β')}) := by
  have hlt := isStrictTotalOrder_dehornoyLT n
  refine ⟨hlt, dehornoyLT_mul_left, ⟨DehornoyLT, hlt, dehornoyLT_mul_left⟩, ?_,
    fun hn => not_countable_leftInvariant dehornoyLT_mul_left (exists_conj_isSigmaPositive hn)⟩
  obtain ⟨f, hf, h⟩ := exists_computable₂_dehornoyLT n
  refine ⟨f, hf, ?_⟩
  rintro w w' _ _ rfl rfl
  rw [h, mk_mk_eq_prod, mk_mk_eq_prod]

end Braid.BraidGroup
