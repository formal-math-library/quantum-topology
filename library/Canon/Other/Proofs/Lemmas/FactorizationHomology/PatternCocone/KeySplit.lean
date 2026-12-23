import Canon.Other.Proofs.Lemmas.Combinatorics.KeyList
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.ListBlock

/-!
# Keys with the first index split

Keys in which two first indices take the place of one, on the same side of every other key, list
the indices as the list of blocks of the split.

## Main results

* `Canon.keyList_split`
-/

namespace Canon

universe t t'

variable {r : ℕ} {K : Type t} [LinearOrder K] {K' : Type t'} [LinearOrder K']

/-- Keys with the first index split into two neighbours list the blocks. -/
theorem keyList_split {k : Fin (r + 1) → K} {k' : Fin (r + 2) → K'} (hk : Function.Injective k)
    (hk' : Function.Injective k') (h₀₁ : k' 0 < k' 1)
    (hs : ∀ i j : Fin r, k i.succ < k j.succ → k' i.succ.succ < k' j.succ.succ)
    (hbelow : ∀ i : Fin r, k i.succ < k 0 → k' i.succ.succ < k' 0 ∧ k' i.succ.succ < k' 1)
    (habove : ∀ i : Fin r, k 0 < k i.succ → k' 0 < k' i.succ.succ ∧ k' 1 < k' i.succ.succ) :
    keyList k' = (keyList k).flatMap (DiscTuple.mergeBlocks r) := by
  refine (keyList_eq_iff hk').2 ⟨List.pairwise_flatMap.2 ⟨fun b _ => ?_,
    (pairwise_keyList hk).imp fun {b c} hbc x hx y hy => ?_⟩, fun j => List.mem_flatMap.2 ?_⟩
  · induction b using Fin.cases with
    | zero => simpa [DiscTuple.mergeBlocks] using h₀₁
    | succ i => simp [DiscTuple.mergeBlocks]
  · induction b using Fin.cases <;> induction c using Fin.cases <;>
      simp only [DiscTuple.mergeBlocks, Fin.cases_zero, Fin.cases_succ, List.mem_cons,
        List.not_mem_nil, or_false] at hx hy
    · exact absurd hbc (lt_irrefl _)
    · subst hy
      rcases hx with rfl | rfl
      exacts [(habove _ hbc).1, (habove _ hbc).2]
    · subst hx
      rcases hy with rfl | rfl
      exacts [(hbelow _ hbc).1, (hbelow _ hbc).2]
    · subst hx hy
      exact hs _ _ hbc
  · refine Fin.cases ⟨0, mem_keyList _ _, by simp [DiscTuple.mergeBlocks]⟩
      (Fin.cases ⟨0, mem_keyList _ _, by simp [DiscTuple.mergeBlocks]⟩
        fun i => ⟨i.succ, mem_keyList _ _, by simp [DiscTuple.mergeBlocks]⟩) j

end Canon
