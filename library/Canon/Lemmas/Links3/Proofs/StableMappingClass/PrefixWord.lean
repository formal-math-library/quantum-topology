/-
The product of the commutators of the first handles.
-/
import Canon.Lemmas.Links3.Proofs.StableMappingClass.AbelianisedTorelli
import Canon.Lemmas.Links3.Surface.HandleWord
import Canon.Lemmas.StableMappingClass.Torelli.HandleEmbedding

/-!
# The loop around the first handles

The proofs about the Torelli group use the product of the commutators of the first `m` handles.  It
is the official loop around the handles `0, …, m - 1`, when the generators are renamed.

## Main result

* `Published3.Links.PrefixWord.rename_prefixWord`
-/

open StableMappingClass.Handles

namespace Published3.Links.PrefixWord

/-- **The product of the commutators of the first `m` handles** is the loop around these handles. -/
theorem rename_prefixWord (g m : ℕ) :
    AbelianisedTorelli.rename g (prefixWord g m) = handleWord g 0 m := by
  induction m with
  | zero => rw [prefixWord, map_one, handleWord_of_le le_rfl]
  | succ m ih =>
    rw [prefixWord, map_mul, ih, ← handleWord_mul m.zero_le m.le_succ]
    congr 1
    split_ifs with h
    · exact (map_commutatorElement _ _ _).trans (handleWord_succ ⟨m, h⟩).symm
    · rw [map_one, handleWord, List.filter_eq_nil_iff.2 fun i _ => by simp; omega, List.map_nil,
        List.prod_nil]

end Published3.Links.PrefixWord
