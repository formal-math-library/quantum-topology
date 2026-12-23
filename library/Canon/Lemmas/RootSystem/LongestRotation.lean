/-
Longest words that start with a given letter, and their rotation.
-/
import Canon.Lemmas.RootSystem.Opposition

/-!
# Rotation of longest words

## Main results

* `CartanDatum.IsLongestWord.mem`: every letter occurs in a longest word.
* `CartanDatum.IsLongestWord.exists_isLongestWord_cons`: every letter starts a longest word.
* `CartanDatum.IsLongestWord.exists_isLongestWord_concat`: if `i :: u` is a longest word then
  so is `u ++ [j]` for the letter `j` with `u α_j = α_i`.
-/

namespace QuantumGroup

namespace CartanDatum

open Finsupp

variable {I : Type*} (C : CartanDatum I)

/-- A word without the letter `j` does not change the coefficient of `α_j`. -/
theorem wordProd_apply_of_not_mem {u : List I} {j : I} (h : j ∉ u) (x : I →₀ ℤ) :
    C.wordProd u x j = x j := by
  classical
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [List.mem_cons, not_or] at h
    rw [wordProd_cons, AddMonoidHom.comp_apply, rootLatticeReflection_apply, Finsupp.sub_apply,
      Finsupp.single_apply, if_neg (Ne.symm h.1), sub_zero, ih h.2]

/-- Every letter occurs in a longest word. -/
theorem IsLongestWord.mem {w : List I} (hw : C.IsLongestWord w) (j : I) : j ∈ w := by
  classical
  by_contra h
  have h1 := Finsupp.le_def.mp (IsLongestWord.wordProd_single_nonpos C hw j) j
  rw [C.wordProd_apply_of_not_mem h, single_eq_same, Finsupp.zero_apply] at h1
  omega

/-- Every letter starts a longest word. -/
theorem IsLongestWord.exists_isLongestWord_cons {w : List I} (hw : C.IsLongestWord w) (i : I) :
    ∃ u, C.IsLongestWord (i :: u) := by
  obtain ⟨σ, hσ⟩ := IsLongestWord.exists_opposition C hw
  obtain ⟨r, hr, e⟩ := List.getElem_of_mem (IsLongestWord.mem C hw (σ i))
  have hy := wordProd_map_drop_append_take hσ r
  have hlen : ((w.drop r).map σ ++ w.take r).length = w.length := by
    simp only [List.length_append, List.length_map, List.length_drop, List.length_take]
    omega
  have hlong : C.IsLongestWord ((w.drop r).map σ ++ w.take r) :=
    ⟨hw.1.of_wordProd_eq hy hlen, fun w' hw' => hlen ▸ hw.2 w' hw'⟩
  refine ⟨(w.drop (r + 1)).map σ ++ w.take r, ?_⟩
  rwa [List.drop_eq_getElem_cons hr, List.map_cons, List.cons_append, e,
    IsLongestWord.opposition_involutive hσ hw] at hlong

/-- **Rotation of a longest word**: the first letter `i` of `i :: u` can be replaced by the
last letter `j` with `u α_j = α_i`. -/
theorem IsLongestWord.exists_isLongestWord_concat {i : I} {u : List I}
    (hw : C.IsLongestWord (i :: u)) :
    ∃ j, C.IsLongestWord (u ++ [j]) ∧ C.wordProd u (single j 1) = single i 1 := by
  obtain ⟨σ, hσ⟩ := IsLongestWord.exists_opposition C hw
  have hj : C.wordProd u (single (σ i) 1) = single i 1 := by
    have h1 := hσ (σ i)
    rw [IsLongestWord.opposition_involutive hσ hw, wordProd_cons, AddMonoidHom.comp_apply] at h1
    have h2 := congrArg (C.rootLatticeReflection i) h1
    rw [← AddMonoidHom.comp_apply (C.rootLatticeReflection i), rootLatticeReflection_comp_self,
      AddMonoidHom.id_apply, map_neg, rootLatticeReflection_single_self, single_neg, neg_neg] at h2
    exact h2
  refine ⟨σ i, ⟨IsReducedWord.append_singleton C (IsReducedWord.of_append_right C (u := [i]) hw.1)
    _ (hj ▸ single_nonneg.mpr zero_le_one), fun w' hw' => ?_⟩, hj⟩
  have := hw.2 w' hw'
  simp only [List.length_cons, List.length_append, List.length_nil] at this ⊢
  omega

end CartanDatum

end QuantumGroup
