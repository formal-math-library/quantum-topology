/-
Reduced words as initial segments of longest words, and the symmetrizers of a simple root and of
its image under a word.
-/
import Canon.Lemmas.RootSystem.WordRootOrder

/-!
# Reduced words inside longest words

For a Cartan datum of finite type:

* `CartanDatum.IsReducedWord.isLongestWord_of_forall_not_append`: a reduced word that no letter
  prolongs to a reduced word is a longest reduced word;
* `CartanDatum.IsReducedWord.exists_isLongestWord_append`: every reduced word is an initial
  segment of a longest reduced word;
* `CartanDatum.IsReducedWord.take_append_get`: the letters of a reduced word up to a position
  form a reduced word;
* `CartanDatum.d_eq_of_wordProd_single_eq_single`: if a word sends the simple root `α_l` to the
  simple root `α_m`, the symmetrizers `d l` and `d m` are equal (the two roots have the same
  length).
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- In finite type, a reduced word `u` such that `u ++ [i]` is reduced for no letter `i` is a
longest reduced word: it sends every simple root to a combination of simple roots with
coefficients `≤ 0`, so it spells the element of the Weyl group that a longest word spells. -/
theorem IsReducedWord.isLongestWord_of_forall_not_append [Fintype I] (hC : C.IsFiniteType)
    {u : List I} (hu : C.IsReducedWord u) (h : ∀ i, ¬ C.IsReducedWord (u ++ [i])) :
    C.IsLongestWord u := by
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  have hnonpos : ∀ i, C.wordProd u (Finsupp.single i 1) ≤ 0 := fun i => by
    rcases C.wordProd_single_nonneg_or_nonpos u i with h1 | h1
    · exact absurd (IsReducedWord.append_singleton C hu i h1) (h i)
    · exact h1
  have h1 : C.wordProd (w.reverse ++ u) = AddMonoidHom.id _ := by
    refine C.wordProd_eq_id_of_forall_nonneg _ fun j => ?_
    have h2 := IsLongestWord.wordProd_nonpos C (IsLongestWord.reverse C hw)
      (neg_nonneg.mpr (hnonpos j))
    rw [map_neg] at h2
    rw [wordProd_append, AddMonoidHom.comp_apply]
    exact neg_nonpos.mp h2
  have h3 : C.wordProd u = C.wordProd w := by
    refine AddMonoidHom.ext fun μ => ?_
    have h4 := DFunLike.congr_fun h1 μ
    rw [wordProd_append, AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at h4
    rw [← C.wordProd_apply_reverse w (C.wordProd u μ), h4]
  exact ⟨hu, fun w' hw' => (hw.2 w' hw').trans (hw.1 u h3)⟩

/-- In finite type, every reduced word is an initial segment of a longest reduced word. -/
theorem IsReducedWord.exists_isLongestWord_append [Fintype I] (hC : C.IsFiniteType)
    {u : List I} (hu : C.IsReducedWord u) : ∃ v : List I, C.IsLongestWord (u ++ v) := by
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  induction hn : w.length - u.length generalizing u with
  | zero =>
    have h1 := hw.2 u hu
    exact ⟨[], by
      rw [List.append_nil]
      exact ⟨hu, fun w' hw' => (hw.2 w' hw').trans (by omega)⟩⟩
  | succ n ih =>
    by_cases h : ∃ i, C.IsReducedWord (u ++ [i])
    · obtain ⟨i, hi⟩ := h
      obtain ⟨v, hv⟩ := ih hi (by
        rw [List.length_append, List.length_singleton]
        omega)
      exact ⟨i :: v, by rwa [List.append_assoc, List.singleton_append] at hv⟩
    · push Not at h
      exact ⟨[], by
        rw [List.append_nil]
        exact IsReducedWord.isLongestWord_of_forall_not_append C hC hu h⟩

/-- The letters of a reduced word up to a position, that position included, form a reduced
word. -/
theorem IsReducedWord.take_append_get {w : List I} (hw : C.IsReducedWord w)
    (r : Fin w.length) : C.IsReducedWord (w.take r ++ [w.get r]) := by
  have hsplit : w.take r ++ [w.get r] ++ w.drop (r + 1) = w := by
    rw [List.get_eq_getElem, List.take_append_getElem, List.take_append_drop]
  exact IsReducedWord.of_append_left C (w := w.drop (r + 1)) (by rwa [hsplit])

/-- If a word sends the simple root `α_l` to the simple root `α_m`, then `d l = d m`: the form
`(α, α) = 2 d` is invariant under the Weyl group. -/
theorem d_eq_of_wordProd_single_eq_single {b : List I} {l m : I}
    (h : C.wordProd b (Finsupp.single l 1) = Finsupp.single m 1) : C.d l = C.d m := by
  have h1 := C.latticeForm_wordProd b (Finsupp.single l 1) (Finsupp.single l 1)
  rw [h, latticeForm_single_single, latticeForm_single_single, C.cartan_diag, C.cartan_diag] at h1
  omega

end CartanDatum

end QuantumGroup
