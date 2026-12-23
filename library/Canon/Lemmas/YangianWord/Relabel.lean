/-
Relabelling of labelled words.
-/
import Canon.Lemmas.YangianWord.Labelled

/-!
# Relabelling

A change of labels that is injective on the labels of a word does not change its element.

## Main declarations

* `YangianWord.word_relabel`: the invariance.
* `YangianWord.map_idxOf_self`: the relabelling of a list without repetition by position.
-/

noncomputable section

open MvPolynomial

namespace YangianWord

variable {K : Type*} [CommRing K] {ι : Type*}

/-- Relabelling a labelled word does not change its element. -/
theorem word_relabel (σ : ℕ → ℕ) {w : List (ι × ℕ)}
    (hσ : Set.InjOn σ {a | a ∈ w.map Prod.snd}) {g : MvPolynomial ℕ K}
    (hg : g ∈ supported K {a | a ∈ w.map Prod.snd}) :
    word (w.map fun x => (x.1, σ x.2)) (rename σ g) = word w g := by
  rw [g.as_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [rename_monomial, word_monomial, word_monomial]
  congr 1
  rw [exponents, exponents, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  have hsupp : (↑e.support : Set ℕ) ⊆ {a | a ∈ w.map Prod.snd} := fun a ha =>
    mem_supported.1 hg ((MvPolynomial.mem_vars_iff_mem_support _).2 ⟨e, he, ha⟩)
  exact Prod.ext rfl (Finsupp.mapDomain_apply' _ _ hsupp hσ (List.mem_map_of_mem hx))

/-- A list without repetition, relabelled by position. -/
theorem map_idxOf_self {α : Type*} [DecidableEq α] {l : List α} (h : l.Nodup) :
    l.map l.idxOf = List.range l.length :=
  List.ext_getElem (by simp) fun n h1 _ => by simp [h.idxOf_getElem]

end YangianWord
