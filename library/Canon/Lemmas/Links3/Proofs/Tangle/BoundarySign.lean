import Canon.Lemmas.Links3.Proofs.Tangle.SlabToBox
import Canon.Tangle.EndWord

/-!
# The signs of the end points of a tangle

A tangle in the slab puts the sign `true` on the end points near which it runs upwards. The official
words of signs `TangleB.botWord` and `TangleB.topWord` list the signs of the end points from left to
right and put `true` where the tangle runs downwards. So the official word of the tangle in the box
is the list of the opposite signs.

## Main results

* `Published3.Links.Slab.botWord_toBox`: the word on the bottom face.
* `Published3.Links.Slab.topWord_toBox`: the word on the top face.
-/

noncomputable section

open Set

namespace Published3.Links.Slab

variable {n m : ℕ} {T : Canon.Tangle n m} {R : ℝ}

/-- The end points of the arcs are the boundary points of the slab. -/
def endEquiv (T : Canon.Tangle n m) : Fin T.numArcs × Bool ≃ Fin n ⊕ Fin m :=
  (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans T.endpoint

theorem endPoint_toBox (h : IsBound T R) (e : Fin T.numArcs × Bool) :
    (toBox h).endPoint e = boxMap R (Canon.tangleBoundaryPoint (endEquiv T e)) := by
  obtain ⟨i, b⟩ := e
  refine congrArg (boxMap R) (Eq.trans ?_ (T.arc_endpoint i (finTwoEquiv.symm b)))
  cases b <;> simp [finTwoEquiv]

theorem isTopEnd_toBox (h : IsBound T R) (e : Fin T.numArcs × Bool) :
    (toBox h).IsTopEnd e ↔ (endEquiv T e).isRight := by
  rw [TangleB.IsTopEnd, endPoint_toBox]
  rcases endEquiv T e with i | j <;> simp [boxMap, Canon.tangleBoundaryPoint, toBox]

/-- The official sign of an end point is the opposite of its sign in the slab. -/
theorem endSign_toBox (h : IsBound T R) (e : Fin T.numArcs × Bool) :
    (toBox h).endSign e = !T.boundarySign (endEquiv T e) := by
  have he : T.endpoint.symm (endEquiv T e) = (e.1, finTwoEquiv.symm e.2) :=
    T.endpoint.symm_apply_apply _
  have ht := isTopEnd_toBox h e
  rw [TangleB.endSign]
  revert he ht
  rcases endEquiv T e with i | j <;> intro he ht <;>
    obtain ⟨k, b⟩ := e <;> cases b <;> simp_all [Canon.Tangle.boundarySign, finTwoEquiv]

/-- The word on a face whose boundary points are `g 0, g 1, …` from left to right. -/
private theorem faceWord_eq (h : IsBound T R) (top : Bool) {k : ℕ} (g : Fin k → Fin n ⊕ Fin m)
    (hg : ∀ p, p.isRight = top ↔ p ∈ range g)
    (hx : ∀ i, Canon.tangleBoundaryPoint (g i) 0 = (i : ℝ) + 1) :
    (toBox h).faceWord top = List.ofFn fun i => !T.boundarySign (g i) := by
  have hs : StrictMono fun i : Fin k => toLex ((i : ℝ) + 1 + R, !T.boundarySign (g i)) :=
    fun i j hij => Prod.Lex.toLex_lt_toLex.2 (Or.inl (by simpa using hij))
  rw [TangleB.faceWord, (Finset.sortedLT_sort _).eq_of_mem_iff hs.sortedLT_ofFn, List.map_ofFn]
  · rfl
  · intro x
    simp only [Finset.mem_sort, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_ofFn, isTopEnd_toBox, endPoint_toBox, endSign_toBox, ← Bool.eq_iff_iff, hg]
    constructor
    · rintro ⟨e, ⟨i, hi⟩, rfl⟩
      exact ⟨i, by rw [← hi, boxMap, hx]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(endEquiv T).symm (g i), by simp, by rw [Equiv.apply_symm_apply, boxMap, hx]⟩

/-- **The bottom word.** The official word of signs on the bottom face of the tangle in the box
lists the signs of the bottom boundary points in the slab, with `true` and `false` exchanged: the
official sign `true` stands for a tangle that runs downwards. -/
theorem botWord_toBox (h : IsBound T R) :
    (toBox h).botWord = List.ofFn fun i => !T.boundarySign (Sum.inl i) :=
  faceWord_eq h false Sum.inl (by simp) fun i => by simp [Canon.tangleBoundaryPoint]

/-- **The top word.** The official word of signs on the top face of the tangle in the box lists the
signs of the top boundary points in the slab, with `true` and `false` exchanged. -/
theorem topWord_toBox (h : IsBound T R) :
    (toBox h).topWord = List.ofFn fun j => !T.boundarySign (Sum.inr j) :=
  faceWord_eq h true Sum.inr (by simp) fun i => by simp [Canon.tangleBoundaryPoint]

end Published3.Links.Slab
