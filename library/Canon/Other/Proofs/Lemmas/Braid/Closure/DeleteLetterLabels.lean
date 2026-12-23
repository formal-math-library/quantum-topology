import Canon.Other.Proofs.Lemmas.Braid.Closure.DeleteLetter
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Closure
import Mathlib.Data.List.InsertIdx

/-!
# The labels of a closed word without one letter

A crossing of two components meets, in each of its positions, another crossing of the closed
word. Deleting its letter keeps the labels of the positions, up to the joining of the two
components.

## Main results

* `Canon.BraidWord.exists_eraseIdx_embedding`: the letters left when one is erased.
* `Canon.BraidWord.exists_touches_of_component_ne`: the positions of a crossing of two components
  keep a crossing.
* `Canon.BraidWord.LabelsPositions.deleteLetter`: the labels of the word without the letter.
-/

noncomputable section

open Set

namespace Canon.BraidWord

open BraidGroup LinkDiagram LinkDiagram.IsProjectionOf CableFormula

variable {n : ℕ} {w w' : BraidWord n} {e : Fin w'.length → Fin w.length} {c : Fin w.length}

/-- The letters left when one is erased are numbered in their order by all but its index. -/
theorem exists_eraseIdx_embedding (w : BraidWord n) (k : Fin w.length) :
    ∃ e : Fin (w.eraseIdx k : BraidWord n).length → Fin w.length, StrictMono e ∧
      (∀ d, w.get (e d) = (w.eraseIdx k : BraidWord n).get d) ∧
      ∀ d, d ∈ range e ↔ d ≠ k := by
  have hlen : (w.eraseIdx k).length = w.length - 1 := List.length_eraseIdx_of_lt k.isLt
  refine ⟨fun d => ⟨if (d : ℕ) < k then d else d + 1, by
      have := d.isLt; have := k.isLt; split_ifs <;> omega⟩, fun i j h => ?_, fun d => ?_,
    fun d => ⟨?_, fun hd => ?_⟩⟩
  · rw [Fin.lt_def] at h
    simp only [Fin.lt_def]
    split_ifs <;> omega
  · simp only [List.get_eq_getElem]
    by_cases h : (d : ℕ) < k
    · simp [h, List.getElem_eraseIdx_of_lt d.isLt h]
    · simp [h, List.getElem_eraseIdx_of_ge d.isLt (not_lt.1 h)]
  · rintro ⟨i, rfl⟩ h
    have := congrArg Fin.val h
    simp only at this
    split_ifs at this <;> omega
  · have hne : (d : ℕ) ≠ k := Fin.val_ne_iff.2 hd
    have := d.isLt
    refine ⟨⟨if (d : ℕ) < k then d else d - 1, by split_ifs <;> omega⟩, Fin.ext ?_⟩
    simp only
    split_ifs <;> omega

/-- Erasing a letter erases its number. -/
theorem natLetters_eraseIdx (w : BraidWord n) (k : ℕ) :
    natLetters (w.eraseIdx k : BraidWord n) = (natLetters w).eraseIdx k :=
  (List.eraseIdx_map _ w k).symm

/-- The word of a list without one entry is the word of the list without that letter. -/
theorem toWord_eraseIdx {v : List (ℕ × Bool)} (hv : ∀ a ∈ v, a.1 + 2 ≤ n) (k : ℕ) :
    toWord n (v.eraseIdx k) = (toWord n v).eraseIdx k := by
  refine List.map_injective_iff.2 (Fin.val_injective.prodMap Function.injective_id) ?_
  show natLetters (toWord n (v.eraseIdx k)) = natLetters ((toWord n v).eraseIdx k : BraidWord n)
  rw [natLetters_eraseIdx, natLetters_toWord hv,
    natLetters_toWord fun a ha => hv a (List.mem_of_mem_eraseIdx ha)]

section Strands

variable {L : Link} {strand : Fin w.closureDiagram.numCrossings × Bool → Fin L.numComponents × ℝ}
  (hs : w.closureDiagram.IsProjectionVia L strand)

include hs

/-- Two slots joined by an edge lie on one component. -/
private lemma component_edge (x : Fin w.length × Fin 4) :
    component strand (w.closureDiagram.edge x) = component strand x :=
  (component_eq_of_rel (D := w.closureDiagram) (fun c b =>
    let ⟨c', b', he, he', _⟩ := hs.2.2.2.1 c b
    ⟨c', b', he, he'⟩) (.rel _ _ (.inl rfl))).symm

/-- A crossing of two components is not alone in either of its positions. -/
theorem exists_touches_of_component_ne
    (hne : (strand (c, false)).1 ≠ (strand (c, true)).1) {p : Fin n} (hp : w.Touches c p) :
    ∃ d, d ≠ c ∧ w.Touches d p := by
  by_contra hcon
  have honly : ∀ d, w.Touches d p → d = c := fun d hd =>
    by_contra fun h => hcon ⟨d, h, hd⟩
  have h := component_edge hs (slotOf w c true p)
  rw [edge_slotOf_out hp, honly _ (w.touches_nextCrossing hp)] at h
  have hslot : ∀ q r : Bool, (![false, true, false, true] (slotAt q false r) : Bool) =
      !(![false, true, false, true] (slotAt q true r)) := by decide
  simp only [component, slotOf, isUpper] at h
  rw [hslot] at h
  revert h
  cases (![false, true, false, true] (slotAt (w.get c).2 true (decide (p = right (w.get c).1))) :
    Bool)
  exacts [fun h => hne h.symm, hne]

/-- Without the letter of a crossing of two components the positions are labelled by the same
components, the two joined. -/
theorem LabelsPositions.deleteLetter (he : StrictMono e) (hget : ∀ d, w.get (e d) = w'.get d)
    (hrange : ∀ d, d ∈ range e ↔ d ≠ c) {g : Fin n → Fin L.numComponents}
    (hf : w.LabelsPositions L strand g) {L' : Link}
    {N : Fin w'.closureDiagram.numCrossings × Bool → Fin L'.numComponents × ℝ}
    {χ : Fin L.numComponents → Fin L'.numComponents}
    (hN : ∀ (d : Fin w'.length) (b : Bool), (N (d, b)).1 = χ (strand (e d, b)).1)
    (hne : (strand (c, false)).1 ≠ (strand (c, true)).1)
    (hjoin : χ (strand (c, false)).1 = χ (strand (c, true)).1)
    (hfib : ∀ k l, χ k = χ l → k = l ∨ k = (strand (c, false)).1 ∧ l = (strand (c, true)).1 ∨
      k = (strand (c, true)).1 ∧ l = (strand (c, false)).1) :
    w'.LabelsPositions L' N (χ ∘ g) := by
  have hcne : ∀ d, e d ≠ c := fun d => (hrange _).1 ⟨d, rfl⟩
  have hT := touches_deleteLetter (w := w) (w' := w') hget
  have hpos : ∀ d b, w'.slotPos (d, w'.closureDiagram.inSlot d b) =
      w.slotPos (e d, w.closureDiagram.inSlot (e d) b) := fun d b => by
    simp only [slotPos, inSlot, closureDiagram, hget]
    rfl
  have hunt : ∀ p, (∀ d, ¬ w'.Touches d p) → ∀ d, ¬ w.Touches d p := fun p hp d hd => by
    obtain ⟨x, hxc, hx⟩ : ∃ x, x ≠ c ∧ w.Touches x p := by
      by_cases hdc : d = c
      · exact exists_touches_of_component_ne hs hne (hdc ▸ hd)
      · exact ⟨d, hdc, hd⟩
    obtain ⟨j, rfl⟩ := (hrange x).2 hxc
    exact hp j ((hT j p).1 hx)
  refine ⟨fun d b hfirst => ?_, fun p hp q hq hpq => ?_, fun p hp x hx => ?_⟩
  · rw [hN d b, Function.comp_apply, hpos]
    rw [hpos] at hfirst
    set p := w.slotPos (e d, w.closureDiagram.inSlot (e d) b)
    have habove : ∀ j < e d, j ≠ c → ¬ w.Touches j p := fun j hj hjc => by
      obtain ⟨i, rfl⟩ := (hrange j).2 hjc
      exact fun h => hfirst i (he.lt_iff_lt.1 hj) ((hT i p).1 h)
    by_cases hc : c < e d ∧ w.Touches c p
    · have hd : w.Touches (e d) p := w.touches_slotPos _
      have hF : IsFirst w c p := ⟨hc.2, fun j hj => habove j (hj.trans hc.1) hj.ne⟩
      have hnext : w.nextCrossing p c = e d :=
        nextCrossing_eq hc.2 hd (.inl ⟨hc.1, fun j h₁ h₂ => habove j h₂ h₁.ne'⟩)
      have h := component_edge hs (slotOf w c true p)
      rw [edge_slotOf_out hc.2, hnext, slotOf_slotPos_inSlot, component_inSlot] at h
      have hχ : ∀ u : Bool, χ (strand (c, u)).1 = χ (strand (c, false)).1 := by
        rintro (_ | _)
        exacts [rfl, hjoin.symm]
      rw [hf.apply_eq_component hF, h]
      exact (hχ _).trans (hχ _).symm
    · refine congrArg χ (hf.1 (e d) b fun j hj => ?_)
      by_cases hjc : j = c
      · exact hjc ▸ fun h => hc ⟨hjc ▸ hj, h⟩
      · exact habove j hj hjc
  · have hp' := hunt p hp
    rcases hfib _ _ hpq with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact hf.2.1 hp' (hunt q hq) h
    · exact (hf.2.2 p hp' _ h.symm).elim
    · exact (hf.2.2 p hp' _ h.symm).elim
  · have hp' := hunt p hp
    obtain ⟨d, b⟩ := x
    rw [hN d b] at hx
    rcases hfib _ _ hx with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact hf.2.2 p hp' _ h
    · exact hf.2.2 p hp' _ h.symm
    · exact hf.2.2 p hp' _ h.symm

end Strands

end Canon.BraidWord
