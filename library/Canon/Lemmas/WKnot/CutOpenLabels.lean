/-
Labellings of the Gauss diagram on a line that is cut from a Gauss diagram on a circle.
-/
import Canon.Lemmas.ComplementaryLemmas.GaussWord
import Canon.Lemmas.WKnot.ArcLabels

/-!
# Labellings of a diagram cut open at its base point

The points of a based Gauss diagram on a circle are the passages of the long Gauss diagram that
arises when the circle is cut open at the base point, and its arrows are the crossings. So the
relations of the labellings of the long diagram can be read off the diagram on the circle.

## Main result

* `ComplementaryLemmas.GaussWord.isLabelling_cutOpen_iff`.
-/

open List WKnot

namespace ComplementaryLemmas.GaussWord

variable {w : BasedGaussDiagram} {G : Type*} [Group G]

theorem length_word_cutOpen : (cutOpen w).word.length = 2 * w.arrows := by
  rw [word_cutOpen, renumberSigned_eq_map, length_map, length_ofFn]

/-- The crossings of the diagram on the line are the arrows, given by their tails. -/
theorem exists_tail {j : ℕ} (hj : j < (cutOpen w).crossings) :
    ∃ i, w.isHead i = false ∧ (cutOpen w).position (.inl j) = i ∧
      (cutOpen w).position (.inr j) = w.partner i ∧ (cutOpen w).sign j = w.sign i := by
  let f (a : Fin (2 * w.arrows) × ℤˣ) : ℕ := (WKnot.tails (ofFn (letter w))).idxOf a
  have h1 : (cutOpen w).word.map (Sum.map Prod.fst Prod.fst) =
      (ofFn (letter w)).map (Sum.map f f) := by
    rw [word_cutOpen, renumberSigned_eq_map, map_map]
    exact map_congr_left fun x _ => by cases x <;> rfl
  have h2 : ((ofFn (letter w)).map (Sum.map f f)).Nodup :=
    (nodup_ofFn.2 letter_injective).map_on fun x hx y hy h =>
      map_letter_injOn (fun a ha b hb e => (idxOf_inj
        (valid_letters.mem_arrows_iff.1 ha)).1 e) hx hy h
  have h3 (i) : (cutOpen w).position (Sum.map f f (letter w i)) = i := by
    rw [LongGaussDiagram.position, h1]
    simpa using h2.idxOf_getElem i (by simp)
  have h4 := (cutOpen w).arrowAt_mem hj
  have h5 : WKnot.tails (cutOpen w).word =
      (WKnot.tails (ofFn (letter w))).map fun a => (f a, a.2) := by
    rw [word_cutOpen, tails_renumberSigned]
  have h6 := (cutOpen w).sign_fst h4
  rw [h5, mem_map] at h4
  obtain ⟨a, ha, h7⟩ := h4
  rw [WKnot.mem_tails, mem_ofFn] at ha
  obtain ⟨i, hi⟩ := ha
  obtain ⟨hi', rfl⟩ := letter_eq_inl.1 hi
  obtain rfl : f (i, w.sign i) = j := congrArg Prod.fst h7
  refine ⟨i, hi', ?_, ?_, h6.trans (congrArg (fun a : ℕ × ℤˣ => (a.2 : ℤ)) h7.symm)⟩
  · rw [← h3 i, hi]
    rfl
  · rw [← h3 (w.partner i), letter_partner, hi]
    rfl

/-- The crossings of the diagram on the line are the tails of the arrows. -/
theorem exists_crossing {i : Fin (2 * w.arrows)} (hi : w.isHead i = false) :
    ∃ j < (cutOpen w).crossings, (cutOpen w).position (.inl j) = i ∧
      (cutOpen w).position (.inr j) = w.partner i ∧ (cutOpen w).sign j = w.sign i := by
  have h1 : (i : ℕ) < (cutOpen w).word.length := i.2.trans_eq length_word_cutOpen.symm
  obtain ⟨j, hj, h | h⟩ := (cutOpen w).exists_position_eq h1 <;>
    obtain ⟨k, hk, h2, h3, h4⟩ := exists_tail hj
  · obtain rfl : i = k := Fin.ext (h.trans h2)
    exact ⟨j, hj, h2, h3, h4⟩
  · obtain rfl : i = w.partner k := Fin.ext (h.trans h3)
    simp [w.isHead_partner, hk] at hi

/-- Labellings of the diagram on the line, in terms of the diagram on the circle. -/
theorem isLabelling_cutOpen_iff {x : ℕ → G} : (cutOpen w).IsLabelling x ↔
    ∀ i : Fin (2 * w.arrows), w.isHead i = false → x (i + 1) = x i ∧
      x (w.partner i + 1) = x i ^ (-(w.sign i : ℤ)) * x (w.partner i) * x i ^ (w.sign i : ℤ) := by
  constructor
  · intro h i hi
    obtain ⟨j, hj, h1, h2, h3⟩ := exists_crossing hi
    rw [← h1, ← h2, ← h3]
    exact ⟨h.overPassage j hj, h.underPassage j hj⟩
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩ <;> obtain ⟨i, hi, h1, h2, h3⟩ := exists_tail hj
    · rw [h1]
      exact (h i hi).1
    · rw [h1, h2, h3]
      exact (h i hi).2

end ComplementaryLemmas.GaussWord
