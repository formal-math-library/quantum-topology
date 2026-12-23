/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.WFoam.SignedKTG
import Canon.Lemmas.WFoam.SKTG.Tricolour
import Canon.Lemmas.WFoam.Valid
import Mathlib.Data.List.GetD

/-!
# Isotopy of signed knotted trivalent graphs keeps the skeleton and the framing

## Main results

* `WFoamB.SKTG.skeleton_eq_of_isotopic`: isotopic diagrams have the same ends, vertices and number
  of closed components.
* `WFoamB.SKTG.sum_signs_of_isotopic`: isotopic diagrams without vertices have the same writhe.
-/

namespace WFoamB

namespace SKTG

open Diagram

/-- A move keeps the tangle ends, the vertices with their signs, and the number of closed
components. -/
theorem skeleton_eq_of_move {d d' : Diagram Bool} (h : Move d d') :
    d'.ends = d.ends ∧ d'.vertices = d.vertices ∧ d'.loops.length = d.loops.length := by
  obtain ⟨-, -, h3⟩ := h
  rcases h3 with h | ⟨a, -, b, -, rfl⟩ | ⟨c, -, -, rfl⟩ | ⟨a, -, b, -, -, -, -, rfl⟩ |
    ⟨a, -, b, -, c, -, -, -, -, -, -, -, rfl⟩ | ⟨up, v, -, l, c, -, -, rfl⟩
  · exact ⟨h.1, h.2.1, by simpa using congrArg List.length h.2.2.2.2.2⟩
  all_goals refine ⟨rfl, rfl, ?_⟩
  · exact List.length_map _
  · exact List.length_map _
  · exact (List.length_map _).trans (List.length_map _)
  · exact (List.length_map _).trans ((List.length_map _).trans (List.length_map _))
  · exact List.length_map _

/-- Isotopic diagrams are equal, or both are plane diagrams; they have the same tangle ends,
the same vertices with the same signs, and equally many closed components. -/
theorem skeleton_eq_of_isotopic {d d' : Diagram Bool} (h : Isotopic d d') :
    (d = d' ∨ (IsDiagram d ∧ IsDiagram d')) ∧ d'.ends = d.ends ∧ d'.vertices = d.vertices ∧
      d'.loops.length = d.loops.length := by
  induction h with
  | rel a b hab => exact ⟨Or.inr ⟨hab.1, hab.2.1⟩, skeleton_eq_of_move hab⟩
  | refl a => exact ⟨Or.inl rfl, rfl, rfl, rfl⟩
  | symm a b _ ih =>
    exact ⟨ih.1.elim (fun e => Or.inl e.symm) fun e => Or.inr ⟨e.2, e.1⟩, ih.2.1.symm,
      ih.2.2.1.symm, ih.2.2.2.symm⟩
  | trans a b c _ _ ih₁ ih₂ =>
    refine ⟨?_, ih₂.2.1.trans ih₁.2.1, ih₂.2.2.1.trans ih₁.2.2.1, ih₂.2.2.2.trans ih₁.2.2.2⟩
    rcases ih₁.1 with rfl | h₁
    · exact ih₂.1
    · rcases ih₂.1 with rfl | h₂
      · exact Or.inr h₁
      · exact Or.inr ⟨h₁.1, h₂.2⟩

/-- The passages of a plane diagram are the two passages of each of its crossings. -/
theorem marks_perm {d : Diagram Bool} (h : IsDiagram d) :
    d.marks.Perm ((List.range d.chords.length).flatMap fun c => [Mark.over c, Mark.under c]) := by
  have e : d.marks.filter (fun x => x ≠ Mark.wen) = d.marks :=
    List.filter_eq_self.2 fun x hx => by simpa using fun e : x = Mark.wen => h.2.2.1 (e ▸ hx)
  exact e ▸ h.1.2

/-- The crossings whose numbers satisfy `P`, with their signs: their contributions to the sum of the signs. -/
theorem sum_filter_zipIdx (l : List Bool) (P : ℕ → Prop) [DecidablePred P] :
    (((l.zipIdx.filter fun a => decide (P a.2)).map Prod.fst).map
      fun s => if s then (1 : ℤ) else -1).sum =
      ∑ i ∈ Finset.range l.length with P i, if l.getD i true then (1 : ℤ) else -1 := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.zipIdx_append, List.filter_append, List.map_append, List.map_append, List.sum_append,
      ih, List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert]
    have e : ∑ i ∈ Finset.range l.length with P i, (if (l ++ [x]).getD i true then (1 : ℤ) else -1) =
        ∑ i ∈ Finset.range l.length with P i, if l.getD i true then (1 : ℤ) else -1 :=
      Finset.sum_congr rfl fun i hi => by
        have := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
        rw [List.getD_append _ _ _ _ this]
    by_cases h : P l.length
    · rw [if_pos h, Finset.sum_insert (by simp), e, add_comm]
      simp [h]
    · rw [if_neg h, e]
      simp [h]

/-- The sum of the signs of the crossings, by their numbers. -/
theorem sum_signs_eq (d : Diagram Bool) :
    (d.chords.map fun s => if s then (1 : ℤ) else -1).sum =
      ∑ i ∈ Finset.range d.chords.length, if sgn d i then (1 : ℤ) else -1 := by
  simpa [sgn] using sum_filter_zipIdx d.chords fun _ => True

/-- A move between diagrams without vertices keeps the sum of the signs of the
crossings: the second move removes a positive and
a negative crossing, and the others keep the signs. -/
theorem sum_signs_of_move {d d' : Diagram Bool} (h : Move d d') (hv : d.vertices = []) :
    (d'.chords.map fun s => if s then (1 : ℤ) else -1).sum =
      (d.chords.map fun s => if s then (1 : ℤ) else -1).sum := by
  obtain ⟨h1, -, h3⟩ := h
  rcases h3 with h | ⟨a, ha, b, hb, rfl⟩ | ⟨c, -, -, rfl⟩ | ⟨a, ha, b, hb, hs, -, -, rfl⟩ |
    ⟨a, -, b, -, c, -, -, -, -, -, -, -, rfl⟩ | ⟨up, v, hv', -⟩
  · rw [h.2.2.2.1]
  · have ha' := List.mem_range.1 ha
    have hb' := List.mem_range.1 hb
    have hσ : ∀ i, (if i = a then b else if i = b then a else i) = Equiv.swap a b i := fun i =>
      (Equiv.swap_apply_def a b i).symm
    have hlt : ∀ i, i < d.chords.length ↔ Equiv.swap a b i < d.chords.length := fun i => by
      rw [Equiv.swap_apply_def]
      split_ifs <;> simp_all
    have e : (d.swapChords a b).chords =
        (List.range d.chords.length).map fun i => d.chords.getD (Equiv.swap a b i) true := by
      show (List.range d.chords.length).filterMap _ = _
      rw [← List.filterMap_eq_map]
      refine List.filterMap_congr fun i hi => ?_
      have := (hlt i).1 (List.mem_range.1 hi)
      simp only [hσ, Function.comp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this,
        Option.getD_some]
    rw [sum_signs_eq d, e, List.map_map]
    exact Finset.sum_equiv (s := Finset.range d.chords.length) (t := Finset.range d.chords.length)
      (f := fun i => if d.chords.getD (Equiv.swap a b i) true then (1 : ℤ) else -1)
      (Equiv.swap a b) (fun i => by simpa using hlt i) fun i _ => rfl
  · rfl
  · have hab : a ≠ b := fun e => hs (e ▸ rfl)
    let e : Diagram Bool :=
      (d.setStrands (d.strands.map fun s =>
        (s.1, s.2.1.filter fun x => decide (∀ c ∈ [a, b], x.chord ≠ some c), s.2.2))).setLoops
        (d.loops.map fun w => w.filter fun x => decide (∀ c ∈ [a, b], x.chord ≠ some c))
    have hm : ∀ x ∈ d.marks, x ∈ e.marks ↔ ∀ c ∈ [a, b], x.chord ≠ some c := fun x hx => by
      rw [show e.marks = _ from marks_filterWords _ d, List.mem_filter, decide_eq_true_eq]
      exact and_iff_right hx
    have hu : ∀ c < d.chords.length, (c ∉ (List.range d.chords.length).filter
        fun c => decide (Mark.over c ∉ e.marks ∧ Mark.under c ∉ e.marks)) ↔
          ¬(c = a ∨ c = b) := fun c hc => by
      have h' : ∀ x ∈ [Mark.over c, Mark.under c], x ∈ d.marks := fun x hx =>
        (marks_perm h1).mem_iff.2 (List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, hx⟩)
      rw [List.mem_filter, decide_eq_true_eq, hm _ (h' _ (by simp)), hm _ (h' _ (by simp))]
      simp [hc, chord_over, chord_under, eq_comm]
    have hr : ((d.removeChords [a, b]).chords.map fun s => if s then (1 : ℤ) else -1).sum = ∑ i ∈ Finset.range d.chords.length with
        ¬(i = a ∨ i = b), if sgn d i then (1 : ℤ) else -1 :=
      (sum_filter_zipIdx d.chords fun c => c ∉ (List.range d.chords.length).filter
        fun c => decide (Mark.over c ∉ e.marks ∧ Mark.under c ∉ e.marks)).trans
        (Finset.sum_congr (Finset.filter_congr fun c hc => hu c (Finset.mem_range.1 hc))
          fun _ _ => rfl)
    have hp : (Finset.range d.chords.length).filter (fun i => i = a ∨ i = b) = {a, b} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      exact and_iff_right_of_imp (by rintro (rfl | rfl) <;> exact List.mem_range.1 ‹_›)
    rw [hr, sum_signs_eq d, ← Finset.sum_filter_add_sum_filter_not (Finset.range d.chords.length)
      (fun i => i = a ∨ i = b), hp, Finset.sum_pair hab]
    cases h : sgn d a <;> cases h' : sgn d b <;> simp_all
  · rfl
  · simp [hv] at hv'

/-- Isotopic diagrams without vertices have the same sum of the signs of their crossings. -/
theorem sum_signs_of_isotopic {d d' : Diagram Bool} (h : Isotopic d d') (hv : d.vertices = []) :
    (d'.chords.map fun s => if s then (1 : ℤ) else -1).sum =
      (d.chords.map fun s => if s then (1 : ℤ) else -1).sum := by
  induction h with
  | rel a b hab => exact sum_signs_of_move hab hv
  | refl a => rfl
  | symm a b hab ih => exact (ih ((skeleton_eq_of_isotopic hab).2.2.1.symm.trans hv)).symm
  | trans a b c hab _ ih₁ ih₂ =>
    exact (ih₂ ((skeleton_eq_of_isotopic hab).2.2.1.trans hv)).trans (ih₁ hv)

end SKTG

end WFoamB
