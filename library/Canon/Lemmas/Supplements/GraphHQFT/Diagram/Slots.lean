/-
The slots of the boxes of a diagram are determined by the presentation.
-/
import Canon.Lemmas.Supplements.GraphHQFT.Diagram.Piece
import Canon.Lemmas.Supplements.GraphHQFT.DiagramPicture.Crossings

/-!
# The slots of the boxes of a diagram

In a diagram of a surgery presentation every strand leads to a coupon.  So a strand that passes the
page keeps its slot, and any two diagrams of a presentation have the same boxes in the same slots.

## Main results

* `Supplements.GraphHQFT.slotStart_eq`: a strand that passes keeps its slot.
* `Supplements.GraphHQFT.takes_iff`: two diagrams have the same boxes in the same slots.
-/

open Set
open Braid (strandPerm)
open RibbonGraphB (level)
open FieldTheoryResults.SurgeryHQFT (box spacePoint portPlace)

universe v'

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} {Q : SurgeryPresentation P}
  (D : ClosedBraidDiagram Q)

/-- A slot without a box belongs to a strand that passes, and conversely. -/
theorem exists_none_iff (top : Bool) (i : ℕ) :
    (∃ q, D.boxes[q]? = some none ∧ slotStart (boxWidth P top) D.boxes q = i) ↔
      i < D.slots ∧ ∀ c, ¬ Takes D top c i := by
  have hb (c : P.Box Q.components) {q : ℕ} (h : D.boxes[q]? = some (some c)) :
      slotsBefore (boxWidth P top) D.boxes c = slotStart (boxWidth P top) D.boxes q :=
    slotsBefore_eq _ h (D.existsUnique_boxes c)
  constructor
  · rintro ⟨q, hq, hi⟩
    refine ⟨?_, ?_⟩
    · have h := slotStart_mono (boxWidth P top) (boxes := D.boxes)
        (Nat.succ_le_of_lt (List.getElem?_eq_some_iff.1 hq).1)
      rw [Nat.succ_eq_add_one, slotStart_succ _ hq, slotStart_length, D.sum_width] at h
      exact hi ▸ h
    rintro c ⟨j, hj, hij⟩
    obtain ⟨q', hq', -⟩ := D.existsUnique_boxes c
    rw [hb c hq'] at hij
    obtain rfl := entry_unique (boxWidth P top) hq hq' (i := i)
      ⟨hi.le, by rw [← hi]; exact Nat.lt_succ_self _⟩
      ⟨by omega, by rw [hij]; exact Nat.add_lt_add_left hj _⟩
    simp [hq] at hq'
  · rintro ⟨hn, hi⟩
    obtain ⟨q, a, hq, h₀, h₁⟩ := exists_entry (boxWidth P top) D.boxes (i := i)
      (by rwa [D.sum_width])
    rcases a with _ | c
    · exact ⟨q, hq, by simp at h₁; omega⟩
    · refine (hi c ⟨i - slotStart (boxWidth P top) D.boxes q, ?_, ?_⟩).elim
      · simp at h₁
        omega
      · rw [hb c hq]
        omega

variable {D} in
/-- A slot has one box. -/
theorem Takes.eq {top : Bool} {c c' : P.Box Q.components} {i : ℕ} (h : Takes D top c i)
    (h' : Takes D top c' i) : c = c' := by
  obtain ⟨q, hq, -⟩ := D.existsUnique_boxes c
  obtain ⟨q', hq', -⟩ := D.existsUnique_boxes c'
  obtain ⟨j, hj, hi⟩ := h
  obtain ⟨j', hj', hi'⟩ := h'
  rw [slotsBefore_eq _ hq (D.existsUnique_boxes c)] at hi
  rw [slotsBefore_eq _ hq' (D.existsUnique_boxes c')] at hi'
  obtain rfl := entry_unique (boxWidth P top) hq hq' (i := i)
    ⟨by omega, by rw [hi]; exact Nat.add_lt_add_left hj _⟩
    ⟨by omega, by rw [hi']; exact Nat.add_lt_add_left hj' _⟩
  simpa [hq] using hq'

/-- The same slots are free of boxes on both edges of the page. -/
theorem free_iff (i : ℕ) : (∀ c, ¬ Takes D false c i) ↔ ∀ c, ¬ Takes D true c i := by
  rcases le_or_gt D.slots i with hi | hi
  · exact ⟨fun _ c h => h.lt.not_ge hi, fun _ c h => h.lt.not_ge hi⟩
  lift i to Fin D.slots using hi
  constructor
  · intro h
    obtain ⟨k, m, j, hk, hj, rfl, -⟩ := exists_run i
    rcases Nat.eq_zero_or_pos j with rfl | h₀
    · obtain ⟨c, hc⟩ := hk.start
      exact (h c hc).elim
    · exact hk.free j h₀ hj true
  · intro h
    obtain ⟨k, m, j, hk, hj, hi, -⟩ := exists_run ((strandPerm D.word).symm i)
    have hi : (strandPerm D.word ^ (j + 1)) k = i := by
      rw [pow_succ', Equiv.Perm.mul_apply, hi, Equiv.apply_symm_apply]
    rcases (Nat.succ_le_of_lt hj).eq_or_lt with rfl | h₁
    · obtain ⟨c, hc⟩ := hk.finish
      exact (h c (hi ▸ hc)).elim
    · exact hi ▸ hk.free (j + 1) j.succ_pos h₁ false

/-- **A strand that passes the page keeps its slot.** -/
theorem slotStart_eq {q : ℕ} (hq : D.boxes[q]? = some none) :
    slotStart (boxWidth P false) D.boxes q = slotStart (boxWidth P true) D.boxes q :=
  slotStart_congr (fun i => by simp only [exists_none_iff, free_iff]) hq

variable {D}

/-- **A strand that passes the page** belongs to an arc. -/
theorem exists_arc_of_free {i : ℕ} (hi : i < D.slots) {top : Bool} (h : ∀ c, ¬ Takes D top c i) :
    ∃ r, ∀ top, ∃ s ∈ Icc (0 : ℝ) 1,
      arcPoint Q r s = place Q (spacePoint D.slots i (edgeAngle top)) := by
  have hpi := Real.pi_pos
  lift i to Fin D.slots using hi
  obtain ⟨k, m, j, hk, hj, rfl, r, hr⟩ := exists_run i
  have h₀ : j ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hk.start
    cases top
    exacts [h c hc, (free_iff D _).2 h c hc]
  have h₀ : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h₀
  have h₁ : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
  refine ⟨r, fun top => ?_⟩
  obtain ⟨ha₁, ha₂⟩ := abs_le.1 (abs_edgeAngle top).le
  obtain ⟨s, hs, h⟩ := hr (edgeAngle top + (j : ℤ) * (2 * Real.pi)) (by
    push_cast
    constructor <;> nlinarith)
  rw [strandPoint_add, zpow_natCast, strandPoint_of_abs_le _ _ (abs_edgeAngle_le top)] at h
  exact ⟨s, hs, h⟩

/-- Arcs that meet are equal. -/
theorem arc_eq_of_arcPoint_eq {r r' : Fin Q.stabilised.graph.arcs} {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (h : arcPoint Q r s = arcPoint Q r' s') :
    r = r' := by
  by_contra hne
  exact (Q.stabilised.graph.arc_disjoint _ _ hne).ne_of_mem
    (mem_image_of_mem _ (mem_box_line hs)) (mem_image_of_mem _ (mem_box_line hs')) h

/-- An arc that turns passes the slots of its turn. -/
theorem exists_turn_point {top : Bool} {a : P.graph.Turn} {i : ℕ}
    (h : Takes D top (.inl (.inr a)) i) : ∃ s ∈ Icc (0 : ℝ) 1,
      arcPoint Q (Q.arc (.inl a.1.1)) s = place Q (spacePoint D.slots i (edgeAngle top)) := by
  obtain ⟨τ, hτ, -, -, -, -, H⟩ := exists_turn D a
  obtain ⟨e, he⟩ := H top i h
  exact ⟨τ e, hτ e, he⟩

/-- A coupon or a turn. -/
theorem coupon_or_turn (c : P.Box Q.components) :
    (∃ c' : Fin P.graph.coupons ⊕ Fin Q.components, c = c'.map .inl id) ∨
      ∃ a, c = .inl (.inr a) := by
  rcases c with (c | a) | i
  exacts [.inl ⟨.inl c, rfl⟩, .inr ⟨a, rfl⟩, .inl ⟨.inr i, rfl⟩]

section Two

variable (D) (D' : ClosedBraidDiagram Q)

/-- Two diagrams have the coupons in the same slots. -/
theorem takes_coupon {top : Bool} {c : Fin P.graph.coupons ⊕ Fin Q.components} {i : ℕ}
    (h : Takes D top (c.map .inl id) i) : Takes D' top (c.map .inl id) i := by
  have hi := h.lt
  obtain ⟨j, hj, rfl⟩ := h
  have hi' := Takes.lt (D := D') ⟨j, hj, rfl⟩
  have hq : (portPlace (boxWidth P top (c.map .inl id)) j (1 / 2), level top, (0 : ℝ)) ∈ box :=
    ⟨portPlace_slot_mem hj, RibbonGraph.level_mem top, by norm_num⟩
  have H := (D.coupon_eq c _ hq).symm.trans (D'.coupon_eq c _ hq)
  rw [drawnBox_slot hj (by simp), drawnBox_slot hj (by simp)] at H
  rw [← DiagramPicture.slots_eq D D'] at H hi'
  have := (eq_of_place_edge (D := D) (i := ⟨_, hi⟩) (i' := ⟨_, hi'⟩) H).1
  exact ⟨j, hj, Fin.mk.inj this⟩

/-- Two diagrams have the same free slots. -/
theorem exists_takes {top : Bool} {c : P.Box Q.components} {i : ℕ} (h : Takes D top c i) :
    ∃ c, Takes D' top c i := by
  by_contra! hf
  obtain ⟨r, hr⟩ := exists_arc_of_free (DiagramPicture.slots_eq D D' ▸ h.lt) hf
  rw [← DiagramPicture.slots_eq D D'] at hr
  have hf (top) (c) : ¬ Takes D' top c i := by
    revert c
    cases top <;> cases ‹Bool›
    exacts [hf, (free_iff D' i).2 hf, (free_iff D' i).1 hf, hf]
  have ht (top) : ∃ a, Takes D top (.inl (.inr a)) i ∧ Q.arc (.inl a.1.1) = r := by
    obtain ⟨c, hc⟩ : ∃ c, Takes D top c i := by
      by_contra! h'
      cases top <;> cases ‹Bool›
      exacts [h' c h, (free_iff D i).1 h' c h, (free_iff D i).2 h' c h, h' c h]
    obtain ⟨c, rfl⟩ | ⟨a, rfl⟩ := coupon_or_turn c
    · exact (hf top _ (takes_coupon D D' hc)).elim
    · obtain ⟨s, hs, e⟩ := exists_turn_point hc
      obtain ⟨s', hs', e'⟩ := hr top
      exact ⟨a, hc, arc_eq_of_arcPoint_eq hs hs' (e.trans e'.symm)⟩
  obtain ⟨a, ⟨j, hj, -⟩, ha⟩ := ht false
  obtain ⟨a', ⟨j', hj', -⟩, ha'⟩ := ht true
  obtain rfl := turn_ext (Sum.inl_injective (Q.arc.injective (ha.trans ha'.symm)))
  simp only [boxWidth] at hj hj'
  cases h : a.1.2 <;> simp [h] at hj hj'

/-- **Two diagrams have the same boxes in the same slots.** -/
theorem takes_of_takes {top : Bool} {c : P.Box Q.components} {i : ℕ} (h : Takes D top c i) :
    Takes D' top c i := by
  obtain ⟨c, rfl⟩ | ⟨a, rfl⟩ := coupon_or_turn c
  · exact takes_coupon D D' h
  obtain ⟨c, hc⟩ := exists_takes D D' h
  obtain ⟨c, rfl⟩ | ⟨a', rfl⟩ := coupon_or_turn c
  · have := (takes_coupon D' D hc).eq h
    rcases c with c | c <;> simp at this
  · obtain ⟨s, hs, e⟩ := exists_turn_point h
    obtain ⟨s', hs', e'⟩ := exists_turn_point hc
    rw [← DiagramPicture.slots_eq D D'] at e'
    obtain rfl := turn_ext (Sum.inl_injective (Q.arc.injective
      (arc_eq_of_arcPoint_eq hs hs' (e.trans e'.symm))))
    exact hc

/-- Two diagrams have the same boxes in the same slots. -/
theorem takes_iff {top : Bool} {c : P.Box Q.components} {i : ℕ} :
    Takes D top c i ↔ Takes D' top c i :=
  ⟨takes_of_takes D D', takes_of_takes D' D⟩

end Two

end Supplements.GraphHQFT

end
