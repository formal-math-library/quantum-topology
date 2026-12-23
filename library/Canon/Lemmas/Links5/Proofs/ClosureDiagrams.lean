import Canon.Braid.ClosureDiagram
import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Other.Proofs.Braid.Closure

/-!
# The two closure diagrams of a braid word agree

`Braid.closureDiagram w` numbers the ends at every crossing from the one below on the right;
`Canon.BraidWord.closureDiagram w` begins with the end at which the lower strand enters.  The
codes of the two diagrams differ by this relabelling, which carries the directions of one to
those of the other.

## Main results

* `Links5.ClosureDiagrams.isoCarrying`: the relabelling, with the directions.
-/

namespace Links5.ClosureDiagrams

open Diagram Diagram.PD

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The turn of the labels at the crossing of a letter: its first end in the one diagram is the
third end in the other for a generator, and the fourth for an inverse. -/
def closureTurn (c : Fin w.length) : ZMod 4 :=
  if (w.get c).2 then 2 else 3

/-- A letter moves a strand position exactly when it is one of its two positions. -/
theorem touches_iff (c : Fin w.length) (p : Fin n) :
    Canon.BraidWord.Touches w c p ↔
      (p : ℕ) = (w.get c).1.val ∨ (p : ℕ) = (w.get c).1.val + 1 := by
  simp only [Canon.BraidWord.Touches, Canon.BraidGroup.left, Canon.BraidGroup.right, Fin.ext_iff]

/-- The letter after a given one along a strand position is the same in both diagrams. -/
theorem nextCrossing_eq (p : Fin n) :
    Canon.BraidWord.nextCrossing w p = Braid.nextLetterAt w p := by
  unfold Canon.BraidWord.nextCrossing Braid.nextLetterAt Braid.lettersAt
  refine congrArg List.formPerm (List.filter_congr fun c _ => ?_)
  exact decide_eq_decide.2 (touches_iff w c p)

/-- Corresponding ends lie at the same strand position. -/
theorem slotPos_closureTurn (c : Fin w.length) (i : ZMod 4) :
    (Canon.BraidWord.slotPos w (c, i + closureTurn w c) : ℕ) = Braid.dartPosition w (c, i) := by
  have key : ∀ (b : Bool) (i : ZMod 4), Canon.BraidWord.slotIsRight b
      (i + (if b then 2 else 3) : ZMod 4) = decide (i = 0 ∨ i = 1) := by decide
  unfold Canon.BraidWord.slotPos Braid.dartPosition closureTurn
  rw [key]
  simp only [decide_eq_true_eq]
  split_ifs <;> rfl

/-- The ends below a crossing are those at which the strands leave it. -/
theorem slotIsOut_closureTurn (c : Fin w.length) (i : ZMod 4) :
    Canon.BraidWord.slotIsOut w (c, i + closureTurn w c) = decide (i = 0 ∨ i = 3) := by
  have key : ∀ (b : Bool) (i : ZMod 4), (![false, b, true, !b] : Fin 4 → Bool)
      (i + (if b then 2 else 3) : ZMod 4) = decide (i = 0 ∨ i = 3) := by decide
  exact key (w.get c).2 i

/-- The end of a crossing above or below at one of its strand positions, in both diagrams. -/
theorem slotAt_eq (c : Fin w.length) (p : Fin n) (out : Bool)
    (h : Canon.BraidWord.Touches w c p) :
    (Canon.BraidWord.slotAt (w.get c).2 out (decide (p = Canon.BraidGroup.right (w.get c).1)) :
      ZMod 4) = Braid.dartAt w c p out + closureTurn w c := by
  have key : ∀ (b out r : Bool), (Canon.BraidWord.slotAt b out r : ZMod 4) =
      (if r then (if out then 0 else 1) else (if out then 3 else 2)) + (if b then 2 else 3) := by
    decide
  rw [key]
  unfold Braid.dartAt closureTurn
  have hl : (p = Canon.BraidGroup.right (w.get c).1) ↔ ¬ (p : ℕ) = (w.get c).1.val := by
    rw [touches_iff] at h
    simp only [Canon.BraidGroup.right, Fin.ext_iff]
    omega
  by_cases hp : (p : ℕ) = (w.get c).1.val
  · rw [decide_eq_false (fun h' => hl.1 h' hp), if_pos hp]
    rfl
  · rw [decide_eq_true (hl.2 hp), if_neg hp]
    rfl

/-- **The closure diagrams of a braid word agree**: they are relabellings of each other, and the
strands run the same way. -/
theorem isoCarrying (h : (Canon.BraidWord.closureDiagram w).IsPlanar) :
    (Braid.closureDiagram w).IsoCarrying
      (ofUnoriented (Canon.BraidWord.closureDiagram w).toUnorientedDiagram h)
      (Braid.closureOrientation w).out (ofLinkOrientation _ h).out := by
  refine ⟨?_, Equiv.refl _, closureTurn w, fun c i => ?_, fun c i => ?_, fun c i => ?_⟩
  · show (Finset.univ.filter fun p : Fin n =>
        ∀ a ∈ w, p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1).card =
      (Finset.univ.filter fun p => ∀ c, ¬ Canon.BraidWord.Touches w c p).card
    refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
    constructor
    · intro hp c hc
      rcases (touches_iff w c p).1 hc with hc | hc
      · exact (hp _ (List.get_mem w c)).1 hc
      · exact (hp _ (List.get_mem w c)).2 hc
    · intro hp a ha
      obtain ⟨c, rfl⟩ := List.get_of_mem ha
      exact ⟨fun hc => hp c ((touches_iff w c p).2 (Or.inl hc)),
        fun hc => hp c ((touches_iff w c p).2 (Or.inr hc))⟩
  · set x : Fin w.length × Fin 4 := (c, i + closureTurn w c)
    have hp := slotPos_closureTurn w c i
    have ho := slotIsOut_closureTurn w c i
    show Canon.BraidWord.closureEdge w x = ((Braid.closureEdge w (c, i)).1,
      (Braid.closureEdge w (c, i)).2 + closureTurn w (Braid.closureEdge w (c, i)).1)
    have ht : Canon.BraidWord.Touches w (Canon.BraidWord.closureEdge w x).1
        (Canon.BraidWord.slotPos w x) := by
      have := Canon.BraidWord.touches_slotPos w (Canon.BraidWord.closureEdge w x)
      rwa [Canon.BraidWord.slotPos_closureEdge] at this
    have hc : (Canon.BraidWord.closureEdge w x).1 = (Braid.closureEdge w (c, i)).1 := by
      unfold Canon.BraidWord.closureEdge Braid.closureEdge
      rw [nextCrossing_eq, hp, ho]
      by_cases hi : i = 0 ∨ i = 3
      · simp [hi, x]
      · simp [hi, x]
    refine Prod.ext hc ?_
    rw [← hc]
    refine (slotAt_eq w _ _ _ ht).trans ?_
    rw [hp, ho, hc]
    unfold Braid.closureEdge
    by_cases hi : i = 0 ∨ i = 3
    · simp only [hi, decide_true, Bool.not_true, if_true]
      rfl
    · simp only [hi, decide_false, Bool.not_false, if_false]
      rfl
  · have key : ∀ (b : Bool) (i : ZMod 4),
        (decide (i + (if b then 2 else 3) = 1 ∨ i + (if b then 2 else 3) = 3) == true) =
          (decide (i = 1 ∨ i = 3) == b) := by decide
    exact key (w.get c).2 i
  · exact slotIsOut_closureTurn w c i

end Links5.ClosureDiagrams
