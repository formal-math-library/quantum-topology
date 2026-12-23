import Canon.Other.Proofs.Lemmas.Braid.Labelled.Closure
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Closure
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram

/-!
# The closed link of a word as a labelled closure

The components of the closed link of a word through the positions at its top label the positions,
so the closed link with its blackboard framing is a labelled closure of the braid of the word.

## Main results

* `Canon.BraidWord.labelsPositions_of_place`: such a naming labels the positions.
* `Canon.BraidWord.componentAt_eq_iff`: positions on one component are those on one cycle.
* `Canon.BraidWord.exists_labelsPositions_closedLink`
* `Canon.BraidWord.exists_isLabelledClosure_closedLink`
-/

noncomputable section

namespace Canon.BraidWord

open BraidGroup

variable {n : ℕ} (w : BraidWord n)

/-- Two positions lie on one component of the closed link exactly when they lie on one cycle of
the permutation. -/
theorem componentAt_eq_iff (p q : Fin n) :
    w.componentAt p = w.componentAt q ↔ (toPerm (ofWord w)).SameCycle p q :=
  (w.closedSystem.componentEquiv.apply_eq_iff_eq.trans Quotient.eq).trans
    Equiv.Perm.sameCycle_inv

/-- The component through a position goes through the position that the braid sends it to. -/
theorem componentAt_toPerm (p : Fin n) :
    w.componentAt (toPerm (ofWord w) p) = w.componentAt p :=
  (w.componentAt_eq_iff _ _).2 (Equiv.Perm.SameCycle.refl _ _).apply_left

/-- Every component of the closed link passes through a position at the top. -/
theorem componentAt_surjective : Function.Surjective w.componentAt :=
  w.closedSystem.componentOf_surjective

/-- The position in a layer of the front or back strand, as a slot at the top of the crossing. -/
private lemma strand_eq_topOf (j : Fin w.length) (b : Bool) :
    (if b then frontStrand w j else backStrand w j) =
      topOf w j (w.slotPos (j, w.closureDiagram.inSlot j b)) := by
  have h : (posAbove w j).symm = toPerm (ofWord (w.take j)) := by
    simp [posAbove, Layer.bottom_ofWord]
    rfl
  simp only [frontStrand, backStrand, h, topOf, List.get_eq_getElem]
  cases hs : (w[(j : ℕ)]).2 <;> cases b <;>
    simp [slotPos, LinkDiagram.inSlot, closureDiagram, slotIsRight, hs]

/-- A naming of the components through the positions that separates the cycles labels the
positions, when each crossing lies on the components of its two strands. -/
theorem labelsPositions_of_place {L : Link}
    {place : Fin w.closureDiagram.numCrossings × Bool → Fin L.numComponents × ℝ}
    (f : Fin n → Fin L.numComponents)
    (hf : ∀ p q, f p = f q ↔ (toPerm (ofWord w)).SameCycle p q)
    (hplace : ∀ (j : Fin w.length) (b : Bool),
      (place (j, b)).1 = f (if b then frontStrand w j else backStrand w j)) :
    w.LabelsPositions L place f := by
  have hfix : ∀ {p : Fin n}, (∀ c, ¬ w.Touches c p) → ∀ q, f q = f p → q = p := fun hp q h =>
    (Equiv.Perm.SameCycle.eq_of_right ((hf q _).1 h)
      (toPerm_eq_self_of_untouched (not_isTouched_iff.2 hp)))
  refine ⟨fun c b hfirst => ?_, fun p hp q hq h => hfix hq p h, fun p hp x hx => ?_⟩
  · rw [hplace c b, strand_eq_topOf, topOf_eq_of_untouched (Nat.zero_le _) c.isLt.le _
      (fun c' _ hc' => hfirst c' hc'), topOf_zero]
  · obtain ⟨c, b⟩ := x
    have hq := hfix hp _ ((congrArg f (strand_eq_topOf w c b)).symm.trans
      ((hplace c b).symm.trans hx))
    have hpq : toPerm (ofWord (w.take c)) p = p :=
      (topOf_eq_of_untouched (Nat.zero_le _) c.isLt.le p fun c' _ _ => hp c').trans (topOf_zero p)
    have hpos := (toPerm (ofWord (w.take c))).injective (hq.trans hpq.symm)
    exact hp c (hpos ▸ w.touches_slotPos _)

/-- The closed link of a word has a placing of the crossings whose labels are the components
through the positions. -/
theorem exists_labelsPositions_closedLink : w.closedLink.IsGeneric ∧
    ∃ place, w.closureDiagram.IsProjectionVia w.closedLink place ∧
      w.LabelsPositions w.closedLink place w.componentAt := by
  obtain ⟨hg, place, hs, hplace⟩ := w.exists_isProjectionVia_closedLink
  exact ⟨hg, place, hs, w.labelsPositions_of_place _ w.componentAt_eq_iff hplace⟩

/-- The closed link of a word, framed by the blackboard, is a labelled closure of its braid. -/
theorem exists_isLabelledClosure_closedLink : ∃ hg : w.closedLink.IsGeneric,
    IsLabelledClosure (ofWord w) (w.closedLink.blackboard hg.immersed) w.componentAt := by
  obtain ⟨hg, place, hs, hl⟩ := w.exists_labelsPositions_closedLink
  exact ⟨hg, w, rfl, w.closedLink, hg, place, Equiv.refl _, hs, hl,
    SpatialFramedLink.isIsotopicVia_refl _⟩

end Canon.BraidWord

end
