import Canon.Other.Proofs.Lemmas.Knot.Flyping.FlipSlots

/-!
# The pushed lower sphere in the classes of a flip

The image of a point of the pushed state in the flip of the state carries every arc of the pushed
lower sphere into one class.

## Main results

* `Canon.Flyping.Leaf.tie_flipImage`
-/

namespace Canon.Flyping.Leaf

open Relation

variable {C : Type} {F : Frame C} {S : State F} {L : Leaf S} {T : S.TopRegion} {γ : S.TopNode}
  (hL : ∀ g, L.Region g ↔ S.regionAt g = T) (hγ : S.IsBoundary T γ)

include hL

/-- The points at the two ends of a run between events are tied, seen from one side. -/
theorem tie_nextEnd (k : C × Bool) {j j' : Fin (S.numEvents k.1)} (hs : L.IsRunStart k.1 j)
    (hn : L.nextEnd k.1 j = some j') :
    S.Tie T γ (.inl (.inl (.inl (.inr ⟨(k.1, !k.2), j⟩))))
      (.inl (.inl (.inl (.inr ⟨(k.1, !k.2), j'⟩)))) := by
  obtain ⟨-, hlt, hmin⟩ := L.nextEnd_spec hn
  refine .trans _ _ _ (State.tie_event_node k j (.inr rfl) (L.onLeaf_of_inRun hL hs.2))
    (.trans _ _ _ (L.tie_node_of_inRun hL k (Fin.succ_le_castSucc_iff.2 hlt) hs.2
      fun l hl hl' he => ?_) (.symm _ _ (State.tie_event_node k j' (.inl rfl)
        (L.onLeaf_of_inRun hL (L.isRunStop_nextEnd hs hn).2))))
  rw [Fin.succ_le_castSucc_iff] at hl hl'
  exact (hl'.trans_le (hmin l he hl)).false

/-- The point at the event from which a side of a pushed event starts is tied to the event. -/
theorem tie_eventOrigin (k k' : C × Bool) (hk : k'.1 = k.1) (j : Fin (S.numEvents k.1)) :
    S.Tie T γ (.inl (.inl (.inl (.inr ⟨(k.1, !k.2), j⟩))))
      (.inl (.inl (.inl (.inr ⟨(k.1, !k.2), hk ▸ L.eventOrigin k' (hk ▸ j)⟩)))) := by
  obtain ⟨c, b⟩ := k
  obtain ⟨c', b'⟩ := k'
  obtain rfl : c' = c := hk
  unfold eventOrigin
  split_ifs with h
  · rcases hn : L.nextEnd c' j with _ | j'
    · simp
      exact .refl _
    · simp
      exact tie_nextEnd hL (c', b) h.1 hn
  · exact .refl _

/-- A point of a black face of the pushed state has the image of its origin in the lower
sphere. -/
theorem tie_holeBottom (q : L.pushedMarks.HoleItem) :
    S.Tie T γ (L.flipImage T (.inl (L.pushedMarks.holeBottom q)))
      (.inl (.inl (S.holeBottom (L.holeOrigin q)))) := by
  rcases q with l | ⟨⟨c, b⟩, i⟩
  · exact .refl _
  · exact .trans _ _ _
      (.symm _ _ (tie_eventOrigin hL (c, b) (c, !b) rfl (L.stayingEvent c i)))
      (tie_eventOrigin hL (c, b) (c, b) rfl (L.stayingEvent c i))

include hγ

/-- Following a chord in a white face through the joins stays in one class. -/
theorem tie_faceMate_partner (p : S.FaceItem) :
    S.Tie T γ (.inl (.inl (.inl p))) (.inl (.inl (.inl (L.partner (S.faceMate p))))) := by
  refine .trans _ _ _ (State.tie_faceMate hγ p) ?_
  generalize S.faceMate p = q
  by_cases hq : ∃ r, L.Joined q r
  swap
  · rw [L.partner_of_not hq]
    exact .refl _
  obtain ⟨r, hr⟩ := hq
  rw [L.partner_eq hr]
  have key : ∀ {p q}, L.IsJoin p q →
      S.Tie T γ (.inl (.inl (.inl p))) (.inl (.inl (.inl q))) := by
    rintro p q ⟨⟨c, b⟩, j, j', rfl, rfl, hs, hn, -, -⟩
    cases b
    · exact tie_nextEnd hL (c, true) hs hn
    · exact tie_nextEnd hL (c, false) hs hn
  exact hr.elim key fun h => .symm _ _ (key h)

/-- Following a chord in a black face through the joins and the cancelled pairs stays in one
class. -/
theorem tie_holeMate_partner [Finite C] (p : S.HoleItem) :
    S.Tie T γ (.inl (.inl (S.holeBottom p)))
      (.inl (.inl (S.holeBottom (L.holePartner (S.holeMate p))))) := by
  refine .trans _ _ _ (State.tie_holeMate hγ p) ?_
  generalize S.holeMate p = q
  by_cases hq : ∃ r, L.HoleJoined q r
  swap
  · rw [show L.holePartner q = q from dif_neg hq]
    exact .refl _
  obtain ⟨r, hr⟩ := hq
  rw [L.holePartner_eq hr]
  have key : ∀ {p q}, L.IsCancelled p q →
      S.Tie T γ (.inl (.inl (S.holeBottom p))) (.inl (.inl (S.holeBottom q))) := by
    rintro p q ⟨e, hc, h2, rfl, rfl⟩
    exact .trans _ _ _ (tie_cancelled hL hγ e hc _ (by simp))
      (.symm _ _ (tie_cancelled hL hγ e hc _ (by simp)))
  rcases hr with h | h | ⟨v, w, rfl, rfl, h⟩
  · exact key h
  · exact .symm _ _ (key h)
  · have side : ∀ {v w : S.Event}, L.IsJoin (.inr v) (.inr w) →
        S.Tie T γ (.inl (.inl (S.holeBottom (.inr v)))) (.inl (.inl (S.holeBottom (.inr w)))) := by
      rintro v w ⟨k, j, j', hv, hw, hs, hn, -, -⟩
      cases hv
      cases hw
      exact tie_nextEnd hL k hs hn
    exact h.elim side fun h => .symm _ _ (side h)

/-- The arcs under the crossings and to the band points of the pushed state stay in one class. -/
theorem tie_flipImage_across [Finite C] (c : C) (h : L.pushedMarks.band c = false) :
    S.Tie T γ (L.flipImage T (L.pushedMarks.lastPoint (F.under.symm (c, false))))
      (L.flipImage T (L.pushedMarks.lastPoint (F.under.symm (c, true)))) := by
  have hB : ¬ L.BecomesBand c := by simpa [pushedMarks] using h
  have hb : S.band c = false := by
    by_contra hb
    exact hB (.inl (by simpa using hb))
  by_cases hr : L.InRun c (Fin.last _)
  · have hne : ∃ l, L.IsRunEnd c l := by
      by_contra hne
      push Not at hne
      exact hB (.inr ⟨(L.inRun_iff_of_no_end c (Fin.zero_le _) fun l _ _ => hne l).1 hr,
        Finset.eq_empty_of_forall_notMem fun l hl => hne l (L.mem_runEnds.1 hl)⟩)
    obtain ⟨l, hl⟩ := hne
    obtain ⟨j, hj⟩ := L.exists_lastEnd hl
    have key : ∀ x : Bool, S.Tie T γ
        (L.flipImage T (L.pushedMarks.lastPoint (F.under.symm (c, x))))
        (S.flipNode T (c, !L.survivor c j) (Fin.last _)) := by
      intro x
      have hu : F.under (F.under.symm (c, x)) = (c, x) := F.under.apply_symm_apply _
      generalize F.under.symm (c, x) = e at hu
      by_cases hx : L.survivor c j = x
      · have hback : L.HasBack e := by
          show ∃ i, L.lastEnd (F.under e).1 = some i ∧ L.InRun (F.under e).1 (Fin.last _) ∧
            L.survivor (F.under e).1 i = (F.under e).2
          rw [hu]
          exact ⟨j, hj, hr, hx⟩
        have := tie_lastPoint_of_back (γ := γ) hL e hback
        rw [hu] at this
        rw [hx]
        exact this
      · have hback : ¬ L.HasBack e := by
          show ¬ ∃ i, L.lastEnd (F.under e).1 = some i ∧ L.InRun (F.under e).1 (Fin.last _) ∧
            L.survivor (F.under e).1 i = (F.under e).2
          rw [hu]
          rintro ⟨i, hi, -, hσ⟩
          rw [hj] at hi
          cases hi
          exact hx hσ
        refine .trans _ _ _ (tie_lastPoint hL hγ e hback) ?_
        have hon : S.OnLeaf T (F.under e) (Fin.last _) := by
          rw [hu]
          exact L.onLeaf_of_inRun hL hr
        have := tie_below_of_onLeaf hL hγ e hon
        rw [hu] at this
        rwa [show (!L.survivor c j) = x by cases x <;> simpa using hx]
    exact .trans _ _ _ (key false) (.symm _ _ (key true))
  · have key : ∀ x : Bool, S.Tie T γ
        (L.flipImage T (L.pushedMarks.lastPoint (F.under.symm (c, x))))
        (.inl (S.lastPoint (F.under.symm (c, x)))) := by
      intro x
      have hu : F.under (F.under.symm (c, x)) = (c, x) := F.under.apply_symm_apply _
      have hside : S.regionAt (.corner (c, x) (Fin.last _)) =
          S.regionAt (.whiteSide (F.under.symm (c, x)) (Fin.last _)) :=
        S.regionAt_of_faceStep (.inl (.under (c, x)))
      generalize F.under.symm (c, x) = e at hu hside
      have hback : ¬ L.HasBack e := by
        show ¬ ∃ i, L.lastEnd (F.under e).1 = some i ∧ L.InRun (F.under e).1 (Fin.last _) ∧
          L.survivor (F.under e).1 i = (F.under e).2
        rw [hu]
        exact fun ⟨_, _, h, _⟩ => hr h
      refine .trans _ _ _ (tie_lastPoint hL hγ e hback) (tie_below_of_not hL hγ e fun hw => hr ?_)
      have hapart := L.not_both c hb (Fin.last _)
      have hin : L.Region (.corner (c, x) (Fin.last _)) := (hL _).2 (hside.trans hw)
      unfold InRun
      cases x <;> tauto
    exact .trans _ _ _ (key false) (.trans _ _ _
      (.rel _ _ (.link (.across c hb))) (.symm _ _ (key true)))

/-- The arc to a band point of the pushed state stays in one class. -/
theorem tie_flipImage_toBand [Finite C] (k : C × Bool) (h : L.pushedMarks.band k.1 = true) :
    S.Tie T γ (L.flipImage T (L.pushedMarks.lastPoint (F.under.symm k)))
      (S.flipNode T k 0) := by
  have hB : L.BecomesBand k.1 := by simpa [pushedMarks] using h
  have hnone : ∀ l, ¬ L.IsRunEnd k.1 l := fun l => (L.not_isRunEnd_of_becomesBand hB l).1
  have hu : F.under (F.under.symm k) = k := F.under.apply_symm_apply _
  have hside : S.regionAt (.corner k (Fin.last _)) =
      S.regionAt (.whiteSide (F.under.symm k) (Fin.last _)) :=
    S.regionAt_of_faceStep (.inl (.under k))
  have htoBand : ∀ hb : S.band k.1 = true,
      S.Tie T γ (.inl (S.lastPoint (F.under.symm k))) (.inl (.inr ⟨k, hb⟩)) := fun hb =>
    .rel _ _ (.link (.toBand k hb))
  generalize F.under.symm k = e at hu hside htoBand
  have hback : ¬ L.HasBack e := by
    show ¬ ∃ i, L.lastEnd (F.under e).1 = some i ∧ L.InRun (F.under e).1 (Fin.last _) ∧
      L.survivor (F.under e).1 i = (F.under e).2
    rw [hu]
    exact fun ⟨i, hi, _, _⟩ => hnone i (L.lastEnd_spec hi).1
  refine .trans _ _ _ (tie_lastPoint hL hγ e hback) ?_
  by_cases hon : S.OnLeaf T k (Fin.last _)
  · have hon' : S.OnLeaf T (F.under e) (Fin.last _) := by rw [hu]; exact hon
    have := tie_below_of_onLeaf hL hγ e hon'
    rw [hu] at this
    refine .trans _ _ _ this ?_
    rcases hB with hb | ⟨h0, -⟩
    · rw [S.fin_eq_zero_of_band hb (Fin.last _)]
      exact .refl _
    · exact .symm _ _ (L.tie_node_of_inRun hL k (Fin.zero_le _) h0 fun l _ _ => hnone l)
  · have hb : S.band k.1 = true := hB.resolve_right fun h0 => hon
      (L.onLeaf_of_inRun hL ((L.inRun_iff_of_no_end k.1 (Fin.zero_le _) fun l _ _ => hnone l).2
        h0.1))
    refine .trans _ _ _ (tie_below_of_not hL hγ e fun hw => hon (.inl (hside.trans hw)))
      (.trans _ _ _ (htoBand hb) ?_)
    rw [S.fin_eq_zero_of_band hb (Fin.last _)] at hon
    rw [State.flipNode_of_not hon]
    simp [Marks.firstPoint, Marks.listPoint, S.listLength_band hb, hb]
    exact .refl _

/-- **The pushed lower sphere in a flip.** Each arc of the pushed lower sphere has its ends in one
class of the flip. -/
theorem tie_flipImage [Finite C] {a b : L.pushed.Point} (h : L.pushed.BottomStep a b) :
    S.Tie T γ (L.flipImage T a) (L.flipImage T b) := by
  rcases h with ⟨p, rfl, rfl⟩ | h | ⟨q, rfl, rfl⟩
  · exact Quotient.exact (apply_isFirstReturn L.isFirstReturn_pushedMate
      (g := fun p : S.FaceItem => Quotient.mk (EqvGen.setoid (S.FlipStep T γ (S.bandTies T)))
        (.inl (.inl (.inl p))))
      (fun p => (Quotient.sound (tie_faceMate_partner hL hγ p)).symm) p).symm
  · cases h with
    | rung l h => exact tie_letter_listPoint hL hγ l.1 l.2 h
    | across c h => exact tie_flipImage_across hL hγ c h
    | toBand k h => exact tie_flipImage_toBand hL hγ k h
  · refine .trans _ _ _ (tie_holeBottom hL q)
      (.trans _ _ _ ?_ (.symm _ _ (tie_holeBottom hL _)))
    exact Quotient.exact (apply_isFirstReturn L.isFirstReturn_pushedHoleMate
      (g := fun q : S.HoleItem => Quotient.mk (EqvGen.setoid (S.FlipStep T γ (S.bandTies T)))
        (.inl (.inl (S.holeBottom q))))
      (fun q => (Quotient.sound (tie_holeMate_partner hL hγ q)).symm) q).symm

end Canon.Flyping.Leaf
