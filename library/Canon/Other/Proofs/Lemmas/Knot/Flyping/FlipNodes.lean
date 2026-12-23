import Canon.Other.Proofs.Lemmas.Knot.Flyping.BandMerge
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Runs

/-!
# The nodes of a flip on vertical arcs

A flip ties the points of the lower sphere to the pieces on a leaf. At a black corner the node is
its piece on the leaf, or that of the white corner across when that lies on it, and without either
the first point of the edge from the corner. The points at the events of a crossing tie to the
nodes beside them, so the nodes of a run are tied to each other.

## Main definitions

* `Canon.Flyping.State.flipNode`: the node at a black corner.
* `Canon.Flyping.State.flipBelow`: the last point off the curve up to a place, or the node at the
  over end.

## Main results

* `Canon.Flyping.State.tie_faceMate`, `Canon.Flyping.State.tie_holeMate`
* `Canon.Flyping.Leaf.tie_node_of_inRun`
-/

namespace Canon.Flyping

open Relation

variable {C : Type} {F : Frame C}

namespace State

variable (S : State F) (T : S.TopRegion) (γ : S.TopNode)

/-- Two points or pieces are tied by a flip with the ties of bands. -/
abbrev Tie : S.Point ⊕ S.RegionPiece T → S.Point ⊕ S.RegionPiece T → Prop :=
  EqvGen (S.FlipStep T γ (S.bandTies T))

/-- The curve `γ` is the boundary of the region `T`. -/
def IsBoundary : Prop :=
  ∀ x, S.node x = γ ↔ S.regionAt (S.before x) = T ∨ S.regionAt (S.after x) = T

/-- The piece of a white face at a gap on the region. -/
def facePieceAt (g : S.Gap) (hg : S.IsFaceGap g) (h : S.regionAt g = T) :
    S.Point ⊕ S.RegionPiece T :=
  .inr (.inl ⟨Quotient.mk _ ⟨g, hg⟩, h⟩)

/-- The piece of a black face at a gap on the region. -/
def holePieceAt (g : S.Gap) (hg : S.IsHoleGap g) (h : S.regionAt g = T) :
    S.Point ⊕ S.RegionPiece T :=
  .inr (.inr ⟨Quotient.mk _ ⟨g, hg⟩, h⟩)

/-- A height on the vertical arc at a corner is on the region on one side at least. -/
def OnLeaf (k : C × Bool) (i : Fin (S.numEvents k.1 + 1)) : Prop :=
  S.regionAt (.corner k i) = T ∨ S.regionAt (.corner (k.1, !k.2) i) = T

open Classical in
/-- The node at a black corner: its piece on the region, or that of the white corner across, or
the first point of the edge from it. -/
noncomputable def flipNode (k : C × Bool) (i : Fin (S.numEvents k.1 + 1)) :
    S.Point ⊕ S.RegionPiece T :=
  if h : S.regionAt (.corner k i) = T then S.holePieceAt T (.corner k i) trivial h
  else if h' : S.regionAt (.corner (k.1, !k.2) i) = T then
    S.facePieceAt T (.corner (k.1, !k.2) i) trivial h'
  else .inl (S.firstPoint k)

open Classical in
/-- The last endpoint off `γ` among the first `n` of an edge, or the node at the over end. -/
noncomputable def flipBelow (e : C × Bool) : ℕ → S.Point ⊕ S.RegionPiece T
  | 0 => S.flipNode T e 0
  | n + 1 =>
    if h : ∃ hn : n < S.numEnds e, S.node (.inl (.inl ⟨e, ⟨n, hn⟩⟩)) ≠ γ then
      .inl (.inl (.inl (.inl ⟨e, ⟨n, h.1⟩⟩)))
    else flipBelow e n

variable {S T γ}

theorem flipNode_of_corner {k : C × Bool} {i : Fin (S.numEvents k.1 + 1)}
    (h : S.regionAt (.corner k i) = T) :
    S.flipNode T k i = S.holePieceAt T (.corner k i) trivial h := dif_pos h

theorem flipNode_of_across {k : C × Bool} {i : Fin (S.numEvents k.1 + 1)}
    (h : S.regionAt (.corner k i) ≠ T) (h' : S.regionAt (.corner (k.1, !k.2) i) = T) :
    S.flipNode T k i = S.facePieceAt T (.corner (k.1, !k.2) i) trivial h' :=
  (dif_neg h).trans (dif_pos h')

theorem flipNode_of_not {k : C × Bool} {i : Fin (S.numEvents k.1 + 1)}
    (h : ¬ S.OnLeaf T k i) : S.flipNode T k i = .inl (S.firstPoint k) :=
  (dif_neg fun e => h (.inl e)).trans (dif_neg fun e => h (.inr e))

/-- Gaps that follow each other round a white face are in one piece. -/
theorem facePieceAt_eq {g g' : S.Gap} (hstep : S.FaceStep g g') {hg : S.IsFaceGap g}
    {hg' : S.IsFaceGap g'} {h : S.regionAt g = T} {h' : S.regionAt g' = T} :
    S.facePieceAt T g hg h = S.facePieceAt T g' hg' h' :=
  congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (Quotient.sound (EqvGen.rel _ _ hstep)))

/-- Gaps that follow each other round a black face are in one piece. -/
theorem holePieceAt_eq {g g' : S.Gap} (hstep : S.HoleStep g g') {hg : S.IsHoleGap g}
    {hg' : S.IsHoleGap g'} {h : S.regionAt g = T} {h' : S.regionAt g' = T} :
    S.holePieceAt T g hg h = S.holePieceAt T g' hg' h' :=
  congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (Quotient.sound (EqvGen.rel _ _ hstep)))

/-- A point of a white face is tied to the piece at a gap beside it on the region. -/
theorem tie_faceEnd (p : S.FaceItem) {g : S.Gap} (hg : g = S.faceBefore p ∨ g = S.faceAfter p)
    (hw : S.IsFaceGap g) (h : S.regionAt g = T) :
    S.Tie T γ (.inl (.inl (.inl p))) (S.facePieceAt T g hw h) :=
  .rel _ _ (.faceEnd p ⟨g, hw⟩ hg h)

/-- A point of a black face is tied to the piece at a gap beside it on the region. -/
theorem tie_holeEnd (q : S.HoleItem) {g : S.Gap} (hg : g = S.holeBefore q ∨ g = S.holeAfter q)
    (hw : S.IsHoleGap g) (h : S.regionAt g = T) :
    S.Tie T γ (.inl (.inl (S.holeBottom q))) (S.holePieceAt T g hw h) :=
  .rel _ _ (.holeEnd q ⟨g, hw⟩ hg h)

/-- The ends of a chord in a white face are tied. -/
theorem tie_faceMate (hγ : S.IsBoundary T γ) (p : S.FaceItem) :
    S.Tie T γ (.inl (.inl (.inl p))) (.inl (.inl (.inl (S.faceMate p)))) := by
  have side : ∀ q, S.regionAt (S.faceBefore q) = T →
      S.Tie T γ (.inl (.inl (.inl q))) (.inl (.inl (.inl (S.faceMate q)))) := by
    intro q hq
    have hstep : S.FaceStep (S.faceBefore q) (S.faceAfter (S.faceMate q)) := .inr ⟨q, rfl, rfl⟩
    have hq' := (S.regionAt_of_faceStep hstep).symm.trans hq
    have h := tie_faceEnd (γ := γ) q (.inl rfl) (by rcases q with q | v <;> trivial) hq
    rw [facePieceAt_eq hstep (hg' := Marks.isFaceGap_faceAfter _ _) (h' := hq')] at h
    exact .trans _ _ _ h (.symm _ _ (tie_faceEnd _ (.inr rfl) _ _))
  by_cases hp : S.node (.inl p) = γ
  · rcases (hγ _).1 hp with h | h
    · exact side p h
    · have := side (S.faceMate p) ((S.regionAt_of_faceStep
        (g := S.faceBefore (S.faceMate p)) (g' := S.faceAfter p)
        (.inr ⟨S.faceMate p, rfl, by rw [S.faceMate_mate]⟩)).trans h)
      rw [S.faceMate_mate] at this
      exact .symm _ _ this
  · exact .rel _ _ (.faceChord p hp)

/-- The ends of a chord in a black face are tied. -/
theorem tie_holeMate (hγ : S.IsBoundary T γ) (q : S.HoleItem) :
    S.Tie T γ (.inl (.inl (S.holeBottom q))) (.inl (.inl (S.holeBottom (S.holeMate q)))) := by
  have side : ∀ p, S.regionAt (S.holeBefore p) = T →
      S.Tie T γ (.inl (.inl (S.holeBottom p))) (.inl (.inl (S.holeBottom (S.holeMate p)))) := by
    intro p hp
    have hstep : S.HoleStep (S.holeBefore p) (S.holeAfter (S.holeMate p)) := .inr ⟨p, rfl, rfl⟩
    have hp' := (S.regionAt_of_holeStep hstep).symm.trans hp
    have h := tie_holeEnd (γ := γ) p (.inl rfl) (by rcases p with p | v <;> trivial) hp
    rw [holePieceAt_eq hstep (hg' := Marks.isHoleGap_holeAfter _ _) (h' := hp')] at h
    exact .trans _ _ _ h (.symm _ _ (tie_holeEnd _ (.inr rfl) _ _))
  by_cases hq : S.node (.inr q) = γ
  · rcases (hγ _).1 hq with h | h
    · exact side q h
    · have := side (S.holeMate q) ((S.regionAt_of_holeStep
        (g := S.holeBefore (S.holeMate q)) (g' := S.holeAfter q)
        (.inr ⟨S.holeMate q, rfl, by rw [S.holeMate_mate]⟩)).trans h)
      rw [S.holeMate_mate] at this
      exact .symm _ _ this
  · exact .rel _ _ (.holeChord q hq)

/-- A side of an event is tied to the node beside it of the corner across. -/
theorem tie_event_node (k : C × Bool) (j : Fin (S.numEvents k.1))
    {i : Fin (S.numEvents k.1 + 1)} (hi : i = j.castSucc ∨ i = j.succ) (h : S.OnLeaf T k i) :
    S.Tie T γ (.inl (.inl (.inl (.inr ⟨(k.1, !k.2), j⟩)))) (S.flipNode T k i) := by
  by_cases hk : S.regionAt (.corner k i) = T
  · rw [flipNode_of_corner hk]
    refine tie_holeEnd (.inr ⟨k, j⟩) ?_ _ _
    rcases hi with rfl | rfl
    exacts [.inr rfl, .inl rfl]
  · rw [flipNode_of_across hk (h.resolve_left hk)]
    refine tie_faceEnd (.inr ⟨(k.1, !k.2), j⟩) ?_ _ _
    rcases hi with rfl | rfl
    exacts [.inl rfl, .inr rfl]

end State

namespace Leaf

variable {S : State F} (L : Leaf S) {T : S.TopRegion} {γ : S.TopNode}

/-- Where a run is, the vertical arc is on the leaf on one side. -/
theorem onLeaf_of_inRun (hL : ∀ g, L.Region g ↔ S.regionAt g = T) {k : C × Bool}
    {i : Fin (S.numEvents k.1 + 1)} (h : L.InRun k.1 i) : S.OnLeaf T k i := by
  obtain ⟨c, b⟩ := k
  simp only [InRun, hL] at h
  cases b <;> simp [State.OnLeaf] at h ⊢ <;> tauto

/-- The nodes of one run are tied. -/
theorem tie_node_of_inRun (hL : ∀ g, L.Region g ↔ S.regionAt g = T) (k : C × Bool)
    {a b : Fin (S.numEvents k.1 + 1)} (hab : a ≤ b) (ha : L.InRun k.1 a)
    (h : ∀ l : Fin (S.numEvents k.1), a ≤ l.castSucc → l.succ ≤ b → ¬ L.IsRunEnd k.1 l) :
    S.Tie T γ (S.flipNode T k a) (S.flipNode T k b) := by
  induction b using Fin.induction with
  | zero =>
    obtain rfl := Fin.le_zero_iff.1 hab
    exact .refl _
  | succ b ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · exact .refl _
    have hb : a ≤ b.castSucc := Fin.le_castSucc_iff.2 hlt
    have hin : ∀ i, a ≤ i → i ≤ b.succ → L.InRun k.1 i := fun i hai hib =>
      (L.inRun_iff_of_no_end k.1 hai fun l hl hl' => h l hl (hl'.trans hib)).2 ha
    refine .trans _ _ _ (ih hb fun l hl hl' => h l hl (hl'.trans Fin.castSucc_lt_succ.le)) ?_
    exact .trans _ _ _
      (.symm _ _ (State.tie_event_node k b (.inl rfl)
        (L.onLeaf_of_inRun hL (hin _ hb Fin.castSucc_lt_succ.le))))
      (State.tie_event_node k b (.inr rfl) (L.onLeaf_of_inRun hL (hin _ hab le_rfl)))

end Leaf

end Canon.Flyping
