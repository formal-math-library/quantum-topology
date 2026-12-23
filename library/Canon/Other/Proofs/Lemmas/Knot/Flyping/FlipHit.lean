import Canon.Other.Proofs.Lemmas.Knot.Flyping.FlipEdge

/-!
# The classes kept by a flip

With the ties of bands every class of a flip holds a point off the curve of the leaf or the node
at a crossing that is a band afterwards, except the pieces of band faces.

## Main results

* `Canon.Flyping.Leaf.forall_inRun`
* `Canon.Flyping.Leaf.mem_endpoint`, `Canon.Flyping.Leaf.mem_letter`: what passes ties and holds on
  the link off the curve and at the ends of vertical arcs holds all along the link.
* `Canon.Flyping.Leaf.isHit_point`
* `Canon.Flyping.Leaf.isHit_or_bandFace`
-/

namespace Canon.Flyping.Leaf

open Relation

variable {C : Type} {F : Frame C} {S : State F} (L : Leaf S) (T : S.TopRegion) (γ : S.TopNode)

/-- What a flip keeps: the points off `γ`, and the nodes at crossings that become bands. -/
inductive IsKept : S.Point ⊕ S.RegionPiece T → Prop
  | face (p : S.FaceItem) (h : S.node (.inl p) ≠ γ) : IsKept (.inl (.inl (.inl p)))
  | hole (q : S.HoleItem) (h : S.node (.inr q) ≠ γ) : IsKept (.inl (.inl (S.holeBottom q)))
  | node (k : C × Bool) (h : L.BecomesBand k.1) : IsKept (S.flipNode T k 0)

/-- A point or piece is hit when it is tied to something that the flip keeps. -/
def IsHit (a : S.Point ⊕ S.RegionPiece T) : Prop :=
  ∃ g, L.IsKept T γ g ∧ S.Tie T γ g a

variable {L T γ}

/-- What is tied to something hit is hit. -/
theorem IsHit.tie {a b : S.Point ⊕ S.RegionPiece T} (h : L.IsHit T γ a) (hab : S.Tie T γ a b) :
    L.IsHit T γ b :=
  let ⟨g, hg, hga⟩ := h
  ⟨g, hg, .trans _ _ _ hga hab⟩

/-- What is kept is hit. -/
theorem IsKept.isHit {a : S.Point ⊕ S.RegionPiece T} (h : L.IsKept T γ a) : L.IsHit T γ a :=
  ⟨a, h, .refl _⟩

variable (hL : ∀ g, L.Region g ↔ S.regionAt g = T) (hγ : S.IsBoundary T γ)

include hL in
/-- At an open crossing the leaf is in a run where it is on one side of the vertical arc. -/
theorem inRun_of_onLeaf {k : C × Bool} (hb : S.band k.1 = false)
    {i : Fin (S.numEvents k.1 + 1)} (h : S.OnLeaf T k i) : L.InRun k.1 i := by
  obtain ⟨c, b⟩ := k
  have := corner_apart hL (c, b) hb i
  cases b <;> simp [InRun, State.OnLeaf, hL] at h this ⊢ <;> tauto

/-- The corner across the corner across is the corner. -/
theorem regionAt_across_across {k : C × Bool} {i : Fin (S.numEvents k.1 + 1)}
    (h : S.regionAt (.corner k i) = T) : S.regionAt (.corner (k.1, !!k.2) i) = T := by
  obtain ⟨c, b⟩ := k
  cases b <;> exact h

include hL hγ in
/-- One side of an event at which a run ends is off the curve, on the white or on the black
side. -/
theorem isHit_runEnd {k : C × Bool} {l : Fin (S.numEvents k.1)} (h : L.IsRunEnd k.1 l) :
    L.IsHit T γ (.inl (.inl (.inl (.inr ⟨(k.1, !k.2), l⟩)))) := by
  have hoff : ∀ k' : C × Bool, ∀ l' : Fin (S.numEvents k'.1), ¬ L.OnCurve k' l' →
      S.regionAt (.corner k' l'.castSucc) ≠ T ∧ S.regionAt (.corner k' l'.succ) ≠ T := by
    intro k' l' hc
    rw [L.onCurve_iff, not_not, hL, hL] at hc
    have hap := L.face_apart (.inr ⟨k', l'⟩)
    simp only [Marks.faceBefore, Marks.faceAfter, hL] at hap
    tauto
  obtain ⟨c, b⟩ := k
  simp only [IsRunEnd] at h
  by_cases hw : L.OnCurve (c, !b) l
  · have hblack : ¬ L.OnCurve (c, b) l := by
      intro hb'
      cases b
      exacts [h (iff_of_true hb' hw), h (iff_of_true hw hb')]
    refine (IsKept.hole (.inr ⟨(c, b), l⟩) fun e => ?_).isHit
    exact ((hγ _).1 e).elim (hoff _ _ hblack).2 (hoff _ _ hblack).1
  · refine (IsKept.face (.inr ⟨(c, !b), l⟩) fun e => ?_).isHit
    exact ((hγ _).1 e).elim (hoff _ _ hw).1 (hoff _ _ hw).2

/-- A property of the heights of a run that holds next to its ends, and at the over point of a
crossing that becomes a band, and passes the events at which no run ends, holds all along it. -/
theorem forall_inRun {c : C} (P : Fin (S.numEvents c + 1) → Prop)
    (hend : ∀ l i, L.IsRunEnd c l → (i = l.castSucc ∨ i = l.succ) → L.InRun c i → P i)
    (hband : L.BecomesBand c → L.InRun c 0 → P 0)
    (hstep : ∀ l : Fin (S.numEvents c), ¬ L.IsRunEnd c l → L.InRun c l.castSucc →
      (P l.castSucc ↔ P l.succ))
    (i : Fin (S.numEvents c + 1)) (hi : L.InRun c i) : P i := by
  classical
  have path : ∀ {a b}, a ≤ b → (∀ l : Fin (S.numEvents c), a ≤ l.castSucc → l.succ ≤ b →
      ¬ L.IsRunEnd c l) → L.InRun c a → (P a ↔ P b) := by
    intro a b hab h ha
    induction b using Fin.induction with
    | zero => rw [Fin.le_zero_iff.1 hab]
    | succ b ih =>
      rcases hab.eq_or_lt with rfl | hlt
      · rfl
      have hb : a ≤ b.castSucc := Fin.le_castSucc_iff.2 hlt
      have h' : ∀ l : Fin (S.numEvents c), a ≤ l.castSucc → l.succ ≤ b.castSucc →
          ¬ L.IsRunEnd c l := fun l hl hl' => h l hl (hl'.trans Fin.castSucc_lt_succ.le)
      exact (ih hb h').trans (hstep b (h b hb le_rfl) ((L.inRun_iff_of_no_end c hb h').2 ha))
  by_cases hlow : ∃ l : Fin (S.numEvents c), L.IsRunEnd c l ∧ l.succ ≤ i
  · let lows := Finset.univ.filter fun l : Fin (S.numEvents c) => L.IsRunEnd c l ∧ l.succ ≤ i
    have hne : lows.Nonempty := let ⟨l, hl⟩ := hlow; ⟨l, Finset.mem_filter.2 ⟨by simp, hl⟩⟩
    obtain ⟨-, hl, hli⟩ := Finset.mem_filter.1 (lows.max'_mem hne)
    set l := lows.max' hne
    have hno : ∀ m : Fin (S.numEvents c), l.succ ≤ m.castSucc → m.succ ≤ i →
        ¬ L.IsRunEnd c m := fun m hm hm' hme => by
      have := lows.le_max' m (Finset.mem_filter.2 ⟨by simp, hme, hm'⟩)
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hm this
      omega
    have hr := (L.inRun_iff_of_no_end c hli hno).1 hi
    exact (path hli hno hr).1 (hend l _ hl (.inr rfl) hr)
  push Not at hlow
  by_cases hup : ∃ l : Fin (S.numEvents c), L.IsRunEnd c l
  · obtain ⟨l₀, hl₀⟩ := hup
    let ends := Finset.univ.filter fun l : Fin (S.numEvents c) => L.IsRunEnd c l
    have hne : ends.Nonempty := ⟨l₀, Finset.mem_filter.2 ⟨by simp, hl₀⟩⟩
    obtain ⟨-, hl⟩ := Finset.mem_filter.1 (ends.min'_mem hne)
    set l := ends.min' hne
    have hle : i ≤ l.castSucc := by
      have := hlow l hl
      simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at this ⊢
      omega
    have hno : ∀ m : Fin (S.numEvents c), i ≤ m.castSucc → m.succ ≤ l.castSucc →
        ¬ L.IsRunEnd c m := fun m _ hm hme => by
      have := ends.min'_le m (Finset.mem_filter.2 ⟨by simp, hme⟩)
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hm this
      omega
    exact (path hle hno hi).2 (hend l _ hl (.inl rfl) ((L.inRun_iff_of_no_end c hle hno).2 hi))
  push Not at hup
  have hno : ∀ m : Fin (S.numEvents c), (0 : Fin (S.numEvents c + 1)) ≤ m.castSucc →
      m.succ ≤ i → ¬ L.IsRunEnd c m := fun m _ _ => hup m
  have h0 := (L.inRun_iff_of_no_end c (Fin.zero_le i) hno).1 hi
  exact (path (Fin.zero_le i) hno h0).1 (hband (.inr ⟨h0, Finset.eq_empty_of_forall_notMem
    fun m hm => hup m (L.mem_runEnds.1 hm)⟩) h0)

include hL hγ in
/-- The nodes on the leaf are hit. -/
theorem isHit_node (k : C × Bool) (i : Fin (S.numEvents k.1 + 1)) (h : S.OnLeaf T k i) :
    L.IsHit T γ (S.flipNode T k i) := by
  rcases (S.band k.1).eq_false_or_eq_true.symm with hb | hb
  swap
  · rw [S.fin_eq_zero_of_band hb i]
    exact (IsKept.node k (.inl hb)).isHit
  refine L.forall_inRun (fun i => L.IsHit T γ (S.flipNode T k i)) (fun l i hl hi hr => ?_)
    (fun hB _ => (IsKept.node k hB).isHit) (fun l hl hr => ?_) i (inRun_of_onLeaf hL hb h)
  · exact (isHit_runEnd hL hγ hl).tie (State.tie_event_node k l hi (L.onLeaf_of_inRun hL hr))
  · have hr' : L.InRun k.1 l.succ := (L.inRun_succ_iff k.1 l).2 fun e => hl (e.1 hr)
    have hab := (State.tie_event_node (γ := γ) k l (.inl rfl) (L.onLeaf_of_inRun hL hr)).symm.trans
      _ _ _ (State.tie_event_node k l (.inr rfl) (L.onLeaf_of_inRun hL hr'))
    exact ⟨fun ha => ha.tie hab, fun hb => hb.tie (.symm _ _ hab)⟩

variable (L T γ) in
/-- A property of points and pieces that passes ties and holds at the points off `γ` on the link
and at the nodes at the ends of vertical arcs. -/
structure IsLinkClosed (P : S.Point ⊕ S.RegionPiece T → Prop) : Prop where
  tie : ∀ a b, P a → S.Tie T γ a b → P b
  endpoint : ∀ e : S.Endpoint, S.node (.inl (.inl e)) ≠ γ → P (.inl (.inl (.inl (.inl e))))
  letter : ∀ l : S.Letter, S.node (.inr (.inl l)) ≠ γ → P (.inl (.inl (.inr l)))
  node : ∀ k : C × Bool, L.BecomesBand k.1 → P (S.flipNode T k 0)
  endNode : ∀ (k : C × Bool) i, i = 0 ∨ i = Fin.last _ → S.OnLeaf T k i → P (S.flipNode T k i)

include hL hγ in
/-- Being hit is such a property. -/
theorem isLinkClosed_isHit : L.IsLinkClosed T γ (L.IsHit T γ) where
  tie _ _ h hab := h.tie hab
  endpoint _ h := (IsKept.face _ h).isHit
  letter l h := (IsKept.hole (.inl l) h).isHit
  node k h := (IsKept.node k h).isHit
  endNode k i _ h := isHit_node hL hγ k i h

variable {P : S.Point ⊕ S.RegionPiece T → Prop} (hP : L.IsLinkClosed T γ P)

include hγ hP in
/-- The node at the over end of an edge and the last point off the curve up to a place have such a
property. -/
theorem mem_below (e : C × Bool) (n : ℕ) : P (S.flipBelow T γ e n) := by
  induction n with
  | succ n ih =>
    rw [State.flipBelow]
    split
    · rename_i h
      exact hP.endpoint _ h.2
    · exact ih
  | zero =>
    rw [State.flipBelow]
    by_cases h : S.OnLeaf T e 0
    · exact hP.endNode e 0 (.inl rfl) h
    rcases (S.band e.1).eq_false_or_eq_true.symm with hb | hb
    swap
    · exact hP.node e (.inl hb)
    rw [State.flipNode_of_not h]
    simp only [State.OnLeaf, not_or] at h
    have hwhite : S.regionAt (.whiteSide e 0) ≠ T := fun hw => h.2 <| by
      have := S.regionAt_of_faceStep (.inl (.over (Frame.flip e)))
      rw [Frame.flip_flip] at this
      exact this.symm.trans hw
    have hblack : S.regionAt (.blackSide e 0) ≠ T := fun hB => h.1 <|
      (S.regionAt_of_holeStep (.inl (.over e))).trans hB
    by_cases hm : S.numEnds e = 0
    · have hl : S.listLength e = 0 := by rw [S.listLength_open hb, hm]
      rw [show S.firstPoint e = .inl (.inr ⟨e, ⟨0, by simp [Marks.numLetters, hl]⟩⟩) from
        dif_pos hl]
      refine hP.letter ⟨e, ⟨0, by simp [Marks.numLetters, hl]⟩⟩ fun he => ?_
      rcases (hγ _).1 he with h' | h'
      · exact hblack h'
      · refine hwhite ?_
        have h1 : (Marks.Gap.blackSide e (Fin.succ ⟨0, by simp [Marks.numLetters, hl]⟩) : S.Gap) =
            .blackSide e (Fin.last _) := by
          simp [Fin.ext_iff, S.numLetters_of_zero hl]
        change S.regionAt (.blackSide e _) = T at h'
        rw [h1, S.regionAt_last] at h'
        rwa [show Fin.last (S.numEnds e) = 0 from Fin.ext hm] at h'
    · let p : Fin (S.numEnds e) := ⟨0, Nat.pos_of_ne_zero hm⟩
      have hfirst : S.firstPoint e = .inl (.inl (.inl ⟨e, p⟩)) := by
        unfold Marks.firstPoint
        rw [dif_neg (show ¬ S.listLength e = 0 by simp only [Marks.listLength]; omega)]
        exact S.listPoint_eq_endpoint e _ p (by simp [p, hb])
      rw [hfirst]
      refine hP.endpoint _ fun he => ?_
      rcases (hγ _).1 he with h' | h'
      · refine hblack ?_
        refine (S.regionAt_rung (i := 0) (j := p.succ) ?_ (by simp [p, hb])).trans h'
        simp only [Marks.listLength]; omega
      · exact hwhite h'

variable [Fintype C] (hF : F.IsSpherical)

include hF hL hγ hP in
/-- At a band on the leaf both band points have such a property. -/
theorem mem_bandPoint (b : S.BandPoint) : P (.inl (.inr b)) := by
  obtain ⟨k, hb⟩ := b
  by_cases hk : 0 < S.numEnds k ∨ ¬ S.OnLeaf T k 0
  · exact hP.tie _ _ (hP.node k (.inl hb)) (.symm _ _ (tie_bandPoint_node k hb hk))
  -- otherwise the exceptions would make up all crossings
  let Bad : C × Bool → Prop := fun k =>
    ∃ hb : S.band k.1 = true, ¬ P (.inl (.inr ⟨k, hb⟩))
  have step : ∀ k, Bad k → S.numEnds k = 0 ∧ Bad (F.under k) ∧ Bad (Frame.flip k) := by
    rintro k ⟨hb, hne⟩
    have hk : ¬ (0 < S.numEnds k ∨ ¬ S.OnLeaf T k 0) := fun hk =>
      hne (hP.tie _ _ (hP.node k (.inl hb)) (.symm _ _ (tie_bandPoint_node k hb hk)))
    push Not at hk
    have h0 : S.numEnds k = 0 := by omega
    have hc : S.regionAt (.corner k 0) = T := hk.2.elim id (corner_across k hb)
    have hlast := State.lastPoint_of_band (S := S) hb h0
    refine ⟨h0, ?_, hb, fun hit => hne (hP.tie _ _ hit (.symm _ _ (State.tie_band k hb hc)))⟩
    rcases (S.band (F.under k).1).eq_false_or_eq_true.symm with hu | hu
    · by_cases hw : S.regionAt (.whiteSide k (Fin.last _)) = T
      swap
      · exact absurd (hlast ▸ hP.tie _ _ (mem_below hγ hP k _) (tie_below_of_not hL hγ k hw)) hne
      have hseam := Marks.FaceSeam.under (S := S.toMarks) (F.under k)
      rw [F.under.symm_apply_apply] at hseam
      have hcu : S.regionAt (.corner (F.under k) (Fin.last _)) = T :=
        (S.regionAt_of_faceStep (.inl hseam)).trans hw
      -- the arc under the crossing leads to an edge beside which the leaf is not
      generalize hu' : F.under k = u at hu hcu
      obtain rfl : k = F.under.symm u := by rw [← hu', F.under.symm_apply_apply]
      have hw' : S.regionAt
          (.whiteSide (F.under.symm (u.1, !u.2)) (Fin.last _)) ≠ T := fun hw' =>
        corner_apart hL u hu _ ⟨hcu,
          (S.regionAt_of_faceStep (.inl (.under (u.1, !u.2)))).trans hw'⟩
      refine absurd (hP.tie _ _ (hP.tie _ _ (mem_below hγ hP _ _) (tie_below_of_not hL hγ _ hw'))
          ?_) hne
      rw [← hlast]
      obtain ⟨c, b⟩ := u
      cases b
      · exact .symm _ _ (.rel _ _ (.link (.across c hu)))
      · exact .rel _ _ (.link (.across c hu))
    · refine ⟨hu, fun hit => hne (hlast ▸ hP.tie _ _ hit (.symm _ _ ?_))⟩
      have hlink := Marks.BottomLink.toBand (S := S.toMarks) (F.under k) hu
      rw [F.under.symm_apply_apply] at hlink
      exact .rel _ _ (.link hlink)
  by_contra hne
  have hall : ∀ l, Bad l := by
    intro l
    have hu : ∀ m, Bad (F.under m) = Bad m := by
      refine fun m => propext ⟨fun h => ?_, fun h => (step m h).2.1⟩
      obtain ⟨n, hn, hper⟩ := F.under.injective.mem_periodicPts m
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
      have : ∀ i, Bad (F.under^[i] (F.under m)) := fun i => by
        induction i with
        | zero => exact h
        | succ i ih => rw [Function.iterate_succ_apply']; exact (step _ ih).2.1
      simpa [← Function.iterate_succ_apply, show F.under^[n + 1] m = m from hper] using this n
    have hf : ∀ m, Bad (Frame.flip m) = Bad m := fun m => propext
      ⟨fun h => by simpa using (step _ h).2.2, fun h => (step m h).2.2⟩
    exact (Frame.eq_of_invariant hF Bad hu hf k l).mp ⟨hb, hne⟩
  obtain ⟨⟨⟨e, i⟩ | ⟨e, i⟩⟩ | ⟨e, i⟩, -⟩ := Quotient.exists_rep γ
  · exact absurd i.isLt (by simp [(step e (hall e)).1])
  · exact absurd i.isLt (by simp [S.numEvents_eq_zero e.1 (hall e).1])
  · exact absurd i.isLt (by simp [S.numLetters_of_band (hall e).1, (step e (hall e)).1])

include hF hL hγ hP in
/-- The last point of each edge has such a property. -/
theorem mem_lastPoint (e : C × Bool) : P (.inl (S.lastPoint e)) := by
  rcases (S.band (F.under e).1).eq_false_or_eq_true.symm with hu | hu
  swap
  · have hlink := Marks.BottomLink.toBand (S := S.toMarks) (F.under e) hu
    rw [F.under.symm_apply_apply] at hlink
    exact hP.tie _ _ (mem_bandPoint hL hγ hP hF ⟨_, hu⟩) (.symm _ _ (.rel _ _ (.link hlink)))
  by_cases hw : S.regionAt (.whiteSide e (Fin.last _)) = T
  swap
  · exact hP.tie _ _ (mem_below hγ hP e _) (tie_below_of_not hL hγ e hw)
  have hseam : S.FaceStep (.corner (F.under e) (Fin.last _)) (.whiteSide e (Fin.last _)) := by
    have h := Marks.FaceSeam.under (S := S.toMarks) (F.under e)
    rw [F.under.symm_apply_apply] at h
    exact .inl h
  have hc := (S.regionAt_of_faceStep hseam).trans hw
  refine hP.tie _ _ (hP.tie _ _ (hP.tie _ _ (hP.endNode (Frame.flip (F.under e)) (Fin.last _)
      (.inr rfl) (.inr (regionAt_across_across hc))) ?_)
    (State.tie_facePieceAt hseam (h := hc) (hg := trivial) (hg' := trivial) (h' := hw)))
    (.symm _ _ (State.tie_lastPoint_piece e hw fun h => ?_))
  · have hx := corner_apart hL (F.under e) hu (Fin.last _)
    erw [State.flipNode_of_across (fun h => hx ⟨hc, h⟩) (regionAt_across_across hc)]
    generalize F.under e = u at hc ⊢
    obtain ⟨c, b⟩ := u
    cases b <;> exact .refl _
  · have := (h _ rfl).1
    simp [hu] at this

include hF hL hγ hP in
/-- Each endpoint has such a property. -/
theorem mem_endpoint (p : S.Endpoint) : P (.inl (.inl (.inl (.inl p)))) := by
  obtain ⟨e, p⟩ := p
  by_cases hp : (p : ℕ) + 1 < S.numEnds e
  · exact hP.tie _ _ (mem_below hγ hP e _) (.symm _ _ (tie_endpoint_below hL hγ e p (.inl hp)))
  · rw [← State.lastPoint_of_endpoint p (by omega)]
    exact mem_lastPoint hL hγ hP hF e

include hF hL hγ hP in
/-- Each letter has such a property. -/
theorem mem_letter (l : S.Letter) : P (.inl (.inl (.inr l))) := by
  obtain ⟨e, l⟩ := l
  by_cases h0 : S.listLength e = 0
  · have hl : l = ⟨0, by simp [Marks.numLetters, h0]⟩ :=
      Fin.ext (by have := l.isLt; simp [Marks.numLetters, h0] at this; simpa using this)
    have h := mem_lastPoint hL hγ hP hF e
    rw [show S.lastPoint e = .inl (.inr ⟨e, ⟨0, by simp [Marks.numLetters, h0]⟩⟩) from dif_pos h0]
      at h
    rwa [hl]
  · have hlt : (l : ℕ) < S.listLength e := by
      have := l.isLt
      simp only [Marks.numLetters, if_neg h0] at this
      omega
    refine hP.tie _ _ ?_ (.symm _ _ (.rel _ _ (.link (.rung ⟨e, l⟩ hlt))))
    unfold Marks.listPoint
    split
    · split
      · exact mem_bandPoint hL hγ hP hF _
      · exact mem_endpoint hL hγ hP hF _
    · exact mem_endpoint hL hγ hP hF _

omit [Fintype C] in
include hL hγ in
/-- A piece at a corner of an open crossing is hit, in the face of either colour. -/
theorem isHit_corner (k : C × Bool) (hb : S.band k.1 = false)
    (i : Fin (S.numEvents k.1 + 1)) (h : S.regionAt (.corner k i) = T) :
    L.IsHit T γ (S.facePieceAt T (.corner k i) trivial h) ∧
      L.IsHit T γ (S.holePieceAt T (.corner k i) trivial h) := by
  refine ⟨?_, ?_⟩
  · have hx := corner_apart hL k hb i
    obtain ⟨c, b⟩ := k
    have hit := isHit_node hL hγ (c, !b) i (.inr (regionAt_across_across h))
    rw [State.flipNode_of_across (fun h' => hx ⟨h, h'⟩) (regionAt_across_across h)] at hit
    cases b <;> exact hit
  · have hit := isHit_node hL hγ k i (.inl h)
    rwa [State.flipNode_of_corner h] at hit

include hF hL hγ in
/-- Every point of the lower sphere is hit. -/
theorem isHit_point (a : S.Point) : L.IsHit T γ (.inl a) := by
  rcases a with ((p | ⟨k, j⟩) | l) | b
  · exact mem_endpoint hL hγ (isLinkClosed_isHit hL hγ) hF p
  swap
  · exact mem_letter hL hγ (isLinkClosed_isHit hL hγ) hF l
  swap
  · exact mem_bandPoint hL hγ (isLinkClosed_isHit hL hγ) hF b
  by_cases hk : S.node (.inl (.inr ⟨k, j⟩)) = γ
  swap
  · exact (IsKept.face _ hk).isHit
  have hb := S.band_eq_false j
  rcases (hγ _).1 hk with h | h
  · exact (isHit_corner hL hγ k hb _ h).1.tie (.symm _ _
      (State.tie_faceEnd (g := .corner k _) (.inr ⟨k, j⟩) (.inl rfl) trivial h))
  · exact (isHit_corner hL hγ k hb _ h).1.tie (.symm _ _
      (State.tie_faceEnd (g := .corner k _) (.inr ⟨k, j⟩) (.inr rfl) trivial h))

include hF hL hγ in
/-- **The classes of a flip are hit**, except the pieces of band faces. -/
theorem isHit_or_bandFace (a : S.Point ⊕ S.RegionPiece T) :
    L.IsHit T γ a ∨ ∃ k h, S.IsBandFace T (F.whiteFace k) ∧
      a = S.facePieceAt T (.corner k 0) trivial h := by
  rcases a with a | (⟨q, hq⟩ | ⟨q, hq⟩)
  · exact .inl (isHit_point hL hγ hF a)
  all_goals induction q using Quotient.inductionOn with | _ g => ?_
  all_goals obtain ⟨g, hg⟩ := g
  all_goals change S.regionAt g = T at hq
  · -- a piece of a white face
    suffices hcorner : ∀ k i (h : S.regionAt (.corner k i) = T),
        L.IsHit T γ (S.facePieceAt T (.corner k i) trivial h) ∨ ∃ k' h', S.IsBandFace T
          (F.whiteFace k') ∧ S.facePieceAt T (.corner k i) trivial h =
            S.facePieceAt T (.corner k' 0) trivial h' by
      rcases g with ⟨k, i⟩ | ⟨e, j⟩ | ⟨e, i⟩
      · exact hcorner k i hq
      · induction j using Fin.lastCases with
        | cast j =>
          exact .inl ((mem_endpoint hL hγ (isLinkClosed_isHit hL hγ) hF ⟨e, j⟩).tie
            (State.tie_faceEnd (.inl ⟨e, j⟩) (.inr rfl) hg hq))
        | last =>
          have hseam : S.FaceStep (.corner (F.under e) (Fin.last _))
              (.whiteSide e (Fin.last _)) := by
            have h := Marks.FaceSeam.under (S := S.toMarks) (F.under e)
            rw [F.under.symm_apply_apply] at h
            exact .inl h
          have hc := (S.regionAt_of_faceStep hseam).trans hq
          have he := State.facePieceAt_eq hseam (h := hc) (hg := trivial) (hg' := hg) (h' := hq)
          rcases hcorner _ _ hc with hit | ⟨k', h', hb', he'⟩
          · left
            rw [he] at hit
            exact hit
          · exact .inr ⟨k', h', hb', he.symm.trans he'⟩
      · exact hg.elim
    intro k i h
    rcases (S.band k.1).eq_false_or_eq_true.symm with hb | hb
    · exact .inl (isHit_corner hL hγ k hb i h).1
    obtain rfl := S.fin_eq_zero_of_band hb i
    have hstep : S.FaceStep (.corner k 0) (.whiteSide (F.under.symm k) (Fin.last _)) := by
      rw [← S.fin_eq_zero_of_band hb (Fin.last _)]
      exact .inl (.under k)
    have hw := (S.regionAt_of_faceStep hstep).symm.trans h
    by_cases hface : S.IsBandFace T (F.whiteFace k)
    · exact .inr ⟨k, h, hface, rfl⟩
    refine .inl ((mem_lastPoint hL hγ (isLinkClosed_isHit hL hγ) hF (F.under.symm k)).tie
        (.trans _ _ _
      (State.tie_lastPoint_piece _ hw (by rwa [Equiv.apply_symm_apply]))
      (.symm _ _ (State.tie_facePieceAt hstep (hg := trivial)))))
  · -- a piece of a black face
    left
    suffices hcorner : ∀ k i (h : S.regionAt (.corner k i) = T),
        L.IsHit T γ (S.holePieceAt T (.corner k i) trivial h) by
      rcases g with ⟨k, i⟩ | ⟨e, j⟩ | ⟨e, i⟩
      · exact hcorner k i hq
      · exact hg.elim
      · induction i using Fin.lastCases with
        | cast i =>
          exact (mem_letter hL hγ (isLinkClosed_isHit hL hγ) hF ⟨e, i⟩).tie
            (State.tie_holeEnd (.inl ⟨e, i⟩) (.inl rfl) hg hq)
        | last =>
          have hseam : S.HoleStep (.blackSide e (Fin.last _))
              (.corner (F.under e) (Fin.last _)) := .inl (.under e)
          have hc := (S.regionAt_of_holeStep hseam).symm.trans hq
          exact (hcorner _ _ hc).tie (.symm _ _
            (State.tie_holePieceAt hseam (hg := hg) (hg' := trivial) (h := hq)))
    intro k i h
    have hit := isHit_node hL hγ k i (.inl h)
    rwa [State.flipNode_of_corner h] at hit

end Canon.Flyping.Leaf
