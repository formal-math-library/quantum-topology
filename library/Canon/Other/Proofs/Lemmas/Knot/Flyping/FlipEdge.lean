import Canon.Other.Proofs.Lemmas.Knot.Flyping.FlipNodes

/-!
# The classes of a flip along an edge

Along an edge each point of the lower sphere before the last is tied to the last endpoint before
it that is off the curve of the leaf, or to the node at the over end; so is the last one, unless
the leaf lies at the end of the white side, and then the node at the under end is. When the leaf
is at the end of the white side of an edge whose white face is not a band face, the last point is
tied to the piece there.

## Main results

* `Canon.Flyping.State.tie_lastPoint_piece`
* `Canon.Flyping.Leaf.tie_endpoint_below`
* `Canon.Flyping.Leaf.tie_below_of_onLeaf`, `Canon.Flyping.Leaf.tie_below_of_not`
-/

namespace Canon.Flyping

open Relation

variable {C : Type} {F : Frame C}

namespace State

variable {S : State F} {T : S.TopRegion} {γ : S.TopNode}

/-- Gaps that follow each other round a white face have tied pieces. -/
theorem tie_facePieceAt {g g' : S.Gap} (hstep : S.FaceStep g g') {hg : S.IsFaceGap g}
    {hg' : S.IsFaceGap g'} {h : S.regionAt g = T} {h' : S.regionAt g' = T} :
    S.Tie T γ (S.facePieceAt T g hg h) (S.facePieceAt T g' hg' h') :=
  (facePieceAt_eq hstep (h := h) (h' := h')).symm ▸ EqvGen.refl _

/-- Gaps that follow each other round a black face have tied pieces. -/
theorem tie_holePieceAt {g g' : S.Gap} (hstep : S.HoleStep g g') {hg : S.IsHoleGap g}
    {hg' : S.IsHoleGap g'} {h : S.regionAt g = T} {h' : S.regionAt g' = T} :
    S.Tie T γ (S.holePieceAt T g hg h) (S.holePieceAt T g' hg' h') :=
  (holePieceAt_eq hstep (h := h) (h' := h')).symm ▸ EqvGen.refl _

/-- The two band points of a band on the region are tied. -/
theorem tie_band (k : C × Bool) (hb : S.band k.1 = true)
    (h : S.regionAt (.corner k 0) = T) :
    S.Tie T γ (.inl (.inr ⟨k, hb⟩)) (.inl (.inr ⟨(k.1, !k.2), hb⟩)) := by
  obtain ⟨c, b⟩ := k
  cases b
  · exact .rel _ _ (.extra ⟨c, hb, (S.regionAt_corner_of_band c hb).symm.trans h, rfl⟩)
  · exact .symm _ _ (.rel _ _ (.extra ⟨c, hb, h, rfl⟩))

/-- An edge from a band without endpoints ends its list with the band point. -/
theorem lastPoint_of_band {e : C × Bool} (hb : S.band e.1 = true) (h0 : S.numEnds e = 0) :
    S.lastPoint e = .inr ⟨e, hb⟩ := by
  simp [Marks.lastPoint, Marks.listPoint, S.listLength_band hb, h0, hb]

/-- An edge with endpoints ends its list with the last one. -/
theorem lastPoint_of_endpoint {e : C × Bool} (p : Fin (S.numEnds e))
    (hp : (p : ℕ) + 1 = S.numEnds e) : S.lastPoint e = .inl (.inl (.inl ⟨e, p⟩)) := by
  unfold Marks.lastPoint
  rw [dif_neg (show ¬ S.listLength e = 0 by simp only [Marks.listLength]; omega)]
  exact S.listPoint_eq_endpoint e _ p (by simp only [Marks.listLength]; omega)

/-- The last point of an edge is tied to the piece on the region at the end of its white side,
unless the face there is a band face. -/
theorem tie_lastPoint_piece [Finite C] (u : C × Bool)
    (h : S.regionAt (.whiteSide u (Fin.last _)) = T)
    (hnot : ¬ S.IsBandFace T (F.whiteFace (F.under u))) :
    S.Tie T γ (.inl (S.lastPoint u)) (S.facePieceAt T (.whiteSide u (Fin.last _)) trivial h) := by
  let Bad : C × Bool → Prop := fun k =>
    ∃ h : S.regionAt (.whiteSide (F.under.symm k) (Fin.last _)) = T,
      ¬ S.Tie T γ (.inl (S.lastPoint (F.under.symm k)))
        (S.facePieceAt T (.whiteSide (F.under.symm k) (Fin.last _)) trivial h)
  -- an exception carries the bad property on round the face
  have step : ∀ k, Bad k → S.band (F.whiteNext k).1 = true ∧
      S.numEnds (F.under.symm k) = 0 ∧ S.regionAt (.corner (F.whiteNext k) 0) = T ∧
      Bad (F.whiteNext k) := by
    intro k hk
    rw [show F.whiteNext k = Frame.flip (F.under.symm k) from rfl]
    obtain ⟨hT, hne⟩ := hk
    generalize F.under.symm k = u at hT hne
    have h0 : S.numEnds u = 0 := by
      by_contra h0
      let p : Fin (S.numEnds u) := ⟨S.numEnds u - 1, by omega⟩
      have hp : (p : ℕ) + 1 = S.numEnds u := by simp only [p]; omega
      rw [lastPoint_of_endpoint p hp] at hne
      exact hne (tie_faceEnd (.inl ⟨u, p⟩)
        (.inl (by simp [Marks.faceBefore, Fin.ext_iff, hp])) _ hT)
    rcases (S.band u.1).eq_false_or_eq_true.symm with hb | hb
    · refine absurd ?_ hne
      have hl : S.listLength u = 0 := by rw [S.listLength_open hb, h0]
      have hlast : S.lastPoint u = .inl (.inr ⟨u, ⟨0, by simp [Marks.numLetters, hl]⟩⟩) :=
        dif_pos hl
      have hB : S.regionAt (.blackSide u (Fin.last _)) = T := (S.regionAt_last u).trans hT
      rw [hlast]
      refine .trans _ (S.holePieceAt T (.blackSide u (Fin.last _)) trivial hB) _
        (tie_holeEnd (.inl ⟨u, ⟨0, by simp [Marks.numLetters, hl]⟩⟩) (.inr ?_) _ hB)
        (.symm _ _ (.rel _ _ (.empty u hb h0 hB)))
      simp [Marks.holeAfter, Fin.ext_iff, S.numLetters_of_zero hl]
    · have hzero : (Marks.Gap.whiteSide u (Fin.last _) : S.Gap) = .whiteSide u 0 := by
        simp [Fin.ext_iff, h0]
      have hflip : S.band (Frame.flip u).1 = true := hb
      have hover : S.FaceStep (.whiteSide u (Fin.last _)) (.corner (Frame.flip u) 0) := by
        rw [hzero, ← S.whiteSide_flip_flip u]
        exact .inl (.over (Frame.flip u))
      have hcorner : S.regionAt (.corner (Frame.flip u) 0) = T :=
        (S.regionAt_of_faceStep hover).symm.trans hT
      have hunder : S.FaceStep (.corner (Frame.flip u) 0)
          (.whiteSide (F.under.symm (Frame.flip u)) (Fin.last _)) := by
        rw [← S.fin_eq_zero_of_band hflip (Fin.last _)]
        exact .inl (.under _)
      have hT' : S.regionAt (.whiteSide (F.under.symm (Frame.flip u)) (Fin.last _)) = T :=
        (S.regionAt_of_faceStep hunder).symm.trans hcorner
      refine ⟨hb, h0, hcorner, hT', fun htie => hne ?_⟩
      rw [lastPoint_of_band hb h0]
      have h₁ : S.Tie T γ (.inl (.inr ⟨u, hb⟩)) (.inl (.inr ⟨Frame.flip u, hflip⟩)) := by
        have := tie_band (γ := γ) (Frame.flip u) hflip hcorner
        exact .symm _ _ (by simpa using this)
      exact .trans _ _ _ h₁ (.trans _ _ _ (.symm _ _ (.rel _ _ (.link (.toBand _ hflip))))
        (.trans _ _ _ htie (.symm _ _ (.trans _ _ _
          (tie_facePieceAt hover (hg := trivial) (hg' := trivial) (h' := hcorner))
          (tie_facePieceAt hunder (hg := trivial))))))
  by_contra hne
  have hbad : Bad (F.under u) := by
    have : F.under.symm (F.under u) = u := F.under.symm_apply_apply u
    show ∃ h : S.regionAt (.whiteSide (F.under.symm (F.under u)) (Fin.last _)) = T, _
    generalize F.under.symm (F.under u) = v at this ⊢
    subst this
    exact ⟨h, hne⟩
  have hiter : ∀ n, Bad (F.whiteNext^[n] (F.under u)) := fun n => by
    induction n with
    | zero => exact hbad
    | succ n ih => rw [Function.iterate_succ_apply']; exact (step _ ih).2.2.2
  refine hnot fun l hl => ?_
  obtain ⟨n, hn⟩ : ∃ n, F.whiteNext^[n] (F.under u) = l := by
    have key : F.whiteNext.SameCycle (F.under u) l := by
      refine Setoid.eqvGen_le (s := Equiv.Perm.SameCycle.setoid F.whiteNext) ?_
        (Quotient.exact hl.symm)
      rintro a b rfl
      exact ⟨1, by simp⟩
    obtain ⟨n, hn⟩ := key.exists_nat_pow_eq
    exact ⟨n, by rwa [Equiv.Perm.iterate_eq_pow]⟩
  -- the corner before on the face carries the property to this one
  obtain ⟨m, hm, hper⟩ := F.whiteNext.injective.mem_periodicPts l
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
  obtain ⟨hb, -, hc, -⟩ := step _ (hiter (m + n))
  rw [← Function.iterate_succ_apply' F.whiteNext, show (m + n).succ = m + 1 + n by omega,
    Function.iterate_add_apply, hn, hper] at hb hc
  exact ⟨hb, hc, (step _ (hn ▸ hiter n)).2.1⟩

end State

namespace Leaf

variable {S : State F} {L : Leaf S} {T : S.TopRegion} {γ : S.TopNode}

variable (hL : ∀ g, L.Region g ↔ S.regionAt g = T) (hγ : S.IsBoundary T γ)

include hL in
/-- At an open crossing the leaf is at one corner only at each height. -/
theorem corner_apart (k : C × Bool) (hb : S.band k.1 = false) (i : Fin (S.numEvents k.1 + 1)) :
    ¬ (S.regionAt (.corner k i) = T ∧ S.regionAt (.corner (k.1, !k.2) i) = T) := by
  obtain ⟨c, b⟩ := k
  have := L.not_both c hb i
  simp only [hL] at this
  cases b <;> simp <;> tauto

omit hγ in
/-- At a band the leaf is at both corners or at none. -/
theorem corner_across (k : C × Bool) (hb : S.band k.1 = true)
    (h : S.regionAt (.corner (k.1, !k.2) 0) = T) : S.regionAt (.corner k 0) = T := by
  obtain ⟨c, b⟩ := k
  have := S.regionAt_corner_of_band c hb
  cases b
  · exact this.trans h
  · exact this.symm.trans h

/-- A band point is tied to the node at its corner, when the corner is off the leaf or the edge
has an endpoint. -/
theorem tie_bandPoint_node (e : C × Bool) (hb : S.band e.1 = true)
    (h : 0 < S.numEnds e ∨ ¬ S.OnLeaf T e 0) :
    S.Tie T γ (.inl (.inr ⟨e, hb⟩)) (S.flipNode T e 0) := by
  by_cases hT : S.OnLeaf T e 0
  · have hm := h.resolve_right (not_not_intro hT)
    have hc : S.regionAt (.corner e 0) = T := hT.elim id (corner_across e hb)
    have hstep : S.HoleStep (.corner e 0) (.blackSide e 0) := .inl (.over e)
    have hB : S.regionAt (.blackSide e 0) = T :=
      (S.regionAt_of_holeStep hstep).symm.trans hc
    let l : Fin (S.numLetters e) := ⟨0, by rw [S.numLetters_of_band hb]; exact hm⟩
    have hlt : (l : ℕ) < S.listLength e := by rw [S.listLength_band hb]; simp [l]
    have hlink : S.BottomLink (.inl (.inr ⟨e, l⟩)) (S.listPoint e ⟨l, hlt⟩) := .rung ⟨e, l⟩ hlt
    rw [S.listPoint_eq_bandPoint e _ hb rfl] at hlink
    rw [State.flipNode_of_corner hc]
    exact .trans _ (.inl (.inl (.inr ⟨e, l⟩))) _ (.symm _ _ (.rel _ _ (.link hlink)))
      (.trans _ _ _ (State.tie_holeEnd (g := Marks.Gap.blackSide e 0) (.inl ⟨e, l⟩)
          (.inl (by simp [Marks.holeBefore, l])) trivial hB)
        (.symm _ _ (State.tie_holePieceAt hstep (hg := trivial))))
  · rw [State.flipNode_of_not hT]
    simp [Marks.firstPoint, Marks.listPoint, S.listLength_band hb, hb]
    exact .refl _

include hL hγ in
/-- An endpoint before the last, or the last one when the leaf is not after it, is tied to the
last point before it off the curve. -/
theorem tie_endpoint_below [Finite C] (e : C × Bool) (p : Fin (S.numEnds e))
    (h : (p : ℕ) + 1 < S.numEnds e ∨ S.regionAt (.whiteSide e p.succ) ≠ T) :
    S.Tie T γ (.inl (.inl (.inl (.inl ⟨e, p⟩)))) (S.flipBelow T γ e (p + 1)) := by
  obtain ⟨j, hj⟩ := p
  induction j with
  | zero =>
    by_cases hp : S.node (.inl (.inl ⟨e, ⟨0, hj⟩⟩)) = γ
    swap
    · rw [State.flipBelow, dif_pos ⟨hj, hp⟩]
      exact .refl _
    rw [State.flipBelow, dif_neg (fun h' => h'.2 hp), State.flipBelow]
    rcases (hγ _).1 hp with hup | hdown
    · -- the leaf is after it
      change S.regionAt (.whiteSide e (Fin.succ ⟨0, hj⟩)) = T at hup
      have hlt := h.resolve_right (not_not_intro hup)
      let b : ℕ := if S.band e.1 then 1 else 0
      have hl : b < S.numLetters e := by
        simp only [b, Marks.numLetters, Marks.listLength]
        split_ifs <;> simp_all
      let l : Fin (S.numLetters e) := ⟨b, hl⟩
      have hlist : (l : ℕ) < S.listLength e := by
        simp only [l, b, Marks.listLength]; omega
      have hlink : S.BottomLink (.inl (.inr ⟨e, l⟩)) (S.listPoint e ⟨l, hlist⟩) :=
        .rung ⟨e, l⟩ hlist
      rw [S.listPoint_eq_endpoint e _ ⟨0, hj⟩ (by simp [l, b])] at hlink
      have hB : S.regionAt (.blackSide e l.castSucc) = T :=
        (S.regionAt_rung (by simp only [Marks.listLength]; omega)
          (by simp [l, b]; omega)).trans hup
      refine .trans _ _ _ (.symm _ _ (.rel _ _ (.link hlink)))
        (.trans _ _ _ (State.tie_holeEnd (.inl ⟨e, l⟩) (.inl rfl) trivial hB) ?_)
      rcases (S.band e.1).eq_false_or_eq_true.symm with hb | hb
      · have h0 : l.castSucc = 0 := by simp [l, b, hb]
        have hstep : S.HoleStep (.corner e 0) (.blackSide e l.castSucc) := by
          rw [h0]; exact .inl (.over e)
        have hc := (S.regionAt_of_holeStep hstep).trans hB
        rw [State.flipNode_of_corner hc]
        exact .symm _ _ (State.tie_holePieceAt hstep (hg := trivial) (hg' := trivial))
      · let l' : Fin (S.numLetters e) := ⟨0, by omega⟩
        have hlist' : (l' : ℕ) < S.listLength e := by simp only [l']; omega
        have hlink' : S.BottomLink (.inl (.inr ⟨e, l'⟩)) (S.listPoint e ⟨l', hlist'⟩) :=
          .rung ⟨e, l'⟩ hlist'
        rw [S.listPoint_eq_bandPoint e _ hb rfl] at hlink'
        refine .trans _ _ _ (.symm _ _ (State.tie_holeEnd (g := Marks.Gap.blackSide e l.castSucc)
            (.inl ⟨e, l'⟩) (.inr ?_) trivial hB))
          (.trans _ _ _ (.rel _ _ (.link hlink')) (tie_bandPoint_node e hb (.inl hj)))
        simp [Marks.holeAfter, l', l, b, hb]
    · -- the leaf is before it
      change S.regionAt (.whiteSide e 0) = T at hdown
      have hstep : S.FaceStep (.whiteSide e 0) (.corner (e.1, !e.2) 0) := by
        conv in (Marks.Gap.whiteSide e 0) => rw [← S.whiteSide_flip_flip e]
        exact .inl (.over (e.1, !e.2))
      have hc : S.regionAt (.corner (e.1, !e.2) 0) = T :=
        (S.regionAt_of_faceStep hstep).symm.trans hdown
      refine .trans _ _ _ (State.tie_faceEnd (.inl ⟨e, ⟨0, hj⟩⟩) (.inr rfl) trivial hdown) ?_
      refine .trans _ _ _
        (State.tie_facePieceAt hstep (hg := trivial) (hg' := trivial) (h' := hc)) ?_
      by_cases hce : S.regionAt (.corner e 0) = T
      swap
      · rw [State.flipNode_of_across hce hc]
        exact .refl _
      rcases (S.band e.1).eq_false_or_eq_true.symm with hb | hb
      · exact absurd ⟨hce, hc⟩ (corner_apart hL e hb 0)
      have hk : S.band ((e.1, !e.2) : C × Bool).1 = true := hb
      have hunder : S.FaceStep (.corner (e.1, !e.2) 0)
          (.whiteSide (F.under.symm (e.1, !e.2)) (Fin.last _)) := by
        rw [← S.fin_eq_zero_of_band hk (Fin.last _)]
        exact .inl (.under _)
      have hu := (S.regionAt_of_faceStep hunder).symm.trans hc
      refine .trans _ _ _
        (State.tie_facePieceAt hunder (hg := trivial) (hg' := trivial) (h' := hu)) ?_
      refine .trans _ _ _ (.symm _ _ (State.tie_lastPoint_piece (γ := γ) _ hu ?_))
        (.trans _ _ _ (.rel _ _ (.link (.toBand _ hk))) (.trans _ _ _
          (.symm _ _ (State.tie_band e hb hce)) (tie_bandPoint_node e hb (.inl hj))))
      intro hw
      have hface : F.whiteFace (F.under e) =
          F.whiteFace (F.under (F.under.symm (e.1, !e.2))) := by
        rw [Equiv.apply_symm_apply, ← F.whiteFace_whiteNext (F.under e)]
        simp [Frame.whiteNext]
      have h0 := (hw _ hface).2.2
      rw [Equiv.symm_apply_apply] at h0
      omega
  | succ j ih =>
    have hj' : j < S.numEnds e := by omega
    have prev := ih hj' (.inl hj)
    by_cases hp : S.node (.inl (.inl ⟨e, ⟨j + 1, hj⟩⟩)) = γ
    swap
    · rw [State.flipBelow, dif_pos ⟨hj, hp⟩]
      exact .refl _
    rw [State.flipBelow, dif_neg (fun h' => h'.2 hp)]
    refine .trans _ _ _ ?_ prev
    rcases (hγ _).1 hp with hup | hdown
    · change S.regionAt (.whiteSide e (Fin.succ ⟨j + 1, hj⟩)) = T at hup
      have hlt := h.resolve_right (not_not_intro hup)
      simp only at hlt
      let b : ℕ := if S.band e.1 then 1 else 0
      have hl : b + j + 1 < S.numLetters e := by
        simp only [b, Marks.numLetters, Marks.listLength]
        split_ifs <;> simp_all <;> omega
      let hi : Fin (S.numLetters e) := ⟨b + j + 1, hl⟩
      let lo : Fin (S.numLetters e) := ⟨b + j, by omega⟩
      have hlist : ∀ i : Fin (S.numLetters e), (i : ℕ) ≤ b + j + 1 →
          (i : ℕ) < S.listLength e := fun i hi' => by
        simp only [b, Marks.listLength] at hi' ⊢; omega
      have hlink : ∀ (i : Fin (S.numLetters e)) (q : Fin (S.numEnds e)), (i : ℕ) = q + b →
          S.Tie T γ (.inl (.inl (.inl (.inl ⟨e, q⟩)))) (.inl (.inl (.inr ⟨e, i⟩))) := by
        intro i q hiq
        have hi' : (i : ℕ) < S.listLength e := by
          have := q.isLt
          simp only [b, Marks.listLength] at hiq ⊢; omega
        have hlink : S.BottomLink (.inl (.inr ⟨e, i⟩)) (S.listPoint e ⟨i, hi'⟩) :=
          .rung ⟨e, i⟩ hi'
        rw [S.listPoint_eq_endpoint e _ q hiq] at hlink
        exact .symm _ _ (.rel _ _ (.link hlink))
      have hB : S.regionAt (.blackSide e hi.castSucc) = T :=
        (S.regionAt_rung (by simp only [Marks.listLength]; omega)
          (by simp [hi, b]; omega)).trans hup
      exact .trans _ _ _ (hlink hi ⟨j + 1, hj⟩ (by simp only [hi]; omega))
        (.trans _ _ _ (State.tie_holeEnd (.inl ⟨e, hi⟩) (.inl rfl) trivial hB)
          (.trans _ _ _ (.symm _ _ (State.tie_holeEnd (g := Marks.Gap.blackSide e hi.castSucc)
              (.inl ⟨e, lo⟩)
            (.inr (by simp [Marks.holeAfter, hi, lo])) trivial hB))
            (.symm _ _ (hlink lo ⟨j, hj'⟩ (by simp only [lo]; omega)))))
    · change S.regionAt (.whiteSide e (Fin.castSucc ⟨j + 1, hj⟩)) = T at hdown
      exact .trans _ _ _ (State.tie_faceEnd (.inl ⟨e, ⟨j + 1, hj⟩⟩) (.inr rfl) trivial hdown)
        (.symm _ _ (State.tie_faceEnd (.inl ⟨e, ⟨j, hj'⟩⟩) (.inl rfl) trivial hdown))

include hL hγ in
/-- The last point of an edge is tied to the last point off the curve when the leaf is not at the
end of its white side. -/
theorem tie_below_of_not [Finite C] (e : C × Bool)
    (h : S.regionAt (.whiteSide e (Fin.last _)) ≠ T) :
    S.Tie T γ (S.flipBelow T γ e (S.numEnds e)) (.inl (S.lastPoint e)) := by
  rcases Nat.eq_zero_or_pos (S.numEnds e) with h0 | hm
  swap
  · let p : Fin (S.numEnds e) := ⟨S.numEnds e - 1, by omega⟩
    have hp : (p : ℕ) + 1 = S.numEnds e := by simp only [p]; omega
    rw [State.lastPoint_of_endpoint p hp, ← hp]
    exact .symm _ _ (tie_endpoint_below hL hγ e p (.inr (by
      rwa [show p.succ = Fin.last _ from Fin.ext (by simpa using hp)])))
  rw [h0, State.flipBelow]
  have hzero : (Marks.Gap.whiteSide e (Fin.last _) : S.Gap) = .whiteSide e 0 := by
    simp [Fin.ext_iff, h0]
  have hw : S.regionAt (.corner (e.1, !e.2) 0) ≠ T := fun hc => h (by
    rw [hzero, ← S.whiteSide_flip_flip e]
    exact (S.regionAt_of_faceStep (.inl (.over (e.1, !e.2)))).trans hc)
  rcases (S.band e.1).eq_false_or_eq_true.symm with hb | hb
  · have hl : S.listLength e = 0 := by rw [S.listLength_open hb, h0]
    by_cases hc : S.regionAt (.corner e 0) = T
    · have hstep : S.HoleStep (.corner e 0) (.blackSide e 0) := .inl (.over e)
      have hB := (S.regionAt_of_holeStep hstep).symm.trans hc
      rw [State.flipNode_of_corner hc,
        show S.lastPoint e = .inl (.inr ⟨e, ⟨0, by simp [Marks.numLetters, hl]⟩⟩) from dif_pos hl]
      exact .trans _ _ _ (State.tie_holePieceAt hstep (hg := trivial) (hg' := trivial) (h' := hB))
        (.symm _ _ (State.tie_holeEnd (.inl ⟨e, ⟨0, by simp [Marks.numLetters, hl]⟩⟩)
          (.inl (by simp [Marks.holeBefore])) _ hB))
    · rw [State.flipNode_of_not (fun o => o.elim hc hw)]
      simp [Marks.firstPoint, Marks.lastPoint, hl]
      exact .refl _
  · have hno : ¬ S.OnLeaf T e 0 := fun o => hw (by
      rcases o with o | o
      · exact corner_across (e.1, !e.2) hb (by obtain ⟨c, _ | _⟩ := e <;> exact o)
      · exact o)
    rw [State.lastPoint_of_band hb h0]
    exact .symm _ _ (tie_bandPoint_node e hb (.inr hno))

include hL hγ in
/-- When the leaf is at the under end of an edge, the last point off the curve is tied to the node
there. -/
theorem tie_below_of_onLeaf [Finite C] (e : C × Bool)
    (h : S.OnLeaf T (F.under e) (Fin.last _)) :
    S.Tie T γ (S.flipBelow T γ e (S.numEnds e)) (S.flipNode T (F.under e) (Fin.last _)) := by
  have hseam : S.FaceStep (.corner (F.under e) (Fin.last _)) (.whiteSide e (Fin.last _)) := by
    have h' := Marks.FaceSeam.under (S := S.toMarks) (F.under e)
    generalize hu : F.under.symm (F.under e) = u at h'
    obtain rfl : u = e := by simpa using hu.symm
    exact .inl h'
  have hhole : S.HoleStep (.blackSide e (Fin.last _)) (.corner (F.under e) (Fin.last _)) :=
    .inl (.under e)
  by_cases hk : S.regionAt (.corner (F.under e) (Fin.last _)) = T
  swap
  · -- the leaf is across: the crossing is open and the arc under it leads there
    have hk' := h.resolve_left hk
    have hw : S.regionAt (.whiteSide e (Fin.last _)) ≠ T := fun hw =>
      hk ((S.regionAt_of_faceStep hseam).trans hw)
    have hb : S.band (F.under e).1 = false := by
      by_contra hb
      rw [Bool.not_eq_false] at hb
      rw [S.fin_eq_zero_of_band hb (Fin.last _)] at hk hk'
      exact hk (corner_across _ hb hk')
    rw [State.flipNode_of_across hk hk']
    set k := F.under e with hkdef
    have hunder : S.FaceStep (.corner (k.1, !k.2) (Fin.last _))
        (.whiteSide (F.under.symm (k.1, !k.2)) (Fin.last _)) := .inl (.under _)
    have hu := (S.regionAt_of_faceStep hunder).symm.trans hk'
    refine .trans _ _ _ (tie_below_of_not hL hγ e hw)
      (.trans _ _ _ ?_ (.trans _ _ _ (State.tie_lastPoint_piece _ hu fun hw' => ?_)
        (.symm _ _ (State.tie_facePieceAt hunder (hg := trivial)))))
    · have he : e = F.under.symm k := by simp [hkdef]
      rw [he]
      clear_value k
      obtain ⟨c, b⟩ := k
      cases b
      · exact .rel _ _ (.link (.across c hb))
      · exact .symm _ _ (.rel _ _ (.link (.across c hb)))
    · have := (hw' (k.1, !k.2) (by rw [Equiv.apply_symm_apply])).1
      simp [hb] at this
  have hB : S.regionAt (.blackSide e (Fin.last _)) = T :=
    (S.regionAt_of_holeStep hhole).trans hk
  rw [State.flipNode_of_corner hk]
  refine .trans _ _ _ ?_
    (State.tie_holePieceAt hhole (hg := trivial) (hg' := trivial) (h := hB) (h' := hk))
  have hW : S.regionAt (.whiteSide e (Fin.last _)) = T := (S.regionAt_last e).symm.trans hB
  by_cases hl : S.numLetters e = 0
  · -- the black side is one gap
    have hz : (Marks.Gap.blackSide e (Fin.last _) : S.Gap) = .blackSide e 0 := by
      simp [Fin.ext_iff, hl]
    have hstep : S.HoleStep (.corner e 0) (.blackSide e (Fin.last _)) := by
      rw [hz]; exact .inl (.over e)
    have hc := (S.regionAt_of_holeStep hstep).trans hB
    have hnode : S.flipBelow T γ e (S.numEnds e) = S.flipNode T e 0 := by
      rcases Nat.eq_zero_or_pos (S.numEnds e) with h0 | hm
      · rw [h0]; rfl
      have h1 : S.numEnds e = 1 := by
        simp only [Marks.numLetters, Marks.listLength] at hl
        split_ifs at hl <;> omega
      rw [h1, State.flipBelow, dif_neg ?_, State.flipBelow]
      rintro ⟨hn, hne⟩
      refine hne ((hγ _).2 (.inl ?_))
      rwa [show S.before (.inl (.inl ⟨e, ⟨0, hn⟩⟩)) = .whiteSide e (Fin.last _) by
        simp [Marks.before, Marks.faceBefore, Fin.ext_iff, h1]]
    rw [hnode, State.flipNode_of_corner hc]
    exact State.tie_holePieceAt hstep
  let l : Fin (S.numLetters e) := ⟨S.numLetters e - 1, by omega⟩
  have hafter : S.holeAfter (.inl ⟨e, l⟩) = .blackSide e (Fin.last _) := by
    simp [Marks.holeAfter, l, Fin.ext_iff]
    omega
  rcases Nat.eq_zero_or_pos (S.numEnds e) with h0 | hm
  · -- an edge without endpoints from an open crossing
    have hb : S.band e.1 = false := by
      by_contra hb
      rw [Bool.not_eq_false] at hb
      rw [S.numLetters_of_band hb, h0] at hl
      exact hl rfl
    rw [h0, State.flipBelow]
    have hzero : (Marks.Gap.whiteSide e (Fin.last _) : S.Gap) = .whiteSide e 0 := by
      simp [Fin.ext_iff, h0]
    have hstep : S.FaceStep (.whiteSide e (Fin.last _)) (.corner (e.1, !e.2) 0) := by
      rw [hzero, ← S.whiteSide_flip_flip e]
      exact .inl (.over (e.1, !e.2))
    have hc := (S.regionAt_of_faceStep hstep).symm.trans hW
    have hce : S.regionAt (.corner e 0) ≠ T := fun hce => corner_apart hL e hb 0 ⟨hce, hc⟩
    rw [State.flipNode_of_across hce hc]
    exact .trans _ _ _
      (.symm _ _ (State.tie_facePieceAt hstep (hg := trivial) (hg' := trivial) (h := hW)))
      (.rel _ _ (.empty e hb h0 hB))
  let p : Fin (S.numEnds e) := ⟨S.numEnds e - 1, by omega⟩
  have hp : (p : ℕ) + 1 = S.numEnds e := by simp only [p]; omega
  have hon : S.node (.inl (.inl ⟨e, p⟩)) = γ := (hγ _).2 (.inl (by
    rwa [show S.before (.inl (.inl ⟨e, p⟩)) = .whiteSide e (Fin.last _) by
      simp [Marks.before, Marks.faceBefore, Fin.ext_iff, hp]]))
  rw [← hp, State.flipBelow, dif_neg (fun h' => h'.2 hon)]
  have hlist : (l : ℕ) < S.listLength e := by
    simp only [l, Marks.numLetters, Marks.listLength] at hl ⊢
    split_ifs at hl ⊢ <;> omega
  have hlink : S.Tie T γ (.inl (S.listPoint e ⟨l, hlist⟩))
      (S.holePieceAt T (.blackSide e (Fin.last _)) trivial hB) :=
    .trans _ _ _ (.symm _ _ (.rel _ _ (.link (.rung ⟨e, l⟩ hlist))))
      (State.tie_holeEnd (.inl ⟨e, l⟩) (.inr hafter.symm) _ hB)
  refine .trans _ _ _ (.symm _ _ ?_) hlink
  rcases Nat.eq_zero_or_pos (p : ℕ) with hp0 | hp0
  · have hb : S.band e.1 = true := by
      by_contra hb
      rw [Bool.not_eq_true] at hb
      have := S.numLetters_of_open hb
      rw [if_neg (by omega)] at this
      omega
    rw [S.listPoint_eq_bandPoint e _ hb (by
      simp only [l]; rw [S.numLetters_of_band hb]; omega), hp0, State.flipBelow]
    exact tie_bandPoint_node e hb (.inl hm)
  · let q : Fin (S.numEnds e) := ⟨(p : ℕ) - 1, by omega⟩
    rw [S.listPoint_eq_endpoint e _ q (by
      simp only [l, q, Marks.numLetters, Marks.listLength] at hl ⊢
      split_ifs at hl ⊢ <;> omega), show (p : ℕ) = q + 1 by simp only [q]; omega]
    exact tie_endpoint_below hL hγ e q (.inl (by simp only [q]; omega))

end Leaf

end Canon.Flyping
