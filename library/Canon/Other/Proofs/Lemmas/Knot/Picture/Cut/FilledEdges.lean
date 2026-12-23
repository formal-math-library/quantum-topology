import Canon.Other.Proofs.Lemmas.Knot.Drawing.Edges
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.DrawingPiece
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Renumber
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.SingleArc

/-!
# Edges of a drawing in the tangle over a disc

An edge of a drawn diagram between two crossings over an open disc that is drawn over the disc is
an edge of the tangle over it, and one that leaves the disc is the edge to a rim point.

## Main results

* `Link.IsFilling.ends_eq_slotEnd`, `Link.IsFilling.edge_eq_of_edgeInside`,
  `Link.IsFilling.exists_rim_of_liesOn`.
-/

noncomputable section

open Set Function Sum

namespace Canon.Link

variable {L : Link} {D : LinkDiagram} (V : D.Drawing L) {c : ℝ × ℝ} {r : ℝ} {m : ℕ}
  {e : Fin m → PictureEnd} {T : VirtualTangleDiagram m}
  {point : Fin T.numCrossings → ℝ × ℝ} {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
  {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- The tangle over a disc has the slots of the drawing at their common crossings. -/
theorem IsFilling.ends_eq_slotEnd (h : L.IsFilling (.disc c r) e T point ends circle)
    {x : Fin T.numCrossings} {k : Fin D.numCrossings} (hk : V.crossingPoint k = point x) :
    ends x = V.slotEnd k := by
  refine IsSlotList.unique (h.isPiece.isHoleList x) ?_
  show L.IsSlotList (point x) (V.slotEnd k)
  rw [← hk]
  exact V.isSlotList_slotEnd k

/-- An edge of the drawing between two crossings over the disc that is drawn inside it is an edge
of the tangle over the disc. -/
theorem IsFilling.edge_eq_of_edgeInside (h : L.IsFilling (.disc c r) e T point ends circle)
    (f : Fin T.numCrossings → Fin D.numCrossings)
    (hf : ∀ x, V.crossingPoint (f x) = point x) {x y : Fin T.numCrossings} {j j' : Fin 4}
    (hedge : D.edge (f x, j) = (f y, j')) {U : Set (ℝ × ℝ)} (hU : U ⊆ openRoundDisc c r)
    (hin : V.EdgeInside (f x, j) U) : T.edge (inl (x, j)) = inl (y, j') := by
  have hP := h.isPiece
  suffices key : ∀ (u v : Fin T.numCrossings) (i i' : Fin 4), D.edge (f u, i) = (f v, i') →
      D.isOutgoing (f u, i) = true →
      (V.EdgeInside (f u, i) U ∨ V.EdgeInside (f v, i') U) →
        T.edge (inl (u, i)) = inl (v, i') by
    cases hflag : D.isOutgoing (f x, j)
    · have hout : D.isOutgoing (f y, j') = true := by
        rw [← hedge, D.isOutgoing_edge, hflag]; rfl
      rw [← key y x j' j (by rw [← hedge, D.edge_edge]) hout (.inr hin), T.edge_edge]
    · exact key x y j j' hedge hflag (.inl hin)
  intro u v i i' hedge hout hin
  obtain ⟨c', b', hnext, hcomp, δ, hδ, -, ⟨n, hn⟩, hgap⟩ :=
    V.next (f u) (LinkDiagram.isUpper (f u, i))
  have hi : i = D.outSlot (f u) (LinkDiagram.isUpper (f u, i)) :=
    congrArg Prod.snd (LinkDiagram.eq_outSlot_of_isOutgoing (x := (f u, i)) hout)
  rw [← hi, hedge] at hnext
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hnext
  subst h₁ h₂
  set p := V.strand (f u, LinkDiagram.isUpper (f u, i)) with hp
  have hinside : ∀ w ∈ Ioo p.2 (p.2 + δ), L.shadow p.1 w ∈ U := fun w hw => by
    rcases hin with hin | hin
    · refine hin (p.1, w) (hi ▸ (V.liesOn_outSlot.2 ⟨rfl, w - p.2, sub_pos.2 hw.1,
        ⟨0, by simp [← hp]⟩, fun ε hε => ?_⟩))
      exact hgap _ ⟨by linarith [hε.1], by linarith [hε.2, hw.2]⟩
    · refine hin (p.1, w) (V.liesOn_inSlot.2 ⟨hcomp.symm, p.2 + δ - w, sub_pos.2 hw.2,
        ⟨n, by linarith⟩, fun ε hε hdbl => ?_⟩)
      refine hgap (p.2 + δ - ε) ⟨by linarith [hε.2, hw.1], by linarith [hε.1]⟩ ?_
      have := (L.isDoublePoint_iff_of_eq_add_int p.1 ((V.strand (f v, b')).2 - ε) n).2 hdbl
      rwa [show (V.strand (f v, b')).2 - ε + n = p.2 + δ - ε by linarith] at this
  have hrun : L.RunsThrough (show PictureRegion _ from ⟨c, r, fun x => .crossing (point
      x)⟩).interior
      (setsOff (fun x => ends x) e (inl ⟨u, i⟩)).1
      (setsOff (fun x => ends x) e (inl ⟨v, D.inSlot (f v) b'⟩)).1 := by
    have hnot : ∀ z, point z ∉
        (show PictureRegion _ from ⟨c, r, fun x => .crossing (point x)⟩).interior := fun z hz =>
      hz.2 (mem_iUnion.2 ⟨z, rfl⟩)
    refine ⟨p.1, p.2, δ, hδ, ?_, ?_, ?_, ?_, fun w hw => ⟨hU (hinside w hw), fun hmem => ?_⟩⟩
    · simp [setsOff, h.ends_eq_slotEnd V (hf u), LinkDiagram.Drawing.slotEnd, hp]
    · rw [hn, L.curve_add_int, ← hcomp]
      simp [setsOff, h.ends_eq_slotEnd V (hf v), LinkDiagram.Drawing.slotEnd,
        LinkDiagram.isUpper_inSlot]
    · rw [hp, V.shadow_strand, hf]
      exact hnot u
    · rw [hn, L.shadow_add_int, ← hcomp, V.shadow_strand, hf]
      exact hnot v
    · obtain ⟨z, hz⟩ := mem_iUnion.1 hmem
      obtain ⟨b, hb, k, hk⟩ := V.exists_strand_of_shadow_eq (x := f z) (i := p.1) (s := w)
        ((show L.shadow p.1 w = point z from hz).trans (hf z).symm)
      refine hgap w hw ?_
      rw [hk, ← hb]
      exact (L.isDoublePoint_iff_of_eq_add_int _ _ k).2 ((V.mem_range _).1 ⟨(f z, b), rfl⟩).2
  have hflag : (setsOff (fun x => ends x) e (inl ⟨u, i⟩)).2 = true := by
    simpa [setsOff, h.ends_eq_slotEnd V (hf u), LinkDiagram.Drawing.slotEnd] using hout
  have harc : tangleArc T (inl ⟨u, i⟩) = inl ⟨v, D.inSlot (f v) b'⟩ := by
    refine hP.setsOff_injective (Prod.ext ((hP.runsThrough _ hflag).unique hrun) ?_)
    refine (hP.arc_flag _).trans ?_
    rw [hflag]
    have := D.isOutgoing_edge (f u, i)
    rw [hedge, hout] at this
    simp [setsOff, h.ends_eq_slotEnd V (hf v), LinkDiagram.Drawing.slotEnd, this]
  have := congrArg (ArcCode.crossingPointEquiv _ m) harc
  simpa [tangleArc, ArcCode.crossingPointEquiv] using this

/-- An edge of the drawing from a crossing over the disc to a point off the open disc leads in the
tangle to a rim point on the same component. -/
theorem IsFilling.exists_rim_of_liesOn (h : L.IsFilling (.disc c r) e T point ends circle)
    (f : Fin T.numCrossings → Fin D.numCrossings)
    (hf : ∀ x, V.crossingPoint (f x) = point x) {x : Fin T.numCrossings} {j : Fin 4}
    {p : Fin L.numComponents × ℝ} (hp : V.LiesOn (inl (f x, j)) p)
    (hout : L.shadow p.1 p.2 ∉ openRoundDisc c r) :
    ∃ o, T.edge (inl (x, j)) = inr o ∧ (e o).1 ∈ range (L.curve p.1) := by
  have hP := h.isPiece
  have hends : (setsOff (fun x => ends x) e (inl ⟨x, j⟩)) = V.slotEnd (f x) j := by
    simp [setsOff, h.ends_eq_slotEnd V (hf x)]
  set b := LinkDiagram.isUpper (f x, j)
  set s := (V.strand (f x, b)).2
  -- the other end is on the component and at no double point
  suffices key : ∃ t, L.curve p.1 t = (setsOff (fun x => ends x) e (tangleArc T (inl ⟨x, j⟩))).1 ∧
      ¬ L.IsDoublePoint (p.1, t) by
    obtain ⟨t, ht, hno⟩ := key
    rcases hw : tangleArc T (inl ⟨x, j⟩) with ⟨y, i⟩ | o
    · refine absurd ?_ hno
      rw [hw] at ht
      obtain ⟨b', hb', n, hn⟩ := V.exists_strand_of_shadow_eq (x := f y) (i := p.1) (s := t) (by
        rw [hf, Link.shadow, ht]
        exact (hP.isHoleList y).shadow_mem i)
      rw [hn, ← hb']
      exact (L.isDoublePoint_iff_of_eq_add_int _ _ n).2 ((V.mem_range _).1 ⟨(f y, b'), rfl⟩).2
    · rw [hw] at ht
      refine ⟨o, ?_, t, by simpa [setsOff] using ht⟩
      have := congrArg (ArcCode.crossingPointEquiv _ m) hw
      simpa [tangleArc, ArcCode.crossingPointEquiv] using this
  have hin : ∀ {q : ℝ}, L.shadow p.1 q ∈
      (show PictureRegion _ from ⟨c, r, fun x => .crossing (point x)⟩).interior →
        ∀ n : ℤ, p.2 ≠ q + n := fun {q} hq n e => hout (by
    rw [e, L.shadow_add_int]; exact hq.1)
  cases hflag : D.isOutgoing (f x, j)
  · -- the strand enters: go backwards
    have hj : j = D.inSlot (f x) b := congrArg Prod.snd
      (LinkDiagram.eq_inSlot_of_not_isOutgoing (x := (f x, j)) hflag)
    rw [hj] at hp
    obtain ⟨hcomp, d, hd, ⟨n, hn⟩, hgap⟩ := V.liesOn_inSlot.1 hp
    have hback : (setsOff (fun x => ends x) e (tangleArc T (inl ⟨x, j⟩))).2 = true := by
      rw [hP.arc_flag, hends]
      simp [LinkDiagram.Drawing.slotEnd, hflag]
    have hrun := hP.runsThrough _ hback
    rw [hP.arc_arc, hends] at hrun
    obtain ⟨i, u, δ, hδ, hu, hv, -, -, hins⟩ := hrun
    obtain ⟨rfl, k, hk⟩ : i = p.1 ∧ ∃ k : ℤ, u + δ = s + k := by
      obtain ⟨h₁, k, hk⟩ := L.eq_imp _ _ _ _ hv
      exact ⟨h₁.trans hcomp.symm, -k, by push_cast; linarith⟩
    refine ⟨u, hu, fun hdbl => ?_⟩
    rcases lt_or_ge d δ with hlt | hge
    · exact hin (hins (u + δ - d) ⟨by linarith, by linarith⟩) (n - k) (by push_cast; linarith)
    · refine hgap δ ⟨hδ, hge⟩ ?_
      rw [show (V.strand (f x, b)).2 - δ = u + ((-k : ℤ) : ℝ) by push_cast; linarith]
      exact (L.isDoublePoint_iff_of_eq_add_int p.1 u (-k)).2 hdbl
  · -- the strand sets off: go forwards
    have hj : j = D.outSlot (f x) b :=
      congrArg Prod.snd (LinkDiagram.eq_outSlot_of_isOutgoing (x := (f x, j)) hflag)
    rw [hj] at hp
    obtain ⟨hcomp, d, hd, ⟨n, hn⟩, hgap⟩ := V.liesOn_outSlot.1 hp
    have hrun := hP.runsThrough (inl ⟨x, j⟩)
      (by rw [hends]; simp [LinkDiagram.Drawing.slotEnd, hflag])
    rw [hends] at hrun
    obtain ⟨i, u, δ, hδ, hu, hv, -, -, hins⟩ := hrun
    obtain ⟨rfl, k, hk⟩ : i = p.1 ∧ ∃ k : ℤ, u = s + k := by
      obtain ⟨h₁, k, hk⟩ := L.eq_imp _ _ _ _ hu
      exact ⟨h₁.trans hcomp.symm, -k, by push_cast; linarith⟩
    refine ⟨u + δ, hv, fun hdbl => ?_⟩
    rcases lt_or_ge d δ with hlt | hge
    · exact hin (hins (u + d) ⟨by linarith, by linarith⟩) (n - k) (by push_cast; linarith)
    · refine hgap δ ⟨hδ, hge⟩ ?_
      rw [show (V.strand (f x, b)).2 + δ = u + δ + ((-k : ℤ) : ℝ) by push_cast; linarith]
      exact (L.isDoublePoint_iff_of_eq_add_int p.1 (u + δ) (-k)).2 hdbl

end Canon.Link

end
