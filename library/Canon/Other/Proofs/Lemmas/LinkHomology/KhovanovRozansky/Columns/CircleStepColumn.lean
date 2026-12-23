import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.SweptStep
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MorseStep
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.OuterReading
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.StepMap

/-!
# The replacement of the column of a birth or a death

Over the column of a birth or a death one piece is empty and the other is a circle with one mark,
and outside the crossings and free circles keep their places. So the replacement of the column is
made by the step.

## Main results

* `LinkCobordism.ColumnCut.isMadeBy_birth`, `LinkCobordism.ColumnCut.isMadeBy_death`.
-/

noncomputable section

open Set

namespace Canon

open LinkHomology LinkHomology.KhovanovRozansky

namespace LinkHomology.KhovanovRozansky

variable {b : ℕ} (D : VirtualTangleDiagram b)

/-- Without crossings and ends the least marking has one mark on each circle, and no other. -/
lemma nonempty_minimalMark_equiv [IsEmpty (Fin D.numCrossings)] [IsEmpty (Fin b)] :
    Nonempty ((Marking.minimal D).InternalMark ≃ Fin D.numFreeCircles) := by
  have : IsEmpty (DiagramEdge D) := ⟨fun x => isEmptyElim x.1⟩
  exact ⟨(Equiv.emptySum _ _).trans
    ((Equiv.sigmaCongrRight fun _ => finCongr rfl).trans
      ((Equiv.sigmaEquivProd (Fin D.numFreeCircles) (Fin 1)).trans (Equiv.prodUnique _ _)))⟩

/-- Without crossings and ends the least marking has one arc round each circle, and no other. -/
lemma length_minimal_arcs [IsEmpty (Fin D.numCrossings)] [IsEmpty (Fin b)] :
    (Marking.minimal D).arcs.length = D.numFreeCircles := by
  have : IsEmpty (DiagramEdge D) := ⟨fun x => isEmptyElim x.1⟩
  rw [Marking.arcs, List.length_append, List.length_flatMap, List.length_flatMap,
    (List.eq_nil_iff_forall_not_mem.2 fun x _ => isEmptyElim x : Marking.edgeList D = [])]
  have hc : ∀ f, ((Marking.minimal D).circleArcs f).length = 1 := fun f => by
    simp [Marking.circleArcs, Marking.circlePoints]
    rfl
  simp [hc]

end LinkHomology.KhovanovRozansky

namespace LinkCobordism.ColumnCut

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {D : LinkDiagram}
  {V : D.Drawing L} {V' : D.addCircle.Drawing L'}

/-- Over the column of a birth both pieces have no crossings and no ends, the first no circle
and the second one. -/
theorem pieces_birth (K : T.ColumnCut c r a b V V') (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a L) (hY : T.IsSliceAt b L')
    (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
      ((z, t) ∈ T.carrier ↔ z ∈ L.image))
    (h : T.IsCircleColumn c r a b V V') :
    let K₀ : T.ColumnCut c r a b (⟨L, D, V⟩ : DrawnDiagram).drawing
      (⟨L', D.addCircle, V'⟩ : DrawnDiagram).drawing := K
    IsEmpty (Fin (K₀.tangle K₀.discHole).numCrossings) ∧
      IsEmpty (Fin (K₀.tangle' K₀.discHole).numCrossings) ∧
      IsEmpty (Fin (K₀.numEnds K₀.discHole)) ∧ (K₀.tangle K₀.discHole).numFreeCircles = 0 ∧
      (K₀.tangle' K₀.discHole).numFreeCircles = 1 := by
  intro _
  let X : DrawnDiagram := ⟨L, D, V⟩
  let Y : DrawnDiagram := ⟨L', D.addCircle, V'⟩
  let K₀ : T.ColumnCut c r a b X.drawing Y.drawing := K
  obtain ⟨_, _⟩ := K₀.isEmpty_crossings_of_injOn hcol hX hY hrest h.injOn
  have hfill := K₀.isCutBy.isFilling_disc K₀.hole_discHole.1
  have hfill' := (K₀.isCutBy' hcol hrest).isFilling_disc K₀.hole_discHole.1
  have : IsEmpty (Fin (K₀.numEnds K₀.discHole)) := by
    rw [K₀.numEnds_disc_eq_zero h.missed]
    infer_instance
  have hf : (K₀.tangle K₀.discHole).numFreeCircles = 0 :=
    (isEmpty_crossings_of_missed hX (fun p hp hpt hd => by
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 (hX.1.subset (show (p.1, a) ∈ T.carrier by rwa [← hpt]))
      exact h.missed i s (show ((L.curve i s) 0, (L.curve i s) 1) ∈ _ by rw [hs]; exact hd))
      hfill).2
  have hf' : (K₀.tangle' K₀.discHole).numFreeCircles = 1 := by
    refine le_antisymm ((h.descending_birth hX).numFreeCircles_le hY hfill') ?_
    obtain ⟨g, -⟩ := hfill'.isPiece.range_circle.superset
      ⟨_, rfl, fun s => ⟨h.circle s, fun hmem => isEmptyElim (mem_iUnion.1 hmem).choose⟩⟩
    exact g.pos
  exact ⟨‹_›, ‹_›, ‹_›, hf, hf'⟩

/-- The replacement of the column of a birth is made by the birth. -/
theorem isMadeBy_birth (K : T.ColumnCut c r a b V V') (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a L) (hY : T.IsSliceAt b L')
    (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
      ((z, t) ∈ T.carrier ↔ z ∈ L.image))
    (h : T.IsCircleColumn c r a b V V') : K.replacement.IsMadeBy (.birth D) := by
  let X : DrawnDiagram := ⟨L, D, V⟩
  let Y : DrawnDiagram := ⟨L', D.addCircle, V'⟩
  let K₀ : T.ColumnCut c r a b X.drawing Y.drawing := K
  obtain ⟨_, _, _, hf, hf'⟩ := K.pieces_birth hcol hX hY hrest h
  have hfill := K₀.isCutBy.isFilling_disc K₀.hole_discHole.1
  have hfill' := (K₀.isCutBy' hcol hrest).isFilling_disc K₀.hole_discHole.1
  let L := K₀.replacement
  have hone : ∀ m, L.marks.symm m = none →
      ∀ l, L.marks.symm l = none → m = l := by
    intro m hm l hl
    obtain ⟨w, rfl⟩ := (K₀.innerTangle.marks_symm_eq_none_iff _).1 hm
    obtain ⟨w', rfl⟩ := (K₀.innerTangle.marks_symm_eq_none_iff _).1 hl
    obtain ⟨e⟩ := nonempty_minimalMark_equiv (K₀.tangle' K₀.discHole)
    exact congrArg _ (e.injective ((Fin.subsingleton_iff_le_one.2 hf'.le).elim _ _))
  have hsame : ∀ i : Fin D.numFreeCircles,
      X.drawing.circleSet i = Y.drawing.circleSet (Fin.castSucc i) := fun i =>
    range_eq_of_missed h.missed (fun x hx hxL => hY.1.subset
      ((hrest b (right_mem_Icc.2 hcol.lt.le) x hx).2 hxL)) (h.kept i)
  have hlast : ∀ m, L.marking'.MarkLiesOn m (.inr (Fin.last D.numFreeCircles)) →
      L.marks.symm m = none := fun m hm => by
    by_contra hne
    obtain ⟨m₀, hm₀⟩ := Option.ne_none_iff_exists'.1 hne
    rcases K₀.exists_point_of_mem_marks hcol hrest ((PEquiv.mem_iff_mem _).1 hm₀) with
      ⟨-, hno⟩ | ⟨P, hP, -, hiff, -⟩
    · exact hno _ hm
    · obtain ⟨s, hs⟩ := (hiff _).2 hm
      exact hP (hs ▸ h.circle s)
  refine ⟨fun x x' => ?_, fun i m m' hm hm' => ?_, K₀.hasDistinctBoundary_replacement.1,
    K₀.hasDistinctBoundary_replacement.2, fun m => ?_, fun m => ?_,
    fun z hz => absurd hz List.not_mem_nil, fun z hz m l hm hl => ?_, ?_, ?_⟩
  · refine (K₀.mem_crossings_replacement_iff hcol hrest (e := fun x => x)
      (fun x _ => h.crossing x) x x').trans (and_congr_left' (iff_of_true (fun hx => ?_) ?_))
    · obtain ⟨z, -⟩ := K₀.isCutBy.exists_crossing_disc K₀.hole_discHole.1 K₀.hole_discHole.2 hx
      exact isEmptyElim z
    · exact Finset.notMem_empty x
  · refine ⟨_, rfl, ?_⟩
    rcases K₀.exists_point_of_mem_marks hcol hrest hm' with ⟨hno, -⟩ | ⟨P, -, hiff, hiff', -⟩
    · exact absurd hm (hno i)
    · exact (hiff' _).1 (hsame i ▸ (hiff i).2 hm)
  · refine iff_of_false (fun hm => ?_) fun ⟨z, hz, _⟩ => List.not_mem_nil hz
    obtain ⟨w, -⟩ := (K₀.innerTangle.marks_eq_none_iff _).1 hm
    obtain ⟨e⟩ := nonempty_minimalMark_equiv (K₀.tangle K₀.discHole)
    exact (Fin.cast hf (e w)).elim0
  · refine ⟨fun hm => ⟨_, List.mem_singleton_self _, ?_⟩, fun ⟨z, hz, hm⟩ => ?_⟩
    · have hl : L.marking'.MarkLiesOn
          (.inr ⟨Fin.last D.numFreeCircles, ⟨0, L.circleMarks_pos' _⟩⟩)
          (.inr (Fin.last D.numFreeCircles)) := rfl
      rw [hone m hm _ (hlast _ hl)]
      exact hl
    · obtain rfl := List.mem_singleton.1 hz
      exact hlast m hm
  · obtain rfl := List.mem_singleton.1 hz
    exact hone m (hlast m hm) l (hlast l hl)
  · rw [Nat.card_congr (Equiv.subtypeEquivRight K₀.innerTangle.arcs_eq_none_iff),
      Nat.card_range_of_injective K₀.innerTangle.source.arc.injective, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    exact (length_minimal_arcs (K₀.tangle K₀.discHole)).trans hf
  · rw [Nat.card_congr (Equiv.subtypeEquivRight K₀.innerTangle.arcs_symm_eq_none_iff),
      Nat.card_range_of_injective K₀.innerTangle.target.arc.injective, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    exact (length_minimal_arcs (K₀.tangle' K₀.discHole)).trans hf'

/-- Over the column of a death both pieces have no crossings and no ends, the first one circle
and the second none. -/
theorem pieces_death (K : T.ColumnCut c r a b V' V) (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a L') (hY : T.IsSliceAt b L)
    (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
      ((z, t) ∈ T.carrier ↔ z ∈ L'.image))
    (h : T.IsCircleColumn c r a b V V') :
    let K₀ : T.ColumnCut c r a b (⟨L', D.addCircle, V'⟩ : DrawnDiagram).drawing
      (⟨L, D, V⟩ : DrawnDiagram).drawing := K
    IsEmpty (Fin (K₀.tangle K₀.discHole).numCrossings) ∧
      IsEmpty (Fin (K₀.tangle' K₀.discHole).numCrossings) ∧
      IsEmpty (Fin (K₀.numEnds K₀.discHole)) ∧ (K₀.tangle K₀.discHole).numFreeCircles = 1 ∧
      (K₀.tangle' K₀.discHole).numFreeCircles = 0 := by
  intro _
  let X : DrawnDiagram := ⟨L', D.addCircle, V'⟩
  let Y : DrawnDiagram := ⟨L, D, V⟩
  let K₀ : T.ColumnCut c r a b X.drawing Y.drawing := K
  obtain ⟨_, _⟩ := K₀.isEmpty_crossings_of_injOn hcol hX hY hrest h.injOn
  have hfill := K₀.isCutBy.isFilling_disc K₀.hole_discHole.1
  have hfill' := (K₀.isCutBy' hcol hrest).isFilling_disc K₀.hole_discHole.1
  have : IsEmpty (Fin (K₀.numEnds K₀.discHole)) := by
    rw [K₀.numEnds_disc_eq_zero' hcol hrest h.missed]
    infer_instance
  have hf' : (K₀.tangle' K₀.discHole).numFreeCircles = 0 :=
    (isEmpty_crossings_of_missed hY (fun p hp hpt hd => by
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 (hY.1.subset (show (p.1, b) ∈ T.carrier by rwa [← hpt]))
      exact h.missed i s (show ((L.curve i s) 0, (L.curve i s) 1) ∈ _ by rw [hs]; exact hd))
      hfill').2
  have hf : (K₀.tangle K₀.discHole).numFreeCircles = 1 := by
    refine le_antisymm ((h.descending_death hY).numFreeCircles_le hX hfill) ?_
    obtain ⟨g, -⟩ := hfill.isPiece.range_circle.superset
      ⟨_, rfl, fun s => ⟨h.circle s, fun hmem => isEmptyElim (mem_iUnion.1 hmem).choose⟩⟩
    exact g.pos
  exact ⟨‹_›, ‹_›, ‹_›, hf, hf'⟩

/-- The replacement of the column of a death is made by the death. -/
theorem isMadeBy_death (K : T.ColumnCut c r a b V' V) (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a L') (hY : T.IsSliceAt b L)
    (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
      ((z, t) ∈ T.carrier ↔ z ∈ L'.image))
    (h : T.IsCircleColumn c r a b V V') : K.replacement.IsMadeBy (.death D) := by
  let X : DrawnDiagram := ⟨L', D.addCircle, V'⟩
  let Y : DrawnDiagram := ⟨L, D, V⟩
  let K₀ : T.ColumnCut c r a b X.drawing Y.drawing := K
  obtain ⟨_, _, _, hf, hf'⟩ := K.pieces_death hcol hX hY hrest h
  have hfill := K₀.isCutBy.isFilling_disc K₀.hole_discHole.1
  have hfill' := (K₀.isCutBy' hcol hrest).isFilling_disc K₀.hole_discHole.1
  let L := K₀.replacement
  have hone : ∀ m, L.marks m = none → ∀ l, L.marks l = none → m = l := by
    intro m hm l hl
    obtain ⟨w, rfl⟩ := (K₀.innerTangle.marks_eq_none_iff _).1 hm
    obtain ⟨w', rfl⟩ := (K₀.innerTangle.marks_eq_none_iff _).1 hl
    obtain ⟨e⟩ := nonempty_minimalMark_equiv (K₀.tangle K₀.discHole)
    exact congrArg _ (e.injective ((Fin.subsingleton_iff_le_one.2 hf.le).elim _ _))
  have hsame : ∀ i : Fin D.numFreeCircles,
      Y.drawing.circleSet i = X.drawing.circleSet (Fin.castSucc i) := fun i =>
    range_eq_of_missed h.missed (fun x hx hxL => (hrest b (right_mem_Icc.2 hcol.lt.le) x hx).1
      (hY.1.superset hxL)) (h.kept i)
  have hlast : ∀ m, L.marking.MarkLiesOn m (.inr (Fin.last D.numFreeCircles)) →
      L.marks m = none := fun m hm => by
    by_contra hne
    obtain ⟨m₀, hm₀⟩ := Option.ne_none_iff_exists'.1 hne
    rcases K₀.exists_point_of_mem_marks hcol hrest hm₀ with ⟨hno, -⟩ | ⟨P, hP, hiff, -, -⟩
    · exact hno _ hm
    · obtain ⟨s, hs⟩ := (hiff _).2 hm
      exact hP (hs ▸ h.circle s)
  refine ⟨fun x x' => ?_, fun i m m' hm hm' => ?_, K₀.hasDistinctBoundary_replacement.2,
    K₀.hasDistinctBoundary_replacement.1, fun m => ?_, fun m => ?_,
    fun z hz => absurd hz List.not_mem_nil, fun z hz m l hm hl => ?_, ?_, ?_⟩
  · have hout : ∀ y, X.drawing.crossingPoint y ∉ openRoundDisc c r := fun y hy => by
      obtain ⟨z, -⟩ := K₀.isCutBy.exists_crossing_disc K₀.hole_discHole.1 K₀.hole_discHole.2 hy
      exact isEmptyElim z
    refine (PEquiv.mem_iff_mem _).trans ((K₀.mem_crossings_replacement_iff hcol hrest
      (e := fun x => x) (fun x _ => (h.crossing x).symm) x' x).trans ?_)
    exact ⟨fun e => ⟨Finset.notMem_empty x, e.2.symm⟩, fun e => ⟨hout _, e.2.symm⟩⟩
  · refine ⟨_, rfl, ?_⟩
    rcases K₀.exists_point_of_mem_marks hcol hrest ((PEquiv.mem_iff_mem _).1 hm') with
      ⟨-, hno⟩ | ⟨P, -, hiff, hiff', -⟩
    · exact absurd hm (hno i)
    · exact (hiff _).1 (hsame i ▸ (hiff' i).2 hm)
  · refine iff_of_false (fun hm => ?_) fun ⟨z, hz, _⟩ => List.not_mem_nil hz
    obtain ⟨w, -⟩ := (K₀.innerTangle.marks_symm_eq_none_iff _).1 hm
    obtain ⟨e⟩ := nonempty_minimalMark_equiv (K₀.tangle' K₀.discHole)
    exact (Fin.cast hf' (e w)).elim0
  · refine ⟨fun hm => ⟨_, List.mem_singleton_self _, ?_⟩, fun ⟨z, hz, hm⟩ => ?_⟩
    · have hl : L.marking.MarkLiesOn
          (.inr ⟨Fin.last D.numFreeCircles, ⟨0, L.circleMarks_pos _⟩⟩)
          (.inr (Fin.last D.numFreeCircles)) := rfl
      show L.marking.MarkLiesOn m _
      rw [hone m hm _ (hlast _ hl)]
      exact hl
    · obtain rfl := List.mem_singleton.1 hz
      exact hlast m hm
  · obtain rfl := List.mem_singleton.1 hz
    exact hone m (hlast m hm) l (hlast l hl)
  · refine ((Nat.card_congr (Equiv.subtypeEquivRight
        K₀.innerTangle.arcs_symm_eq_none_iff)).trans (Nat.card_range_of_injective
          K₀.innerTangle.target.arc.injective)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact (length_minimal_arcs (K₀.tangle' K₀.discHole)).trans hf'
  · refine ((Nat.card_congr (Equiv.subtypeEquivRight
        K₀.innerTangle.arcs_eq_none_iff)).trans (Nat.card_range_of_injective
          K₀.innerTangle.source.arc.injective)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact (length_minimal_arcs (K₀.tangle K₀.discHole)).trans hf

end LinkCobordism.ColumnCut

end Canon

end
