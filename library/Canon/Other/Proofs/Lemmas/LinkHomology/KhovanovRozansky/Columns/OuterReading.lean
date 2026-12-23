import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.CircleReading
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.Inside

/-!
# The replacement of a resting column read outside its disc

Where a column rests outside its disc, the replacement matches a crossing drawn outside to the
one drawn at its place, and matched marks are on the free circles through one point outside it.

## Main results

* `LinkCobordism.ColumnCut.mem_crossings_replacement_iff`;
* `LinkCobordism.ColumnCut.exists_point_of_mem_marks`.
-/

noncomputable section

open Set

namespace Canon

/-- A point on a free circle is on no other. -/
lemma LinkDiagram.Drawing.mem_circleSet_iff_eq {D : LinkDiagram} {L : Link} (V : D.Drawing L)
    {P : EuclideanSpace ℝ (Fin 3)} {f : Fin D.numFreeCircles} (hP : P ∈ V.circleSet f)
    (g : Fin D.numFreeCircles) : P ∈ V.circleSet g ↔ f = g := by
  refine ⟨fun hg => V.circleSet_injective ?_, fun h => h ▸ hP⟩
  obtain ⟨s, hs⟩ := hP
  obtain ⟨t, ht⟩ := hg
  show range (L.curve _) = range (L.curve _)
  rw [(L.eq_imp _ _ _ _ (hs.trans ht.symm)).1]

open LinkHomology.KhovanovRozansky in
/-- A mark lies on a free circle exactly when it is a mark of that circle. -/
lemma LinkHomology.KhovanovRozansky.markLiesOn_circle_iff {D : LinkDiagram} (μ : LinkMarking D)
    (m : μ.InternalMark) (f : Fin D.numFreeCircles) :
    μ.MarkLiesOn m (.inr f) ↔ ∃ p, m = .inr p ∧ p.1 = f := by
  rcases m with m | p
  · exact ⟨fun h => (h : False).elim, fun ⟨_, h, _⟩ => absurd h Sum.inl_ne_inr⟩
  · exact ⟨fun h => ⟨p, rfl, h⟩, fun ⟨_, h, h'⟩ => by obtain rfl := Sum.inr_injective h; exact h'⟩

namespace LinkCobordism.ColumnCut

open LinkHomology LinkHomology.KhovanovRozansky BarNatan LinkDiagram.Drawing

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram}
  (K : T.ColumnCut c r a b X.drawing Y.drawing) (hcol : T.IsColumn c r a b)
  (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
    ((z, t) ∈ T.carrier ↔ z ∈ X.link.image))

include hcol hrest

/-- The matched crossings are those drawn outside the disc, by their places. -/
theorem mem_crossings_replacement_iff {e : Fin X.diagram.numCrossings → Fin Y.diagram.numCrossings}
    (he : ∀ x, X.drawing.crossingPoint x ∉ openRoundDisc c r →
      Y.drawing.crossingPoint (e x) = X.drawing.crossingPoint x)
    (x : Fin X.diagram.numCrossings) (x' : Fin Y.diagram.numCrossings) :
    x' ∈ K.replacement.crossings x ↔
      X.drawing.crossingPoint x ∉ openRoundDisc c r ∧ e x = x' := by
  have hV := K.isCutBy
  have hV' := K.isCutBy' hcol hrest
  obtain ⟨⟨i, z⟩, rfl⟩ := K.cut.crossing.surjective x
  by_cases hi : i = K.discHole
  · subst hi
    have hn : K.replacement.crossings (K.cut.crossing ⟨K.discHole, z⟩) = none :=
      (K.innerTangle.crossings_eq_none_iff _).2 ⟨z, rfl⟩
    exact ⟨fun h => absurd (hn.symm.trans h : (none : Option _) = some x') (by simp),
      fun h => absurd (hV.crossingPoint_disc K.hole_discHole.1 z) h.1⟩
  obtain ⟨P, hP⟩ := K.hole_discHole.2 i hi
  have hout : X.drawing.crossingPoint (K.cut.crossing ⟨i, z⟩) ∉ openRoundDisc c r := by
    rw [hV.crossingPoint_crossing hP z]
    exact hV.carrier_notMem K.hole_discHole.1 hi (by rw [hP]; rfl)
  have hne : K.replacement.crossings (K.cut.crossing ⟨i, z⟩) ≠ none := fun h => by
    obtain ⟨z', hz⟩ := (K.innerTangle.crossings_eq_none_iff _).1 h
    exact hi (congrArg Sigma.fst (K.cut.crossing.injective hz)).symm
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hne
  have hp' : congrPEquiv K.cut.crossing K.cut'.crossing (sigmaPEquiv _)
      (K.cut.crossing ⟨i, z⟩) = some p := hp
  rw [congrPEquiv_apply] at hp'
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp'
  obtain ⟨z', -, rfl⟩ := Option.map_eq_some_iff.1 hq
  have hkey : e (K.cut.crossing ⟨i, z⟩) = K.cut'.crossing ⟨i, z'⟩ :=
    Y.drawing.crossingPoint_injective (((he _ hout).trans (hV.crossingPoint_crossing hP z)).trans
      (hV'.crossingPoint_crossing hP z').symm)
  rw [hp]
  exact ⟨fun h => ⟨hout, hkey.trans (Option.some.inj h)⟩,
    fun h => congrArg some (hkey.symm.trans h.2)⟩

/-- Matched marks are on no free circle at all, or on exactly the free circles through some
point outside the disc. -/
theorem exists_point_of_mem_marks {m : K.replacement.marking.InternalMark}
    {m' : K.replacement.marking'.InternalMark} (h : m' ∈ K.replacement.marks m) :
    ((∀ f, ¬ K.replacement.marking.MarkLiesOn m (.inr f)) ∧
        ∀ f, ¬ K.replacement.marking'.MarkLiesOn m' (.inr f)) ∨
      ∃ P : EuclideanSpace ℝ (Fin 3), (P 0, P 1) ∉ openRoundDisc c r ∧
        (∀ f, P ∈ X.drawing.circleSet f ↔ K.replacement.marking.MarkLiesOn m (.inr f)) ∧
        (∀ f, P ∈ Y.drawing.circleSet f ↔ K.replacement.marking'.MarkLiesOn m' (.inr f)) ∧
        ∀ z j, K.replacement.marking'.MarkLiesOn m' (.inl z) → P ∈ range (Y.link.curve j) →
          (Y.drawing.strand (z.1, LinkDiagram.isUpper z)).1 = j := by
  let F := K.filling (Marking.minimal _) fun _ => Nat.one_pos
  let F' := K.filling' (Marking.minimal _) fun _ => Nat.one_pos
  have hV := K.isCutBy
  have hV' := K.isCutBy' hcol hrest
  obtain ⟨n, rfl⟩ := F.mark.surjective m
  have h' : congrPEquiv F.mark F'.mark (FilledMarking.namesPEquiv
      (K.pieceMatchings (Marking.minimal _) (Marking.minimal _) ⊥)) (F.mark n) = some m' := h
  rw [congrPEquiv_apply] at h'
  obtain ⟨n', hnn, rfl⟩ := Option.map_eq_some_iff.1 h'
  rcases n with y | z | ⟨i, w⟩
  · obtain rfl : Sum.inl y = n' := Option.some.inj hnn
    refine .inr ⟨_, hV.hole_notMem K.hole_discHole.1 y.1 y.2,
      fun f => (F.mem_circleSet_iff hV K.isPlanar y f).trans ?_,
      fun f => (F'.mem_circleSet_iff hV' K.isPlanar' y f).trans ?_,
      fun z j hz hP => F'.strand_eq_of_markLiesOn hV' K.isPlanar' hz hP⟩
    · exact (markLiesOn_circle_iff F.marking _ f).symm
    · exact (markLiesOn_circle_iff F'.marking _ f).symm
  · obtain rfl : Sum.inr (Sum.inl z) = n' := Option.some.inj hnn
    obtain ⟨u, hu, hin⟩ := (K.isPiece.range_circle ▸ mem_range_self z : K.circle z ∈ _)
    obtain ⟨p, hp⟩ := F.exists_mark_closedArc z
    obtain ⟨p', hp'⟩ := F'.exists_mark_closedArc z
    have hset : X.drawing.circleSet p.1 = K.circle z :=
      (congrArg X.drawing.circleSet (F.circle_of_closedArc hp).symm).trans (hV.circleSet_cut _)
    have hset' : Y.drawing.circleSet p'.1 = K.circle z :=
      (congrArg Y.drawing.circleSet (F'.circle_of_closedArc hp').symm).trans (hV'.circleSet_cut _)
    refine .inr ⟨X.link.curve u 0, fun hd => (hin 0).2 (mem_iUnion.2 ⟨K.discHole, by
        rw [K.hole_discHole.1]
        exact le_of_lt (α := ℝ) hd⟩), fun f => ?_, fun f => ?_, fun v j hv => ?_⟩
    · refine (mem_circleSet_iff_eq X.drawing (f := p.1) ?_ f).trans ?_
      · rw [hset, hu]; exact mem_range_self _
      · exact ⟨fun e => ((markLiesOn_circle_iff F.marking _ f).2 ⟨p, hp, e⟩),
          fun e => by
            obtain ⟨q, hq, rfl⟩ := (markLiesOn_circle_iff F.marking _ f).1 e
            rw [Sum.inr_injective (hp.symm.trans hq)]⟩
    · refine (mem_circleSet_iff_eq Y.drawing (f := p'.1) ?_ f).trans ?_
      · rw [hset', hu]; exact mem_range_self _
      · exact ⟨fun e => ((markLiesOn_circle_iff F'.marking _ f).2 ⟨p', hp', e⟩),
          fun e => by
            obtain ⟨q, hq, rfl⟩ := (markLiesOn_circle_iff F'.marking _ f).1 e
            rw [Sum.inr_injective (hp'.symm.trans hq)]⟩
    · rw [show F'.mark (Sum.inr (Sum.inl z)) = _ from hp'] at hv
      exact hv.elim
  · have hi : i ≠ K.discHole := by
      rintro rfl
      exact absurd (((K.innerTangle.marks_eq_none_iff _).2 ⟨w, rfl⟩).symm.trans h :
        (none : Option _) = some (F'.mark n')) (by simp)
    obtain ⟨w', -, rfl⟩ : ∃ w', True ∧
        (Sum.inr (Sum.inr ⟨i, w'⟩) : CutMarking.Name K.code _) = n' := by
      change Option.map _ (Option.map _ (sigmaPEquiv _ _)) = some n' at hnn
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hnn
      obtain ⟨v, hv', rfl⟩ := Option.map_eq_some_iff.1 hv
      obtain ⟨w', -, rfl⟩ := Option.map_eq_some_iff.1 hv'
      exact ⟨w', trivial, rfl⟩
    induction i using Fin.addCases with
    | left v => exact absurd (congrArg _ (Subsingleton.elim v 0)) hi
    | right v =>
      obtain ⟨P, hP⟩ := K.hole_discHole.2 _ hi
      refine .inl ⟨fun f hf => ?_, fun f hf => ?_⟩
      · obtain ⟨q, hq, -⟩ := (markLiesOn_circle_iff F.marking _ f).1 hf
        rcases w with ⟨x, j⟩ | ⟨g, j⟩
        · refine F.piece_edge_ne_circle ?_ _ hq
          rcases hx : x.1 with y | o
          · rfl
          · exact absurd j.pos (by simp [Marking.minimal, Marking.onInnerEdges, hx])
        · exact absurd (g.isLt.trans_eq (hV.numCrossings_crossing hP).2) (Nat.not_lt_zero _)
      · obtain ⟨q, hq, -⟩ := (markLiesOn_circle_iff F'.marking _ f).1 hf
        rcases w' with ⟨x, j⟩ | ⟨g, j⟩
        · refine F'.piece_edge_ne_circle ?_ _ hq
          rcases hx : x.1 with y | o
          · rfl
          · exact absurd j.pos (by simp [Marking.minimal, Marking.onInnerEdges, hx])
        · exact absurd (g.isLt.trans_eq (hV'.numCrossings_crossing hP).2) (Nat.not_lt_zero _)

end LinkCobordism.ColumnCut

end Canon

end
