import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FilledEdges
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.CircleReading
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.Inside

/-!
# The marks over the disc of a column

An edge of a piece between two crossings is an edge of the diagram, drawn inside the hole, and the
marks on it are those of the piece there. So where no component stays over the disc of a column,
the marks inside its replacement at the last time are one on each edge between crossings over
the disc.

## Main results

* `FilledMarking.markLiesOn_innerEdge_iff`;
* `LinkCobordism.ColumnCut.marks_symm_eq_none_iff_exists_innerEdge`,
  `LinkCobordism.ColumnCut.markLiesOn_innerEdge_unique`.
-/

noncomputable section

open Set

namespace Canon

open LinkHomology LinkHomology.KhovanovRozansky BarNatan CutMarking

namespace LinkHomology.KhovanovRozansky

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T : ∀ i, VirtualTangleDiagram (k i)}
  {i : Fin d} {y y' : Fin (T i).numCrossings × Fin 4}

/-- The places joined with an edge between two crossings of a piece are its two ends. -/
lemma eq_or_of_joined_innerEdge (hy : (T i).edge (.inl y) = .inl y')
    {g : PiecePlace T 0} (h : joinedSetoid A T (.inl ⟨i, .inl y⟩) g) :
    g = .inl ⟨i, .inl y⟩ ∨ g = .inl ⟨i, .inl y'⟩ := by
  let W : PiecePlace T 0 → Prop := fun g => g = .inl ⟨i, .inl y⟩ ∨ g = .inl ⟨i, .inl y'⟩
  have hy' : (T i).edge (.inl y') = .inl y := by rw [← hy, (T i).edge_edge]
  have hstep : ∀ g, W g → W (joined A T g) ∧ W (ArcCode.glueSwap g) := by
    rintro g (rfl | rfl)
    · exact ⟨.inr (congrArg (fun p => Sum.inl (Sigma.mk i p)) hy), .inl rfl⟩
    · exact ⟨.inl (congrArg (fun p => Sum.inl (Sigma.mk i p)) hy'), .inr rfl⟩
  have key : joinedSetoid A T ≤ Setoid.ker W := by
    refine Setoid.eqvGen_le ?_
    rintro u v (rfl | rfl)
    · exact propext ⟨fun hu => (hstep u hu).1, fun hu => by
        have := (hstep _ hu).1
        rwa [show joined A T (joined A T u) = u from
          A.glueArc_involutive (fun i => (T i).edge_edge) u] at this⟩
    · exact propext ⟨fun hu => (hstep u hu).2, fun hu => by
        have := (hstep _ hu).2
        rwa [ArcCode.glueSwap_involutive u] at this⟩
  exact (iff_of_eq (Setoid.ker_def.1 (key h))).1 (.inl rfl)

variable {D : LinkDiagram}

/-- An edge between two crossings of a piece is an edge of the diagram. -/
lemma edge_crossing_of_innerEdge (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D))
    (hy : (T i).edge (.inl y) = .inl y') :
    D.edge (c.crossing ⟨i, y.1⟩, y.2) = (c.crossing ⟨i, y'.1⟩, y'.2) := by
  have hp : A.pathPartner (fun i => (T i).edge_edge) (fun i => (T i).edge_ne)
      (.inl ⟨i, y⟩ : OuterPlace T 0) = .inl ⟨i, y'⟩ :=
    (A.pathPartner_eq_iff (fun i => (T i).edge_edge) fun i => (T i).edge_ne).2
      ⟨fun e => (T i).edge_ne _ (hy.trans (congrArg Sum.inl (eq_of_heq
          (Sigma.mk.inj_iff.1 (Sum.inl_injective e)).2).symm)),
        (A.mem_glueClass_iff fun i => (T i).edge_edge).2
          (.rel _ _ (.inl (congrArg (fun p => Sum.inl (Sigma.mk i p)) hy)))⟩
  exact Sum.inl_injective ((edge_place c (.inl ⟨i, y⟩)).trans (congrArg _ hp))

namespace FilledMarking

variable {c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}
  {hdir : A.IsDirected (fun i => (T i).isInward) (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {ν : ∀ i, Marking (T i)} (F : FilledMarking c hdir ν) (hy : (T i).edge (.inl y) = .inl y')

include hy

/-- The marks on an edge between two crossings of a piece are those of the piece there. -/
theorem markLiesOn_innerEdge_iff (n : Name A ν) :
    LinkMarking.MarkLiesOn F.marking (F.mark n) (.inl (c.crossing ⟨i, y.1⟩, y.2)) ↔
      ∃ x j, n = .inr (.inr ⟨i, .inl ⟨x, j⟩⟩) ∧ (x.1 = .inl y ∨ x.1 = .inl y') := by
  have hedge := edge_crossing_of_innerEdge c hy
  constructor
  · intro h
    rcases hn : F.mark n with ⟨X, j⟩ | p <;> rw [hn] at h
    swap
    · exact h.elim
    have hX : ∃ g, lineOf c ν (.inl X) = .inl (Quotient.mk _ g) ∧
        (g = .inl ⟨i, .inl y⟩ ∨ g = .inl ⟨i, .inl y'⟩) := by
      rcases h with h | h
      · refine ⟨_, ?_, .inl rfl⟩
        show Sum.inl (Quotient.mk _ (ArcCode.remainingIncl k ((place c).symm X.1))) = _
        rw [h]
        exact congrArg (fun a => Sum.inl (Quotient.mk _ (ArcCode.remainingIncl k a)))
          ((place c).symm_apply_apply (Sum.inl ⟨i, y⟩))
      · refine ⟨_, ?_, .inr rfl⟩
        show Sum.inl (Quotient.mk _ (ArcCode.remainingIncl k ((place c).symm X.1))) = _
        rw [h, hedge]
        exact congrArg (fun a => Sum.inl (Quotient.mk _ (ArcCode.remainingIncl k a)))
          ((place c).symm_apply_apply (Sum.inl ⟨i, y'⟩))
    obtain ⟨g, hg, hgW⟩ := hX
    have hline := (F.lineOf_eq_of_edge hn).trans hg
    have hW : ∀ g', lineOf c ν (.inr n) = .inl (Quotient.mk _ g') →
        g' = .inl ⟨i, .inl y⟩ ∨ g' = .inl ⟨i, .inl y'⟩ := fun g' hg' => by
      have hj : joinedSetoid A T g g' :=
        Quotient.exact (Sum.inl_injective (hline.symm.trans hg'))
      refine eq_or_of_joined_innerEdge hy (Setoid.trans' _ ?_ hj)
      rcases hgW with rfl | rfl
      · exact .refl _
      · exact .rel _ _ (.inl (congrArg (fun p => Sum.inl (Sigma.mk i p)) hy))
    rcases n with o | a | ⟨i', ⟨x, l⟩ | f⟩
    · rcases hW _ rfl with e | e <;> exact absurd e Sum.inr_ne_inl
    · exact absurd hline Sum.inr_ne_inl
    · rcases hW _ rfl with e | e <;>
        obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1 (Sum.inl_injective e)
      exacts [⟨x, l, rfl, .inl (eq_of_heq e')⟩, ⟨x, l, rfl, .inr (eq_of_heq e')⟩]
    · exact absurd hline Sum.inr_ne_inl
  · rintro ⟨x, l, rfl, hx⟩
    rcases hn : F.mark (.inr (.inr ⟨i, .inl ⟨x, l⟩⟩)) with ⟨X, j⟩ | p
    swap
    · exact absurd hn (F.piece_edge_ne_circle (by rcases hx with e | e <;> rw [e] <;> rfl) p)
    have hj : joinedSetoid A T (.inl ⟨i, x.1⟩) (ArcCode.remainingIncl k ((place c).symm X.1)) :=
      Quotient.exact (Sum.inl_injective (F.lineOf_eq_of_edge hn))
    have hW := eq_or_of_joined_innerEdge hy (g := ArcCode.remainingIncl k ((place c).symm X.1)) (by
      rcases hx with e | e <;> rw [e] at hj
      · exact hj
      · exact Setoid.trans' _ (.rel _ _ (.inl (congrArg (fun p => Sum.inl (Sigma.mk i p)) hy))) hj)
    generalize ha : (place c).symm X.1 = a at hW
    rcases a with ⟨i', z⟩ | o
    · have hX : X.1 = .inl (c.crossing ⟨i', z.1⟩, z.2) := by
        rw [← (place c).apply_symm_apply X.1, ha]
        rfl
      rcases hW with e | e <;>
        obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1 (Sum.inl_injective e) <;>
        obtain rfl := Sum.inl_injective (eq_of_heq e')
      exacts [.inl hX, .inr (hedge ▸ hX)]
    · exact o.elim0

omit hy in
/-- Where the marking of a piece has one mark on each edge between crossings and none on other
edges, and the piece has no circle, its marks are those on its edges between crossings. -/
theorem exists_mark_piece_iff (hf : (T i).numFreeCircles = 0)
    (hν : ∀ x, (ν i).edgeMarks x = (Marking.onInnerEdges (T i)).edgeMarks x)
    (m : F.marking.InternalMark) :
    (∃ w, F.mark (.inr (.inr ⟨i, w⟩)) = m) ↔ ∃ y y', (T i).edge (.inl y) = .inl y' ∧
      LinkMarking.MarkLiesOn F.marking m (.inl (c.crossing ⟨i, y.1⟩, y.2)) := by
  constructor
  · rintro ⟨⟨x, j⟩ | ⟨f, -⟩, rfl⟩
    swap
    · exact (Fin.cast hf f).elim0
    have hj := j.pos
    rw [hν x] at hj
    rcases hx : x.1 with y | o
    swap
    · exact absurd hj (by simp [Marking.onInnerEdges, hx])
    rcases hy : (T i).edge (.inl y) with y' | o
    swap
    · exact absurd hj (by simp [Marking.onInnerEdges, hx, hy])
    exact ⟨y, y', hy, (F.markLiesOn_innerEdge_iff hy _).2 ⟨x, j, rfl, .inl hx⟩⟩
  · rintro ⟨y, y', hy, hm⟩
    obtain ⟨n, rfl⟩ := F.mark.surjective m
    obtain ⟨x, j, rfl, -⟩ := (F.markLiesOn_innerEdge_iff hy _).1 hm
    exact ⟨_, rfl⟩

/-- With at most one mark on each edge of the piece, an edge between two of its crossings has one
mark only. -/
theorem eq_of_markLiesOn_innerEdge
    (hν : ∀ x, (ν i).edgeMarks x = (Marking.onInnerEdges (T i)).edgeMarks x)
    {m m' : F.marking.InternalMark}
    (hm : LinkMarking.MarkLiesOn F.marking m (.inl (c.crossing ⟨i, y.1⟩, y.2)))
    (hm' : LinkMarking.MarkLiesOn F.marking m' (.inl (c.crossing ⟨i, y.1⟩, y.2))) : m = m' := by
  obtain ⟨n, rfl⟩ := F.mark.surjective m
  obtain ⟨n', rfl⟩ := F.mark.surjective m'
  obtain ⟨x, j, rfl, hx⟩ := (F.markLiesOn_innerEdge_iff hy _).1 hm
  obtain ⟨x', j', rfl, hx'⟩ := (F.markLiesOn_innerEdge_iff hy _).1 hm'
  have hxx : x = x' := by
    have hs := x.2
    have hs' := x'.2
    have hne := isSource_edge (T i) (.inl y)
    rw [hy] at hne
    refine Subtype.ext ?_
    rcases hx with e | e <;> rcases hx' with e' | e' <;> rw [e] at hs <;> rw [e'] at hs' <;>
      rw [e, e']
    all_goals rw [hs, hs'] at hne; exact absurd hne Bool.false_ne_true.symm
  subst hxx
  have h₁ : (ν i).edgeMarks x ≤ 1 := by
    rw [hν x]
    simp [Marking.onInnerEdges]
    split <;> omega
  obtain rfl : j = j' := Fin.ext (by have := j.isLt; have := j'.isLt; omega)
  rfl

end FilledMarking

end LinkHomology.KhovanovRozansky

namespace LinkDiagram.Drawing.IsCutBy

variable {D : LinkDiagram} {L : Link} {V : D.Drawing L} {d : ℕ} {k : Fin d → ℕ}
  {R : PictureRegion d} {A : ArcCode k 0} {hole : ∀ i, Fin (k i) → PictureEnd}
  {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {T : ∀ i, VirtualTangleDiagram (k i)} {point : ∀ i, Fin (T i).numCrossings → ℝ × ℝ}
  {ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd}
  {inner : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}

/-- An edge between two crossings of the piece over a disc is drawn inside it. -/
theorem edgeInside_of_innerEdge (h : V.IsCutBy R hole circle point ends inner c) {i : Fin d}
    {ctr : ℝ × ℝ} {r : ℝ} (hdisc : R.hole i = .disc ctr r)
    {y y' : Fin (T i).numCrossings × Fin 4} (hy : (T i).edge (.inl y) = .inl y') :
    V.EdgeInside (c.crossing ⟨i, y.1⟩, y.2) (openRoundDisc ctr r) := fun p hp => by
  by_contra hout
  obtain ⟨o, ho, -⟩ := (h.isFilling_disc hdisc).exists_rim_of_liesOn V
    (fun x => c.crossing ⟨i, x⟩) (h.crossingPoint_cut i) hp hout
  exact Sum.inl_ne_inr (hy.symm.trans ho)

end LinkDiagram.Drawing.IsCutBy

namespace LinkCobordism.ColumnCut

variable {L₀ L₁ L L' : Link} {S : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
  {D D' : LinkDiagram} {V : D.Drawing L} {V' : D'.Drawing L'}
  (K : S.ColumnCut c r a b V V')

/-- Without circles over the disc, the marks inside the replacement at the first time are those
on the edges between crossings there. -/
theorem marks_eq_none_iff_exists_innerEdge
    (hf : (K.tangle (Fin.castAdd K.numOutside 0)).numFreeCircles = 0)
    (m : K.replacement.marking.InternalMark) :
    K.replacement.marks m = none ↔ ∃ y y', (K.tangle (Fin.castAdd K.numOutside 0)).edge (.inl y) =
      .inl y' ∧ K.replacement.marking.MarkLiesOn m
        (.inl (K.cut.crossing ⟨Fin.castAdd K.numOutside 0, y.1⟩, y.2)) :=
  (K.innerTangle.marks_eq_none_iff m).trans
    ((K.filling (Marking.minimal _) fun _ => Nat.one_pos).exists_mark_piece_iff hf (fun _ => rfl) m)

/-- Without circles over the disc, the marks inside the replacement at the last time are those on
the edges between crossings there. -/
theorem marks_symm_eq_none_iff_exists_innerEdge
    (hf : (K.tangle' (Fin.castAdd K.numOutside 0)).numFreeCircles = 0)
    (m : K.replacement.marking'.InternalMark) :
    K.replacement.marks.symm m = none ↔ ∃ y y',
      (K.tangle' (Fin.castAdd K.numOutside 0)).edge (.inl y) = .inl y' ∧
        K.replacement.marking'.MarkLiesOn m
          (.inl (K.cut'.crossing ⟨Fin.castAdd K.numOutside 0, y.1⟩, y.2)) :=
  (K.innerTangle.marks_symm_eq_none_iff m).trans
    ((K.filling' (Marking.minimal _) fun _ => Nat.one_pos).exists_mark_piece_iff hf
      (fun _ => rfl) m)

/-- An edge between crossings over the disc at the last time has one mark. -/
theorem markLiesOn_innerEdge_unique
    {y y' : Fin (K.tangle' (Fin.castAdd K.numOutside 0)).numCrossings × Fin 4}
    (hy : (K.tangle' (Fin.castAdd K.numOutside 0)).edge (.inl y) = .inl y')
    {m m' : K.replacement.marking'.InternalMark}
    (hm : K.replacement.marking'.MarkLiesOn m
      (.inl (K.cut'.crossing ⟨Fin.castAdd K.numOutside 0, y.1⟩, y.2)))
    (hm' : K.replacement.marking'.MarkLiesOn m'
      (.inl (K.cut'.crossing ⟨Fin.castAdd K.numOutside 0, y.1⟩, y.2))) : m = m' :=
  (K.filling' (Marking.minimal _) fun _ => Nat.one_pos).eq_of_markLiesOn_innerEdge hy
    (fun _ => rfl) hm hm'

end LinkCobordism.ColumnCut

end Canon

end
