import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.InnerRuns
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.ThroughRuns
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.OuterReading
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.PassingCount
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.SideMarks
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.InnerEdgeTangle
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.StepMap

/-!
# The column of a move that adds crossings

Over the column of a move that adds crossings the piece at the first time has none, and besides
the arcs of the move there may be others that pass. With these matched, the disc of the column
has the inside of a replacement made by the move: the edges between crossings there are the sides
of the move, a circle that the move meets goes on to an edge at its outer slots, and the arcs
inside are one for each outer slot by which a strand comes in.

## Main definitions

* `LinkCobordism.IsAddition`: what the two drawings have over and outside the disc;
* `LinkCobordism.ColumnCut.passingReplacement`: the replacement with passing arcs matched.

## Main results

* `LinkCobordism.ColumnCut.outer_of_markLiesOn_circle`;
* `LinkCobordism.ColumnCut.isPrescribed_passingReplacement`.
-/

noncomputable section

open Set

namespace Canon

open LinkHomology LinkHomology.KhovanovRozansky

namespace LinkCobordism

/-- The second drawing has over the disc the crossings `s'` and the sides of a move that adds
them to the first, both drawn inside a smaller disc, and outside that disc is the first. -/
structure IsAddition {L L' : Link} {D D' : LinkDiagram} (V : D.Drawing L) (V' : D'.Drawing L')
    (c : ℝ × ℝ) (r₀ r : ℝ) (s' : Finset (Fin D'.numCrossings))
    (e : Fin D.numCrossings → Fin D'.numCrossings)
    (f : Fin D.numFreeCircles → (Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles)
    (sides : List (Fin D'.numCrossings × Fin 4)) : Prop where
  /-- The drawings agree outside the smaller disc. -/
  agrees : V.AgreesOutside V' (openRoundDisc c r₀) ∅ s' e f
  /-- The other crossings of the second are those of the first. -/
  surj : ∀ y, y ∉ s' → ∃ x, e x = y
  /-- The sides are drawn inside the smaller disc. -/
  side : ∀ z ∈ sides, V'.EdgeInside z (openRoundDisc c r₀)
  /-- They lead from crossings of the move to crossings of the move. -/
  side_mem : ∀ z ∈ sides, z.1 ∈ s' ∧ (D'.edge z).1 ∈ s'
  /-- Only the sides stay in the smaller disc. -/
  last : ∀ z, V'.crossingPoint z.1 ∈ openRoundDisc c r₀ →
    V'.EdgeInside z (closure (openRoundDisc c r₀)) → z ∈ sides ∨ D'.edge z ∈ sides
  /-- The smaller disc is in the larger. -/
  subset : openRoundDisc c r₀ ⊆ openRoundDisc c r
  /-- A crossing of the first over the disc is over the smaller. -/
  crossing : ∀ x, V.crossingPoint x ∈ openRoundDisc c r → V.crossingPoint x ∈ openRoundDisc c r₀
  /-- A crossing of the second over the disc is over the smaller. -/
  crossing' : ∀ x, V'.crossingPoint x ∈ openRoundDisc c r →
    V'.crossingPoint x ∈ openRoundDisc c r₀
  /-- Every component of the first leaves the disc. -/
  leaves : ∀ i, ∃ u, L.shadow i u ∉ roundDisc c r
  /-- Every component of the second leaves the disc. -/
  leaves' : ∀ i, ∃ u, L'.shadow i u ∉ roundDisc c r
  /-- An edge of the second inside the disc is inside the smaller. -/
  edgeInside' : ∀ x, V'.EdgeInside x (openRoundDisc c r) →
    V'.EdgeInside x (closure (openRoundDisc c r₀))
  /-- The first runs through the disc where the second does. -/
  runsThrough : ∀ x y, x ≠ y → L.RunsThrough (openRoundDisc c r) x y →
    L'.RunsThrough (openRoundDisc c r) x y
  /-- The components correspond with the same points off the smaller disc. -/
  exists_components : ∃ g : Fin L.numComponents ≃ Fin L'.numComponents,
    ∀ i z, (z 0, z 1) ∉ openRoundDisc c r₀ →
      (z ∈ range (L'.curve (g i)) ↔ z ∈ range (L.curve i))

namespace IsAddition

variable {L L' : Link} {D D' : LinkDiagram} {V : D.Drawing L} {V' : D'.Drawing L'} {c : ℝ × ℝ}
  {r₀ r : ℝ} {s' : Finset (Fin D'.numCrossings)}
  {e : Fin D.numCrossings → Fin D'.numCrossings}
  {f : Fin D.numFreeCircles → (Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles}
  {sides : List (Fin D'.numCrossings × Fin 4)} (hM : IsAddition V V' c r₀ r s' e f sides)

include hM

/-- No crossing of the first drawing is over the disc. -/
lemma crossingPoint_notMem (x : Fin D.numCrossings) :
    V.crossingPoint x ∉ openRoundDisc c r := fun h =>
  (hM.agrees.1 x (Finset.notMem_empty _)).2.1 (subset_closure (hM.crossing x h))

/-- A crossing of the second drawing is over the disc exactly when it is one of the move. -/
lemma crossingPoint_mem_iff (y : Fin D'.numCrossings) :
    V'.crossingPoint y ∈ openRoundDisc c r ↔ y ∈ s' := by
  refine ⟨fun h => by_contra fun hy => ?_, fun h => hM.subset (hM.agrees.2.2.1 y h)⟩
  obtain ⟨x, rfl⟩ := hM.surj y hy
  have hx := hM.agrees.1 x (Finset.notMem_empty _)
  exact hx.2.1 (hx.2.2 ▸ subset_closure (hM.crossing' _ h))

end IsAddition

namespace ColumnCut

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram}
  (K : T.ColumnCut c r a b X.drawing Y.drawing)

/-- The replacement of a column that also matches the arcs passing over the disc. -/
def passingReplacement : DiagramMatching X.diagram Y.diagram :=
  K.replacementWith (Marking.minimal _) (Marking.minimal _) (fun _ => Nat.one_pos)
    (fun _ => Nat.one_pos) (MarkingMatching.sameArcs _ _)

/-- Matching passing arcs matches no further crossing. -/
lemma crossings_passingReplacement : K.passingReplacement.crossings = K.replacement.crossings := by
  refine congrArg (congrPEquiv K.cut.crossing K.cut'.crossing)
    (congrArg sigmaPEquiv (funext fun i => ?_))
  induction i using Fin.addCases with
  | left z =>
    obtain rfl : z = 0 := Subsingleton.elim _ _
    rfl
  | right x => simp only [pieceMatchings, atDisc_outside]

/-- Matching passing arcs matches no further mark. -/
lemma marks_passingReplacement : K.passingReplacement.marks = K.replacement.marks := by
  have h : ∀ i, (K.pieceMatchings (Marking.minimal _) (Marking.minimal _)
      (MarkingMatching.sameArcs _ _) i).marks =
        (K.pieceMatchings (Marking.minimal _) (Marking.minimal _) ⊥ i).marks := fun i => by
    induction i using Fin.addCases with
    | left z =>
      obtain rfl : z = 0 := Subsingleton.elim _ _
      rfl
    | right x => simp only [pieceMatchings, atDisc_outside]
  show congrPEquiv _ _ _ = congrPEquiv _ _ _
  unfold FilledMarking.namesPEquiv
  rw [funext h]

section Adds

variable (hcol : T.IsColumn c r a b)
  (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
    ((z, t) ∈ T.carrier ↔ z ∈ X.link.image))
  {r₀ : ℝ} {s' : Finset (Fin Y.diagram.numCrossings)}
  {e : Fin X.diagram.numCrossings → Fin Y.diagram.numCrossings}
  {f : Fin X.diagram.numFreeCircles →
    (Fin Y.diagram.numCrossings × Fin 4) ⊕ Fin Y.diagram.numFreeCircles}
  {sides : List (Fin Y.diagram.numCrossings × Fin 4)}
  (hM : IsAddition X.drawing Y.drawing c r₀ r s' e f sides)

include hcol hrest hM in
/-- An edge between crossings over the disc is a side of the move, and so conversely. -/
lemma isLeft_edge_iff (y : Fin (K.tangle' K.discHole).numCrossings × Fin 4) :
    ((K.tangle' K.discHole).edge (.inl y)).isLeft ↔
      (K.cut'.crossing ⟨K.discHole, y.1⟩, y.2) ∈ sides ∨
        Y.diagram.edge (K.cut'.crossing ⟨K.discHole, y.1⟩, y.2) ∈ sides := by
  have hV' := K.isCutBy' hcol hrest
  have hd := K.hole_discHole.1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨y', hy⟩ := Sum.isLeft_iff.1 h
    exact hM.last _ (hM.crossing' _ (hV'.crossingPoint_disc hd y.1))
      (hM.edgeInside' _ (hV'.edgeInside_of_innerEdge hd hy))
  · let w : Fin Y.diagram.numCrossings × Fin 4 := (K.cut'.crossing ⟨K.discHole, y.1⟩, y.2)
    have hin : Y.drawing.EdgeInside w (openRoundDisc c r₀) := h.elim (hM.side w) fun h p hp =>
      hM.side _ h p (Y.drawing.liesOn_edge hp)
    have hw : (Y.diagram.edge w).1 ∈ s' :=
      h.elim (fun h => (hM.side_mem w h).2) fun h => (hM.side_mem _ h).1
    obtain ⟨z, hz⟩ := hV'.exists_crossing_disc hd K.hole_discHole.2
      ((hM.crossingPoint_mem_iff _).2 hw)
    rw [(hV'.isFilling_disc hd).edge_eq_of_edgeInside Y.drawing
      (fun z => K.cut'.crossing ⟨K.discHole, z⟩) (hV'.crossingPoint_cut _) (y := z)
      (j' := (Y.diagram.edge w).2) (Prod.ext hz.symm rfl) hM.subset hin]
    rfl

include hcol hrest hM in
/-- The marks inside at the last time are those on the sides, one on each. -/
theorem marks_symm_eq_none_iff_sides :
    (∀ m, K.replacement.marks.symm m = none ↔
        ∃ z ∈ sides, K.replacement.marking'.MarkLiesOn m (.inl z)) ∧
      ∀ z ∈ sides, ∀ m l, K.replacement.marking'.MarkLiesOn m (.inl z) →
        K.replacement.marking'.MarkLiesOn l (.inl z) → m = l := by
  have hV' := K.isCutBy' hcol hrest
  have hd := K.hole_discHole.1
  have hpiece : ∀ z ∈ sides, ∃ y y', (K.tangle' K.discHole).edge (.inl y) = .inl y' ∧
      (K.cut'.crossing ⟨K.discHole, y.1⟩, y.2) = z := fun z hz => by
    obtain ⟨z₀, hz₀⟩ := hV'.exists_crossing_disc hd K.hole_discHole.2
      ((hM.crossingPoint_mem_iff _).2 (hM.side_mem z hz).1)
    have e₀ : (K.cut'.crossing ⟨K.discHole, z₀⟩, z.2) = z := Prod.ext hz₀ rfl
    obtain ⟨y', hy⟩ := Sum.isLeft_iff.1
      ((K.isLeft_edge_iff hcol hrest hM (z₀, z.2)).2 (.inl (e₀ ▸ hz)))
    exact ⟨(z₀, z.2), y', hy, e₀⟩
  have hf : (K.tangle' K.discHole).numFreeCircles = 0 := by
    have := (hV'.isFilling_disc hd).isEmpty_freeCircles hM.leaves'
    exact Nat.eq_zero_of_not_pos fun h => this.false ⟨0, h⟩
  refine ⟨fun m => (K.marks_symm_eq_none_iff_exists_innerEdge hf m).trans
    ⟨fun ⟨y, y', hy, hm⟩ => ?_, fun ⟨z, hz, hm⟩ => ?_⟩, fun z hz m l hm hl => ?_⟩
  · rcases (K.isLeft_edge_iff hcol hrest hM y).1 (by rw [hy]; rfl)
      with h | h
    · exact ⟨_, h, hm⟩
    · exact ⟨_, h, LinkMarking.MarkLiesOn.edge hm⟩
  · obtain ⟨y, y', hy, rfl⟩ := hpiece z hz
    exact ⟨y, y', hy, hm⟩
  · obtain ⟨y, y', hy, rfl⟩ := hpiece z hz
    exact K.markLiesOn_innerEdge_unique hy hm hl

include hcol hrest hM in
/-- A mark matched to a mark on a free circle of the first diagram is on the free circle where
that circle has its point, or on an edge at outer slots of the move, as is that point, and then
the point of no other circle is there. -/
theorem outer_of_markLiesOn_circle {i : Fin X.diagram.numFreeCircles}
    {m : K.replacement.marking.InternalMark} {m' : K.replacement.marking'.InternalMark}
    (hm : K.replacement.marking.MarkLiesOn m (.inr i)) (hmem : m' ∈ K.replacement.marks m) :
    (∃ g, f i = .inr g ∧ K.replacement.marking'.MarkLiesOn m' (.inr g)) ∨
      ∃ y z, f i = .inl y ∧ K.replacement.marking'.MarkLiesOn m' (.inl z) ∧
        (∀ w ∈ [y, Y.diagram.edge y, z, Y.diagram.edge z],
          w.1 ∈ s' ∧ w ∉ sides ∧ Y.diagram.edge w ∉ sides) ∧
        ∀ i' y', f i' = .inl y' → (y' = z ∨ y' = Y.diagram.edge z) → i' = i := by
  obtain ⟨g', hstat⟩ := hM.exists_components
  rcases K.exists_point_of_mem_marks hcol hrest hmem with ⟨hno, -⟩ | ⟨P, hP, hiff, hiff', hslot⟩
  · exact absurd hm (hno i)
  have hP₀ : (P 0, P 1) ∉ openRoundDisc c r₀ := fun h => hP (hM.subset h)
  have hcomp : ∀ i p p', X.drawing.LiesOn (.inr i) p → Y.drawing.LiesOn (f i) p' →
      X.link.shadow p.1 p.2 ∉ openRoundDisc c r₀ →
      X.link.curve p.1 p.2 = Y.link.curve p'.1 p'.2 →
      p'.1 = g' (X.drawing.freeCircle i).1 := fun i p p' hp hp' hpU hcurve => by
    obtain ⟨u, hu⟩ := (hstat (X.drawing.freeCircle i).1 (X.link.curve p.1 p.2) hpU).2
      ⟨p.2, by rw [show p.1 = (X.drawing.freeCircle i).1 from hp]⟩
    exact (Y.link.eq_imp _ _ _ _ (hu.trans hcurve)).1.symm
  have hnew : ∀ i w v, (Y.drawing.strand (w, v)).1 = g' (X.drawing.freeCircle i).1 →
      w ∈ s' := fun i w v hw => by_contra fun hns => by
    obtain ⟨x, rfl⟩ := hM.surj w hns
    obtain ⟨-, hcl, hpt⟩ := hM.agrees.1 x (Finset.notMem_empty _)
    have hsh := Y.drawing.shadow_strand (e x) v
    rw [hpt] at hsh
    obtain ⟨u, hu⟩ := (hstat _ (Y.link.curve (Y.drawing.strand (e x, v)).1
      (Y.drawing.strand (e x, v)).2) fun h => hcl (subset_closure (hsh ▸ h))).1
      ⟨_, by rw [hw]⟩
    obtain ⟨v', hv', -⟩ := X.drawing.exists_strand_of_shadow_eq (i := (X.drawing.freeCircle i).1)
      (s := u) (x := x) (by rw [Link.shadow, hu]; exact hsh)
    exact (X.drawing.freeCircle i).2 _ hv'
  have hup : ∀ w : Fin Y.diagram.numCrossings × Fin 4,
      LinkDiagram.isUpper w = decide (w.2 = 1 ∨ w.2 = 3) := fun w =>
    (by decide : ∀ s : Fin 4, (![false, true, false, true] : Fin 4 → Bool) s =
      decide (s = 1 ∨ s = 3)) w.2
  obtain ⟨p, p', hp, hp', hpU, hcurve⟩ := hM.agrees.2.2.2.1 i
  have hj := hcomp i p p' hp hp' hpU hcurve
  have hPj : P ∈ range (Y.link.curve (g' (X.drawing.freeCircle i).1)) :=
    (hstat _ P hP₀).2 ((hiff i).2 hm)
  rcases hfi : f i with y | g <;> rw [hfi] at hp'
  swap
  · refine .inl ⟨g, rfl, (hiff' g).1 ?_⟩
    show P ∈ range (Y.link.curve (Y.drawing.freeCircle g).1)
    rw [show (Y.drawing.freeCircle g).1 = g' (X.drawing.freeCircle i).1 from hp'.symm.trans hj]
    exact hPj
  have hyj : (Y.drawing.strand (y.1, LinkDiagram.isUpper y)).1 =
      g' (X.drawing.freeCircle i).1 := by rw [hup]; exact hp'.1.symm.trans hj
  have hyj' : (Y.drawing.strand ((Y.diagram.edge y).1, LinkDiagram.isUpper (Y.diagram.edge y))).1 =
      g' (X.drawing.freeCircle i).1 := by
    rw [hup]
    exact (Y.drawing.liesOn_edge hp').1.symm.trans hj
  -- the matched mark is on an edge
  rcases m' with ⟨x, k⟩ | q
  swap
  · exfalso
    obtain ⟨u, hu⟩ := (hiff' q.1).2 rfl
    obtain ⟨v, hv⟩ := hPj
    exact (Y.drawing.freeCircle q.1).2 _
      (hyj.trans (Y.link.eq_imp _ _ _ _ (hu.trans hv.symm)).1.symm)
  rcases hx : x.1 with z | o
  swap
  · exact o.elim0
  change Fin Y.diagram.numCrossings × Fin 4 at z
  have hz : K.replacement.marking'.MarkLiesOn (.inl ⟨x, k⟩) (.inl z) := .inl hx
  have hzj : ∀ w, w = z ∨ w = Y.diagram.edge z →
      (Y.drawing.strand (w.1, LinkDiagram.isUpper w)).1 =
        g' (X.drawing.freeCircle i).1 := by
    rintro w (rfl | rfl)
    exacts [hslot _ _ hz hPj, hslot _ _ (LinkMarking.MarkLiesOn.edge hz) hPj]
  have hzside : ∀ w, w = z ∨ w = Y.diagram.edge z → w ∉ sides := fun w hw h => by
    refine absurd ((PEquiv.mem_iff_mem _).2 hmem) ?_
    rw [((K.marks_symm_eq_none_iff_sides hcol hrest hM).1 _).2
      ⟨w, h, hw.elim (fun e => e ▸ hz) fun e => e ▸ LinkMarking.MarkLiesOn.edge hz⟩]
    exact Option.not_mem_none _
  have hpU' : Y.link.shadow p'.1 p'.2 ∉ openRoundDisc c r₀ := by
    rw [show Y.link.shadow p'.1 p'.2 = X.link.shadow p.1 p.2 from
      congrArg (fun w : EuclideanSpace ℝ (Fin 3) => (w 0, w 1)) hcurve.symm]
    exact hpU
  have hyside : y ∉ sides ∧ Y.diagram.edge y ∉ sides :=
    ⟨fun h => hpU' (hM.side _ h p' hp'), fun h => hpU' (hM.side _ h p' (Y.drawing.liesOn_edge hp'))⟩
  refine .inr ⟨y, z, rfl, hz, ?_, fun i' y' hy' hw => ?_⟩
  · refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2
      ⟨?_, List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩⟩⟩
    · exact ⟨hnew i _ _ hyj, hyside⟩
    · exact ⟨hnew i _ _ hyj', hyside.2, by rw [Y.diagram.edge_edge]; exact hyside.1⟩
    · exact ⟨hnew i _ _ (hzj _ (.inl rfl)), hzside _ (.inl rfl), hzside _ (.inr rfl)⟩
    · exact ⟨hnew i _ _ (hzj _ (.inr rfl)), hzside _ (.inr rfl),
        by rw [Y.diagram.edge_edge]; exact hzside _ (.inl rfl)⟩
  · obtain ⟨q, q', hq, hq', hqU, hqc⟩ := hM.agrees.2.2.2.1 i'
    have hq₁ := hcomp i' q q' hq hq' hqU hqc
    rw [hy'] at hq'
    have h := hzj y' hw
    rw [hup] at h
    exact X.drawing.freeCircle.injective
      (Subtype.ext (g'.injective (hq₁.symm.trans (hq'.1.trans h))))

include hcol hrest hM in
/-- With passing arcs matched, the replacement of the column is prescribed by the data of the
move. -/
theorem isPrescribed_passingReplacement
    {point : Fin X.diagram.numFreeCircles →
      (Fin Y.diagram.numCrossings × Fin 4) ⊕ Fin Y.diagram.numFreeCircles → Prop}
    (hpoint : ∀ i m m', K.replacement.marking.MarkLiesOn m (.inr i) →
      m' ∈ K.replacement.marks m → ∃ z, point i z ∧ K.replacement.marking'.MarkLiesOn m' z) :
    K.passingReplacement.IsPrescribed ∅ e point [] (sides.map .inl)
      (Nat.card {z : Fin Y.diagram.numCrossings × Fin 4 // z.1 ∈ s' ∧
        Y.diagram.isOutgoing z = false ∧ z ∉ sides ∧ Y.diagram.edge z ∉ sides}) 0 := by
  have hV := K.isCutBy
  have hV' := K.isCutBy' hcol hrest
  have hd := K.hole_discHole.1
  have hout : ∀ z : Fin (K.tangle' K.discHole).numCrossings × Fin 4,
      isSource (K.tangle' K.discHole) (.inl z) =
        Y.diagram.isOutgoing (K.cut'.crossing ⟨K.discHole, z.1⟩, z.2) := fun z =>
    congrArg (fun p => (![false, p, true, !p] : Fin 4 → Bool) z.2)
      (K.cut'.isPositive_eq K.discHole z.1).symm
  have : IsEmpty (Fin (K.tangle K.discHole).numCrossings) := ⟨fun x =>
    hM.crossingPoint_notMem _ (hV.crossingPoint_disc hd x)⟩
  have hf : (K.tangle K.discHole).numFreeCircles = 0 := by
    have := (hV.isFilling_disc hd).isEmpty_freeCircles hM.leaves
    exact Nat.eq_zero_of_not_pos fun h => this.false ⟨0, h⟩
  have hf' : (K.tangle' K.discHole).numFreeCircles = 0 := by
    have := (hV'.isFilling_disc hd).isEmpty_freeCircles hM.leaves'
    exact Nat.eq_zero_of_not_pos fun h => this.false ⟨0, h⟩
  obtain ⟨hmarks, huniq⟩ :=
    K.marks_symm_eq_none_iff_sides hcol hrest hM
  refine ⟨fun x x' => ?_, fun i m m' hm hmem => ?_,
    K.hasDistinctBoundary_replacementWith _ _ _ _ MarkingMatching.hasDistinctBoundary_sameArcs.1,
    K.hasDistinctBoundary_symm_replacementWith _ _ _ _
      MarkingMatching.hasDistinctBoundary_sameArcs.2,
    fun m => ?_, fun m => ?_, fun z hz => absurd hz List.not_mem_nil, ?_, ?_, ?_⟩
  · rw [K.crossings_passingReplacement]
    exact (K.mem_crossings_replacement_iff hcol hrest
      (fun x _ => (hM.agrees.1 x (Finset.notMem_empty _)).2.2) x x').trans
        (and_congr_left' (iff_of_true (hM.crossingPoint_notMem x)
          (Finset.notMem_empty x)))
  · exact hpoint i m m' hm (K.marks_passingReplacement ▸ hmem)
  · rw [K.marks_passingReplacement]
    refine iff_of_false (fun hm => ?_) fun ⟨z, hz, _⟩ => List.not_mem_nil hz
    obtain ⟨⟨⟨x, hx⟩, j⟩ | ⟨g, -⟩, -⟩ := (K.innerTangle.marks_eq_none_iff _).1 hm
    · rcases x with x | o
      · exact isEmptyElim (α := Fin (K.tangle K.discHole).numCrossings) x.1
      · exact absurd j.pos (by simp [Marking.minimal, Marking.onInnerEdges])
    · exact (Fin.cast hf g).elim0
  · rw [K.marks_passingReplacement]
    refine (hmarks m).trans ⟨fun ⟨z, hz, hm⟩ => ⟨_, List.mem_map_of_mem hz, hm⟩,
      fun ⟨_, hz, hm⟩ => ?_⟩
    obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hz
    exact ⟨z, hz', hm⟩
  · intro z hz
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
    exact huniq z' hz'
  all_goals
    have hcount := MarkingMatching.natCard_unmatched_sameArcs_of_isErasure hf hf'
      (K.isInward_tangle_eq K.discHole)
      ((hV.isFilling_disc hd).isErasure_of_runsThrough (hV'.isFilling_disc hd) hM.leaves
        hM.leaves' hM.runsThrough fun x => isEmptyElim x)
  · refine ((K.natCard_unmatched_replacementWith _ _ _ _ _).1.trans hcount.1).trans
      (Nat.card_congr (Equiv.ofBijective
        (fun z => ⟨(K.cut'.crossing ⟨K.discHole, z.1.1⟩, z.1.2), ?_, ?_, ?_⟩)
        ⟨fun z z' h => ?_, fun ⟨w, hw, hwout, hns, hns'⟩ => ?_⟩))
    · exact (hM.crossingPoint_mem_iff _).1
        (hV'.crossingPoint_disc hd _)
    · exact (hout z.1).symm.trans z.2.1
    · refine not_or.1 (mt (K.isLeft_edge_iff hcol hrest hM z.1).2 ?_)
      obtain ⟨o, ho⟩ := Sum.isRight_iff.1 z.2.2
      rw [ho]
      exact Bool.false_ne_true
    · have h' := congrArg Subtype.val h
      exact Subtype.ext (Prod.ext (eq_of_heq (Sigma.mk.inj_iff.1
        (K.cut'.crossing.injective (congrArg Prod.fst h'))).2) (congrArg Prod.snd h' :))
    · obtain ⟨z, hz⟩ := hV'.exists_crossing_disc hd K.hole_discHole.2
        ((hM.crossingPoint_mem_iff _).2 hw)
      have hw' : (K.cut'.crossing ⟨K.discHole, z⟩, w.2) = w := Prod.ext hz rfl
      refine ⟨⟨(z, w.2), ?_, ?_⟩, Subtype.ext hw'⟩
      · exact (hout (z, w.2)).trans ((congrArg Y.diagram.isOutgoing hw').trans hwout)
      · by_contra h
        rcases (K.isLeft_edge_iff hcol hrest hM (z, w.2)).1
          (Sum.not_isRight.1 h) with h | h <;> erw [hw'] at h
        exacts [hns h, hns' h]
  · exact (K.natCard_unmatched_replacementWith _ _ _ _ _).2.trans hcount.2

end Adds

end ColumnCut

end LinkCobordism

end Canon

end
