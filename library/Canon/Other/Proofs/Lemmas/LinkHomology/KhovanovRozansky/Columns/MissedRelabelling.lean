import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.MissedDisc
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.Diagram

/-!
# The replacement of a column over a missed disc is made by a relabelling

Outside the disc of a column the crossings and the closed curves of the two diagrams correspond as
the motion carries them. So if the disc is missed, the replacement of the column is made by every
relabelling that follows the motion.

## Main results

* `FilledMarking.mem_loop_of_circle`: the hole points with marks on a free circle are on its loop;
* `LinkCobordism.ColumnCut.isMadeBy_relabel_of_missed`.
-/

noncomputable section

open Set

namespace Canon

namespace LinkHomology.KhovanovRozansky

open BarNatan CutMarking

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : ArcCode k l}
  {T : ∀ i, VirtualTangleDiagram (k i)} {D : VirtualTangleDiagram l}
  {c : Cut A T D} {hdir : A.IsDirected (fun i => (T i).isInward) D.isInward}
  {ν : ∀ i, Marking (T i)} (F : FilledMarking c hdir ν)

/-- A point at a hole with its mark on a free circle is on the loop of that circle. -/
lemma FilledMarking.mem_loop_of_circle {y : Σ i, Fin (k i)}
    {p : Σ f, Fin (F.marking.circleMarks f)} (h : F.mark (.inl y) = .inr p) :
    ∃ S, c.circle (.inr S) = p.1 ∧ (Sum.inr (Sum.inl y) : PiecePlace T l) ∈ S.1 := by
  have hl := F.lineOf_eq _ _ h
  rcases hr : c.circle.symm p.1 with r | S
  · rw [hr] at hl
    exact absurd hl Sum.inl_ne_inr
  · rw [hr] at hl
    refine ⟨S, by rw [← hr, Equiv.apply_symm_apply], ?_⟩
    exact (A.mem_loop_iff (fun i => (T i).edge_edge) S.2 S.point_mem).2
      (.symm _ _ (Quotient.exact (Sum.inl_injective hl)))

/-- The name of a closed arc has its mark on the free circle of that arc, if on any. -/
lemma FilledMarking.circle_of_closedArc {a : Fin A.numFreeCircles}
    {p : Σ f, Fin (F.marking.circleMarks f)} (h : F.mark (.inr (.inl a)) = .inr p) :
    c.circle (.inl (.inl a)) = p.1 := by
  have hl := F.lineOf_eq _ _ h
  rcases hr : c.circle.symm p.1 with r | S
  · rw [hr] at hl
    rw [show Sum.inl a = r from Sum.inr_injective hl, ← hr, Equiv.apply_symm_apply]
  · rw [hr] at hl
    exact absurd hl Sum.inr_ne_inl

/-- A mark of a piece on an edge between two crossings is on no free circle. -/
lemma FilledMarking.piece_edge_ne_circle {i : Fin d} {x : DiagramEdge (T i)}
    {j : Fin ((ν i).edgeMarks x)} (hx : x.1.isLeft = true)
    (p : Σ f, Fin (F.marking.circleMarks f)) :
    F.mark (.inr (.inr ⟨i, .inl ⟨x, j⟩⟩)) ≠ .inr p := fun h => by
  have hl := F.lineOf_eq _ _ h
  obtain ⟨y, hy⟩ := Sum.isLeft_iff.1 hx
  rcases hr : c.circle.symm p.1 with r | S
  · rw [hr] at hl
    exact Sum.inl_ne_inr hl
  · rw [hr] at hl
    have hmem : (Sum.inl ⟨i, x.1⟩ : PiecePlace T l) ∈ S.1 :=
      (A.mem_loop_iff (fun i => (T i).edge_edge) S.2 S.point_mem).2
        (.symm _ _ (Quotient.exact (Sum.inl_injective hl)))
    have hS := S.2
    simp only [ArcCode.loops, Finset.mem_filter] at hS
    rw [hy] at hmem
    exact hS.2 (.inl ⟨i, y⟩) hmem

end LinkHomology.KhovanovRozansky

namespace Link

variable {L : Link} {P : ℝ × ℝ} {k : ℕ} {e : Fin k → PictureEnd} {T : VirtualTangleDiagram k}
  {point : Fin T.numCrossings → ℝ × ℝ} {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
  {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- The filling of a crossing hole has its crossing there and no closed curve. -/
lemma IsFilling.point_eq_of_crossing (h : L.IsFilling (.crossing P) e T point ends circle) :
    (∀ x, point x = P) ∧ T.numFreeCircles = 0 := by
  rcases h.refines with ⟨c, r, hH, -⟩ | ⟨hk, h0⟩
  · simp at hH
  · exact ⟨fun x => PictureHole.crossing.inj (hk.hole_eq x), h0⟩

end Link

namespace LinkCobordism.ColumnCut

open LinkHomology.KhovanovRozansky

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b : ℝ}
  {X Y : DrawnDiagram} (K : T.ColumnCut centre radius a b X.drawing Y.drawing)

/-- Over a missed disc the replacement is made by a relabelling that follows the motion. -/
theorem isMadeBy_relabel_of_missed (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (hout : ∀ p ∈ T.carrier, p.2 ∈ ({a, b} : Set ℝ) → shadowPoint p ∉ roundDisc centre radius)
    (M : X.diagram.Relabelling Y.diagram)
    (hcross : ∀ x, Y.drawing.crossingPoint (M.crossing x) =
      K.motion.planeMap (X.drawing.crossingPoint x))
    (hcirc : ∀ z, Y.drawing.circleSet (M.circle z) =
      K.motion.spaceMap '' X.drawing.circleSet z) :
    K.replacement.IsMadeBy (.relabel M) := by
  have hT := K.isTotal_replacement_of_missed hX hY hout
  have hfill := K.isFilling (Fin.castAdd K.numOutside 0)
  simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, Fin.append_left] at hfill
  obtain ⟨hempty, hfree⟩ := isEmpty_crossings_of_missed hX
    (fun p hp hpt => hout p hp (Or.inl hpt)) hfill
  have hout' : ∀ x, X.link.IsFilling (.crossing (K.outside x)) (K.hole (Fin.natAdd 1 x))
      (K.tangle (Fin.natAdd 1 x)) (K.point _) (K.ends _) (K.innerCircle _) := fun x => by
    have h := K.isFilling (Fin.natAdd 1 x)
    simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, Fin.append_right] at h
    exact h
  have hout'' : ∀ x, Y.link.IsFilling (.crossing (K.motion.planeMap (K.outside x)))
      (fun j => Prod.map K.motion.spaceMap id (K.hole (Fin.natAdd 1 x) j))
      (K.tangle' (Fin.natAdd 1 x)) (K.point' _) (K.ends' _) (K.innerCircle' _) := fun x => by
    have h := K.isFilling' (Fin.natAdd 1 x)
    simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, Fin.append_right, PictureHole.map] at h
    exact h
  refine hT.isMadeBy (hT.follows (fun c => ?_) fun f j => ?_)
  · obtain ⟨⟨i, x⟩, rfl⟩ := K.cut.crossing.surjective c
    have hm := hT.mem_crossings.2 (rfl : LinkMarking.crossingEquiv hT.relabelling
      (K.cut.crossing ⟨i, x⟩) = _)
    change congrPEquiv K.cut.crossing K.cut'.crossing (sigmaPEquiv _) (K.cut.crossing ⟨i, x⟩) =
      some _ at hm
    rw [congrPEquiv_apply] at hm
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.1 hm
    obtain ⟨x', -, rfl⟩ := Option.map_eq_some_iff.1 hp
    refine he.symm.trans (Y.drawing.crossingPoint_injective ?_)
    refine ((K.crossingPoint_cut' _ _).trans ?_).trans
      ((hcross _).trans (congrArg K.motion.planeMap (K.crossingPoint_cut i x))).symm
    induction i using Fin.addCases with
    | left z =>
      obtain rfl : z = 0 := Subsingleton.elim _ _
      exact isEmptyElim x
    | right y =>
      rw [(hout' y).point_eq_of_crossing.1, (hout'' y).point_eq_of_crossing.1]
  · obtain ⟨p, hp⟩ := hT.exists_mark_eq_circle f j
    suffices hpf : p.1 = M.circle f by
      obtain ⟨g, i⟩ := p
      obtain rfl : g = M.circle f := hpf
      exact ⟨i, hp⟩
    have hm := hT.mem_marks.2 hp
    let F := K.filling (Marking.minimal _) fun _ => Nat.one_pos
    let F' := K.filling' (Marking.minimal _) fun _ => Nat.one_pos
    obtain ⟨n, hn⟩ := F.mark.surjective (.inr ⟨f, j⟩)
    have hm' : congrPEquiv F.mark F'.mark (FilledMarking.namesPEquiv
        (K.pieceMatchings (Marking.minimal _) (Marking.minimal _) ⊥)) (F.mark n) =
            some (.inr p) := by
      rw [hn]
      exact hm
    rw [congrPEquiv_apply, Option.map_eq_some_iff] at hm'
    obtain ⟨n', hnn, hn'⟩ := hm'
    refine Y.drawing.circleSet_injective ?_
    rcases n with y | c | ⟨i, m⟩
    · obtain rfl : Sum.inl y = n' := Option.some.inj hnn
      obtain ⟨S, hS, hy⟩ := F.mem_loop_of_circle hn
      obtain ⟨S', hS', hy'⟩ := F'.mem_loop_of_circle hn'
      have hset : X.drawing.circleSet f = X.link.filledCircle K.ends K.hole (fun o => o.elim0)
          K.circle K.innerCircle (.inr (.inr S)) :=
        (congrArg X.drawing.circleSet hS.symm).trans (K.circleSet_cut _)
      have hset' : Y.drawing.circleSet p.1 = Y.link.filledCircle K.ends'
          (fun i j => Prod.map K.motion.spaceMap id (K.hole i j)) (fun o => o.elim0)
          (fun j => K.motion.spaceMap '' K.circle j) K.innerCircle' (.inr (.inr S')) :=
        (congrArg Y.drawing.circleSet hS'.symm).trans (K.circleSet_cut' _)
      obtain ⟨i, s, hs⟩ := K.isPiece.exists_curve_eq (.inl y)
      obtain ⟨i', s', hs'⟩ := K.isPiece'.exists_curve_eq (.inl y)
      have hpt : X.link.curve i s ∈ X.drawing.circleSet f := by
        rw [hset]
        exact (Link.mem_loopCircle_iff _).2 ⟨i, ⟨s, rfl⟩, .inr (.inl y), by
          simpa [ArcCode.loopsEquiv, ArcCode.placeMap, Finset.mem_map_equiv] using hy, ⟨s, hs⟩⟩
      have hpt' : Y.link.curve i' s' ∈ Y.drawing.circleSet p.1 := by
        rw [hset']
        exact (Link.mem_loopCircle_iff _).2 ⟨i', ⟨s', rfl⟩, .inr (.inl y), by
          simpa [ArcCode.loopsEquiv, ArcCode.placeMap, Finset.mem_map_equiv] using hy', ⟨s', hs'⟩⟩
      have hmove : K.motion.spaceMap (X.link.curve i s) = Y.link.curve i' s' :=
        (congrArg K.motion.spaceMap hs).trans hs'.symm
      obtain ⟨t, ht⟩ := hpt'
      obtain ⟨u, hu⟩ := ((hcirc f).superset (mem_image_of_mem _ hpt) : _ ∈ _)
      exact congrArg (fun i => range (Y.link.curve i))
        (Y.link.eq_imp _ _ _ _ (ht.trans (hmove.symm.trans hu.symm))).1
    · obtain rfl : Sum.inr (Sum.inl c) = n' := Option.some.inj hnn
      refine ((congrArg Y.drawing.circleSet (F'.circle_of_closedArc hn').symm).trans
        (K.circleSet_cut' _)).trans ?_
      refine Eq.trans ?_ ((hcirc f).trans (congrArg (K.motion.spaceMap '' ·)
        ((congrArg X.drawing.circleSet (F.circle_of_closedArc hn).symm).trans
          (K.circleSet_cut _)))).symm
      rfl
    · exfalso
      rcases m with ⟨x, q⟩ | ⟨g, q⟩
      · refine F.piece_edge_ne_circle ?_ _ hn
        have hq := q.pos
        induction i using Fin.addCases with
        | left z =>
          obtain rfl : z = 0 := Subsingleton.elim _ _
          rcases hx : x.1 with y | o
          · exact isEmptyElim y.1
          · simp [pieceMarkings, Marking.minimal, Marking.onInnerEdges, hx] at hq
        | right z =>
          rcases hx : x.1 with y | o
          · rfl
          · simp [pieceMarkings, Marking.minimal, Marking.onInnerEdges, hx] at hq
      · induction i using Fin.addCases with
        | left z =>
          obtain rfl : z = 0 := Subsingleton.elim _ _
          exact (Fin.cast hfree g).elim0
        | right z => exact (Fin.cast (hout' z).point_eq_of_crossing.2 g).elim0

end LinkCobordism.ColumnCut

end Canon
