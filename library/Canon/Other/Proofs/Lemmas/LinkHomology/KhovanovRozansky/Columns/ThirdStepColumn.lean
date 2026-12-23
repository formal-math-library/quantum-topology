import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.AddingMoves
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.SwappedCut
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.ThirdSlide
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.Slides

/-!
# The column of a third move

Over the column of a third move, in either configuration and either direction, the replacement
of the column with passing arcs matched is made by the move: the sides of the triangle are the
edges between crossings over the disc, every other arc there passes, and the matched marks follow
the slide.

## Main results

* `LinkCobordism.ColumnCut.isMadeBy_move_three`, `LinkCobordism.ColumnCut.isMadeBy_unmove_three`;
* `LinkCobordism.ColumnCut.isMadeBy_move_mirrorThree`,
  `LinkCobordism.ColumnCut.isMadeBy_unmove_mirrorThree`.
-/

noncomputable section

open Set Sum

namespace Canon

open LinkHomology LinkHomology.KhovanovRozansky

namespace LinkCobordism.ColumnCut

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r₀ r a b : ℝ} {X Y : DrawnDiagram}
  (K : T.ColumnCut c r a b X.drawing Y.drawing) (hcol : T.IsColumn c r a b)
  (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
    ((z, t) ∈ T.carrier ↔ z ∈ X.link.image))
  (hP : IsColumnPair X.drawing Y.drawing c r₀ r)

include hcol hrest hP in
/-- Where the pieces over the disc differ by a slide of the given sides, the replacement with
passing arcs matched is prescribed by them, and its marks follow the slide. -/
theorem isPrescribed_passingReplacement_of_slide
    {f : Fin X.diagram.numCrossings × Fin 4 → Fin Y.diagram.numCrossings × Fin 4}
    (hslide : ∃ G, K.IsDiscSlide f G) {S : Finset (Fin X.diagram.numCrossings)}
    {S' : Finset (Fin Y.diagram.numCrossings)}
    {e : Fin X.diagram.numCrossings → Fin Y.diagram.numCrossings}
    {eFree : Fin X.diagram.numFreeCircles → Fin Y.diagram.numFreeCircles}
    (hagree : X.drawing.AgreesOutside Y.drawing (openRoundDisc c r₀) S S' e
      fun i => inr (eFree i))
    (hf : ∀ v, v ∉ S → ∀ q, f (v, q) = (e v, q))
    {sides : List (Fin X.diagram.numCrossings × Fin 4)}
    (hside : ∀ z ∈ sides, X.drawing.EdgeInside z (openRoundDisc c r₀))
    (hmem : ∀ z, IsSideEnd sides z → z.1 ∈ S)
    (hlast : ∀ z, X.drawing.crossingPoint z.1 ∈ openRoundDisc c r₀ →
      X.drawing.EdgeInside z (closure (openRoundDisc c r₀)) →
        z ∈ sides ∨ X.diagram.edge z ∈ sides)
    (hlast' : ∀ z, Y.drawing.crossingPoint z.1 ∈ openRoundDisc c r₀ →
      Y.drawing.EdgeInside z (closure (openRoundDisc c r₀)) →
        z ∈ sides.map f ∨ Y.diagram.edge z ∈ sides.map f) :
    K.passingReplacement.IsPrescribed S e (fun i z => z = inr (eFree i)) (sides.map inl)
        ((sides.map f).map inl) 0 0 ∧
      ∀ x m m' l, m' ∈ K.passingReplacement.marks m →
        K.passingReplacement.marking.slotVariable x = MvPolynomial.X m →
        K.passingReplacement.marking'.slotVariable (f x) = MvPolynomial.X l → m' = l := by
  obtain ⟨G, hG⟩ := hslide
  have hV := K.isCutBy
  have hV' := K.isCutBy' hcol hrest
  have hd := K.hole_discHole.1
  have hout : ∀ v, X.drawing.crossingPoint v ∉ openRoundDisc c r ↔ v ∉ S := fun v =>
    ⟨fun h hv => h (hP.subset (hagree.2.1 v hv)),
      fun hv h => (hagree.1 v hv).2.1 (subset_closure (hP.crossing v h))⟩
  have he : ∀ v, X.drawing.crossingPoint v ∉ openRoundDisc c r →
      Y.drawing.crossingPoint (e v) = X.drawing.crossingPoint v := fun v h =>
    (hagree.1 v ((hout v).1 h)).2.2
  have hf0 := hG.numFreeCircles_eq
  have hf0' := hG.numFreeCircles_eq'
  -- the sides are the edges between crossings over the disc
  have hpiece : ∀ z ∈ sides, ∃ y y', (K.tangle K.discHole).edge (inl y) = inl y' ∧
      (K.cut.crossing ⟨K.discHole, y.1⟩, y.2) = z := fun z hz => by
    obtain ⟨z₀, hz₀⟩ := hV.exists_crossing_disc hd K.hole_discHole.2
      (hP.subset (hagree.2.1 _ (hmem z (.inl hz))))
    obtain ⟨z₁, hz₁⟩ := hV.exists_crossing_disc hd K.hole_discHole.2
      (hP.subset (hagree.2.1 _ (hmem (X.diagram.edge z) (.inr (by rwa [X.diagram.edge_edge])))))
    refine ⟨(z₀, z.2), (z₁, (X.diagram.edge z).2), ?_, Prod.ext hz₀ rfl⟩
    have ez : ((K.cut.crossing ⟨K.discHole, z₀⟩, z.2) : Fin X.diagram.numCrossings × Fin 4) = z :=
      Prod.ext hz₀ rfl
    refine (hV.isFilling_disc hd).edge_eq_of_edgeInside X.drawing
      (fun z => K.cut.crossing ⟨K.discHole, z⟩) (hV.crossingPoint_cut _) ?_ hP.subset ?_
    · exact (congrArg X.diagram.edge ez).trans (Prod.ext hz₁.symm rfl)
    · rw [ez]; exact hside z hz
  have hpiece' : ∀ z ∈ sides.map f, ∃ y y', (K.tangle' K.discHole).edge (inl y) = inl y' ∧
      (K.cut'.crossing ⟨K.discHole, y.1⟩, y.2) = z := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    obtain ⟨y, y₁, hy, rfl⟩ := hpiece w hw
    obtain ⟨y', hy', hyf⟩ := hG.map_slot y
    obtain ⟨y₁', hy₁, -⟩ := hG.map_slot y₁
    exact ⟨y', y₁', by rw [← hy', ← hG.map_edge, hy, hy₁], hyf.symm⟩
  have hmarks : ∀ m, K.replacement.marks m = none ↔
      ∃ z ∈ sides.map inl, K.replacement.marking.MarkLiesOn m z := fun m => by
    refine (K.marks_eq_none_iff_exists_innerEdge hf0 m).trans ⟨?_, ?_⟩
    · rintro ⟨y, y', hy, hm⟩
      rcases hlast (K.cut.crossing ⟨K.discHole, y.1⟩, y.2)
        (hP.crossing _ (hV.crossingPoint_disc hd y.1))
        (hP.edgeInside _ (hV.edgeInside_of_innerEdge hd hy)) with h | h
      · exact ⟨inl (K.cut.crossing ⟨K.discHole, y.1⟩, y.2), List.mem_map.2 ⟨_, h, rfl⟩, hm⟩
      · exact ⟨inl (X.diagram.edge (K.cut.crossing ⟨K.discHole, y.1⟩, y.2)),
          List.mem_map.2 ⟨_, h, rfl⟩,
          LinkMarking.MarkLiesOn.edge (μ := K.replacement.marking) hm⟩
    · rintro ⟨z, hz, hm⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      obtain ⟨y, y', hy, rfl⟩ := hpiece w hw
      exact ⟨y, y', hy, hm⟩
  have hmarks' : ∀ m, K.replacement.marks.symm m = none ↔
      ∃ z ∈ (sides.map f).map inl, K.replacement.marking'.MarkLiesOn m z := fun m => by
    refine (K.marks_symm_eq_none_iff_exists_innerEdge hf0' m).trans ⟨?_, ?_⟩
    · rintro ⟨y, y', hy, hm⟩
      rcases hlast' (K.cut'.crossing ⟨K.discHole, y.1⟩, y.2)
        (hP.crossing' _ (hV'.crossingPoint_disc hd y.1))
        (hP.edgeInside' _ (hV'.edgeInside_of_innerEdge hd hy)) with h | h
      · exact ⟨inl (K.cut'.crossing ⟨K.discHole, y.1⟩, y.2), List.mem_map.2 ⟨_, h, rfl⟩, hm⟩
      · exact ⟨inl (Y.diagram.edge (K.cut'.crossing ⟨K.discHole, y.1⟩, y.2)),
          List.mem_map.2 ⟨_, h, rfl⟩,
          LinkMarking.MarkLiesOn.edge (μ := K.replacement.marking') hm⟩
    · rintro ⟨z, hz, hm⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      obtain ⟨y, y', hy, rfl⟩ := hpiece' w hw
      exact ⟨y, y', hy, hm⟩
  have hpass : ∀ o q, (K.tangle K.discHole).edge (inr o) = inr q ↔
      (K.tangle' K.discHole).edge (inr o) = inr q := fun o q => by
    conv_rhs => rw [← hG.map_end o, ← hG.map_edge, ← hG.map_end q]
    exact G.injective.eq_iff.symm
  refine ⟨⟨fun v v' => ?_, fun i m m' hm hmem' => ?_,
    K.hasDistinctBoundary_replacementWith _ _ _ _ MarkingMatching.hasDistinctBoundary_sameArcs.1,
    K.hasDistinctBoundary_symm_replacementWith _ _ _ _
      MarkingMatching.hasDistinctBoundary_sameArcs.2,
    fun m => K.marks_passingReplacement ▸ hmarks m,
    fun m => K.marks_passingReplacement ▸ hmarks' m, ?_, ?_, ?_, ?_⟩,
    fun x m m' l hm hx hl => hG.follows hcol hrest he
      (fun x hx => hf x.1 ((hout x.1).1 hx) x.2) x (K.marks_passingReplacement ▸ hm) hx hl⟩
  · rw [K.crossings_passingReplacement]
    exact (K.mem_crossings_replacement_iff hcol hrest he v v').trans (and_congr_left' (hout v))
  · refine ⟨_, rfl, ?_⟩
    obtain ⟨g, hstat⟩ := hP.exists_components
    rcases K.exists_point_of_mem_marks hcol hrest (K.marks_passingReplacement ▸ hmem') with
      ⟨hno, -⟩ | ⟨P, hPd, hiff, hiff', -⟩
    · exact absurd hm (hno i)
    refine (hiff' _).1 ?_
    obtain ⟨p, p', hp, hp', hpU, hcurve⟩ := hagree.2.2.2.1 i
    obtain ⟨u, hu⟩ := (hstat (X.drawing.freeCircle i).1 (X.link.curve p.1 p.2) hpU).2
      ⟨p.2, by rw [show p.1 = (X.drawing.freeCircle i).1 from hp]⟩
    show P ∈ range (Y.link.curve (Y.drawing.freeCircle (eFree i)).1)
    rw [show (Y.drawing.freeCircle (eFree i)).1 = g (X.drawing.freeCircle i).1 from
      (show p'.1 = (Y.drawing.freeCircle (eFree i)).1 from hp').symm.trans
        (Y.link.eq_imp _ _ _ _ (hu.trans hcurve)).1.symm]
    exact (hstat _ P fun h => hPd (hP.subset h)).2 ((hiff i).2 hm)
  · intro z hz m l hm hl
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    obtain ⟨y, y', hy, rfl⟩ := hpiece w hw
    exact (K.filling (Marking.minimal _) fun _ => Nat.one_pos).eq_of_markLiesOn_innerEdge hy
      (fun _ => rfl) hm hl
  · intro z hz m l hm hl
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    obtain ⟨y, y', hy, rfl⟩ := hpiece' w hw
    exact K.markLiesOn_innerEdge_unique hy hm hl
  · refine (K.natCard_unmatched_replacementWith _ _ _ _ _).1.trans ?_
    rw [MarkingMatching.natCard_unmatched_sameArcs hf0 hf0' (K.isInward_tangle_eq K.discHole),
      Nat.card_eq_zero]
    refine .inl ⟨fun ⟨o, _, ho, hne⟩ => hne ?_⟩
    obtain ⟨q, hq⟩ := Sum.isRight_iff.1 ho
    rw [hq, (hpass o q).1 hq]; rfl
  · refine (K.natCard_unmatched_replacementWith _ _ _ _ _).2.trans ?_
    rw [Nat.card_congr (Equiv.subtypeEquivRight MarkingMatching.sameArcs_arcs_symm_eq_none_iff),
      MarkingMatching.natCard_unmatched_sameArcs hf0' hf0
        (K.isInward_tangle_eq K.discHole).symm, Nat.card_eq_zero]
    refine .inl ⟨fun ⟨o, _, ho, hne⟩ => hne ?_⟩
    obtain ⟨q, hq⟩ := Sum.isRight_iff.1 ho
    rw [hq, (hpass o q).2 hq]; rfl

include hcol hrest hP in
/-- Over a resting column with the drawings of a third move the replacement with passing arcs
matched is made by it. -/
theorem isMove_three {M : ReidemeisterThreeData X.diagram Y.diagram}
    (hm : (ReidemeisterMove.three M).IsDrawnOver X.drawing Y.drawing (openRoundDisc c r₀)) :
    K.passingReplacement.IsMove (.three M) :=
  K.isPrescribed_passingReplacement_of_slide hcol hrest hP (K.exists_slide_three hcol hrest hP hm)
    hm.1 (fun v hv q => (slideEquiv_apply M (v, q)).symm.trans (slideEquiv_apply_of_not_mem M hv q))
    hm.2.1 (fun _ h => fst_mem_of_side M h) hm.2.2.2.1 hm.2.2.2.2

include hcol hrest hP in
/-- Over a resting column with the drawings of a third move in the second configuration the
replacement with passing arcs matched is made by it. -/
theorem isMove_mirrorThree {M : ReidemeisterThreeData X.diagram.mirror Y.diagram.mirror}
    (hm : (ReidemeisterMove.mirrorThree M).IsDrawnOver X.drawing Y.drawing (openRoundDisc c r₀)) :
    K.passingReplacement.IsMove (.mirrorThree M) := by
  let ρ : Fin X.diagram.numCrossings × Fin 4 ≃ Fin X.diagram.numCrossings × Fin 4 :=
    X.diagram.rotateSlots (mirrorShift X.diagram)
  let ρ' : Fin Y.diagram.numCrossings × Fin 4 ≃ Fin Y.diagram.numCrossings × Fin 4 :=
    Y.diagram.rotateSlots (mirrorShift Y.diagram)
  let f : Fin X.diagram.numCrossings × Fin 4 → Fin Y.diagram.numCrossings × Fin 4 := fun x =>
    ρ' (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u (ρ.symm x))
  let raw : List (Fin X.diagram.numCrossings × Fin 4) :=
    [(M.crossingA, M.s), (M.crossingB, M.t + cornerTurn M.s),
      (M.crossingC, M.u + cornerTurn M.s)]
  have hold : (ReidemeisterMove.mirrorThree M).oldSides = raw.map ρ := rfl
  have hnew : ((ReidemeisterMove.mirrorThree M).oldSides).map f =
      (ReidemeisterMove.mirrorThree M).newSides := by
    rw [hold, List.map_map]
    exact List.map_congr_left fun x _ => congrArg
      (fun z => ρ' (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u z)) (ρ.symm_apply_apply x)
  have hkeep : ∀ v, v ∉ ({(M.crossingA : Fin X.diagram.numCrossings), M.crossingB, M.crossingC} :
      Finset (Fin X.diagram.numCrossings)) → ∀ q, f (v, q) = (M.samePlace v, q) := fun v hv q => by
    show ρ' (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u
      (v, q - mirrorShift X.diagram v)) = _
    have hs : slidSlot M.numCrossings_eq M.three_le M.s M.t M.u
        ((v, q - mirrorShift X.diagram v) : Fin X.diagram.mirror.numCrossings × Fin 4) =
          (M.samePlace v, q - mirrorShift X.diagram v) :=
      (slideEquiv_apply (D := X.diagram.mirror) (D' := Y.diagram.mirror) M _).symm.trans
        (slideEquiv_apply_of_not_mem (D := X.diagram.mirror) (D' := Y.diagram.mirror) M hv _)
    refine (congrArg ρ' hs).trans ?_
    refine Prod.ext rfl ?_
    show q - (if X.diagram.isPositive v then 3 else 1) +
      (if Y.diagram.isPositive (M.samePlace v) then 3 else 1 : Fin 4) = q
    rw [Bool.not_inj (isPositive_samePlace (D := X.diagram.mirror) (D' := Y.diagram.mirror) M hv)]
    exact sub_add_cancel _ _
  have hmem : ∀ z, IsSideEnd (ReidemeisterMove.mirrorThree M).oldSides z →
      z.1 ∈ ({(M.crossingA : Fin X.diagram.numCrossings), M.crossingB, M.crossingC} :
        Finset (Fin X.diagram.numCrossings)) := fun z hz => by
    have hz' : IsSideEnd (D := X.diagram.mirror) raw (ρ.symm z) := by
      rw [hold] at hz
      rcases hz with h | h <;> obtain ⟨w, hw, e⟩ := List.mem_map.1 h
      · exact .inl (by rw [← e, ρ.symm_apply_apply]; exact hw)
      · refine .inr ?_
        show ρ.symm (X.diagram.edge (ρ (ρ.symm z))) ∈ raw
        rw [ρ.apply_symm_apply, ← e, ρ.symm_apply_apply]
        exact hw
    exact fst_mem_of_side (D := X.diagram.mirror) (D' := Y.diagram.mirror) M (y := ρ.symm z) hz'
  obtain ⟨hp, hfol⟩ := K.isPrescribed_passingReplacement_of_slide hcol hrest hP (f := f)
    (K.exists_slide_mirrorThree hcol hrest hP hm) hm.1 hkeep hm.2.1 hmem hm.2.2.2.1
    (by rw [hnew]; exact hm.2.2.2.2)
  rw [hnew] at hp
  exact ⟨hp, fun x m m' l h hx hl => hfol (ρ x) m m' l h hx
    ((congrArg (fun z => K.passingReplacement.marking'.slotVariable
      (ρ' (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u z))) (ρ.symm_apply_apply x)).trans
        hl)⟩

section Steps

include hcol hrest

variable {M : ReidemeisterThreeData X.diagram Y.diagram}
  {M' : ReidemeisterThreeData X.diagram.mirror Y.diagram.mirror}

/-- Over the column of a third move the replacement with passing arcs matched is made by it. -/
theorem isMadeBy_move_three
    (hm : (ReidemeisterMove.three M).IsDrawnOver X.drawing Y.drawing (openRoundDisc c r₀))
    (h : T.IsMoveColumn c r₀ r a b X.drawing Y.drawing) :
    K.passingReplacement.IsMadeBy (.move (.three M)) :=
  K.isMove_three hcol hrest (h.isColumnPair hcol hrest) hm

/-- Over the column of a third move in the second configuration the replacement with passing arcs
matched is made by it. -/
theorem isMadeBy_move_mirrorThree
    (hm : (ReidemeisterMove.mirrorThree M').IsDrawnOver X.drawing Y.drawing (openRoundDisc c r₀))
    (h : T.IsMoveColumn c r₀ r a b X.drawing Y.drawing) :
    K.passingReplacement.IsMadeBy (.move (.mirrorThree M')) :=
  K.isMove_mirrorThree hcol hrest (h.isColumnPair hcol hrest) hm

omit hcol hrest

variable (K' : T.ColumnCut c r a b Y.drawing X.drawing) (hcol' : T.IsColumn c r a b)
  (hrestY : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
    ((z, t) ∈ T.carrier ↔ z ∈ Y.link.image))
  (hrestX : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
    ((z, t) ∈ T.carrier ↔ z ∈ X.link.image))

include hcol' hrestY hrestX

omit K in
/-- Over the column of a third move undone the replacement with passing arcs matched is made by
it. -/
theorem isMadeBy_unmove_three
    (hm : (ReidemeisterMove.three M).IsDrawnOver X.drawing Y.drawing (openRoundDisc c r₀))
    (h : T.IsMoveColumn c r₀ r a b Y.drawing X.drawing) :
    K'.passingReplacement.IsMadeBy (.unmove (.three M)) := by
  show DiagramMatching.IsMove K'.passingReplacement.symm (.three M)
  rw [show K'.passingReplacement = ((K'.swap hcol' hrestY).passingReplacement).symm from
    (K'.replacementWith_sameArcs_swap hcol' hrestY).symm, DiagramMatching.symm_symm]
  exact (K'.swap hcol' hrestY).isMove_three hcol' hrestX (h.isColumnPair hcol' hrestY).symm hm

omit K in
/-- Over the column of a third move in the second configuration undone the replacement with
passing arcs matched is made by it. -/
theorem isMadeBy_unmove_mirrorThree
    (hm : (ReidemeisterMove.mirrorThree M').IsDrawnOver X.drawing Y.drawing (openRoundDisc c r₀))
    (h : T.IsMoveColumn c r₀ r a b Y.drawing X.drawing) :
    K'.passingReplacement.IsMadeBy (.unmove (.mirrorThree M')) := by
  show DiagramMatching.IsMove K'.passingReplacement.symm (.mirrorThree M')
  rw [show K'.passingReplacement = ((K'.swap hcol' hrestY).passingReplacement).symm from
    (K'.replacementWith_sameArcs_swap hcol' hrestY).symm, DiagramMatching.symm_symm]
  exact (K'.swap hcol' hrestY).isMove_mirrorThree hcol' hrestX
    (h.isColumnPair hcol' hrestY).symm hm

end Steps

end LinkCobordism.ColumnCut

end Canon

end
