import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.SweptStep
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ThirdMoveDrawn
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.OuterReading
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.SideMarks
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.InnerEdgeTangle

/-!
# The slide inside the column of a third move

Over the disc of the column of a third move the two pieces differ by the slide of the triangle:
a bijection of their slots, along the slide of the move, that carries edges to edges and fixes
the rim. So matched marks of the replacement of the column follow the slide.

## Main definitions

* `LinkCobordism.IsColumnPair`, `LinkCobordism.ColumnCut.IsDiscSlide`.

## Main results

* `LinkCobordism.IsMoveColumn.isColumnPair`;
* `LinkCobordism.ColumnCut.exists_slide_three`,
  `LinkCobordism.ColumnCut.exists_slide_mirrorThree`;
* `LinkCobordism.ColumnCut.IsDiscSlide.follows`.
-/

noncomputable section

open Set Sum

namespace Canon

open LinkHomology

namespace LinkHomology.KhovanovRozansky.Marking

open MvPolynomial

variable {b : ℕ} {T : VirtualTangleDiagram b} (μ : Marking T)

/-- At a slot of an unmarked edge to the boundary is that boundary point. -/
lemma slotVariable_of_edge_inr {a : Fin T.numCrossings × Fin 4} {j : Fin b}
    (hj : T.edge (inl a) = inr j)
    (h₀ : ∀ x : DiagramEdge T, x.1 = inl a ∨ x.1 = inr j → μ.edgeMarks x = 0) :
    μ.slotVariable a = C (X j) := by
  have hpts : ∀ x : DiagramEdge T, x.1 = inl a ∨ x.1 = inr j →
      μ.edgePoints x = μ.endPoint x.1 ++ μ.endPoint (T.edge x.1) := fun x hx => by
    have hl : List.ofFn (fun k => (X (inl ⟨x, k⟩) : μ.Ring)) = [] := by
      rw [List.ofFn_eq_nil_iff]
      exact h₀ x hx
    rw [edgePoints, hl, List.append_nil]
  unfold slotVariable
  split
  · next h =>
    simp [hpts ⟨inl a, h⟩ (.inl rfl), endPoint, hj]
  · next h =>
    have he : T.edge (inr j) = inl a := by rw [← hj, T.edge_edge]
    have hsrc : isSource T (inr j) = true := by
      rw [← hj, isSource_edge]
      simpa using h
    have hx : (⟨T.edge (inl a), by rw [hj]; exact hsrc⟩ : DiagramEdge T) = ⟨inr j, hsrc⟩ :=
      Subtype.ext hj
    simp only [hx]
    simp [hpts ⟨inr j, hsrc⟩ (.inr rfl), endPoint, he]

end LinkHomology.KhovanovRozansky.Marking

namespace LinkCobordism

/-- What the drawings at the two ends of the column of a move have in common: the smaller disc
holds their crossings and inner edges over the larger, their components leave that, run through
it between the same points with three runs in the same order, and agree off the smaller disc. -/
structure IsColumnPair {L L' : Link} {D D' : LinkDiagram} (V : D.Drawing L) (V' : D'.Drawing L')
    (c : ℝ × ℝ) (r₀ r : ℝ) : Prop where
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
  /-- An edge of the first inside the disc is inside the smaller. -/
  edgeInside : ∀ x, V.EdgeInside x (openRoundDisc c r) →
    V.EdgeInside x (closure (openRoundDisc c r₀))
  /-- An edge of the second inside the disc is inside the smaller. -/
  edgeInside' : ∀ x, V'.EdgeInside x (openRoundDisc c r) →
    V'.EdgeInside x (closure (openRoundDisc c r₀))
  /-- They run through the disc between the same points. -/
  runsThrough : ∀ x y, x ≠ y →
    (L'.RunsThrough (openRoundDisc c r) x y ↔ L.RunsThrough (openRoundDisc c r) x y)
  /-- Three runs through it keep their order. -/
  sameRunOrder : V.SameRunOrder V' c r
  /-- The components correspond with the same points off the smaller disc. -/
  exists_components : ∃ g : Fin L.numComponents ≃ Fin L'.numComponents,
    ∀ i z, (z 0, z 1) ∉ openRoundDisc c r₀ →
      (z ∈ range (L'.curve (g i)) ↔ z ∈ range (L.curve i))

/-- The same in the other order. -/
lemma IsColumnPair.symm {L L' : Link} {D D' : LinkDiagram} {V : D.Drawing L} {V' : D'.Drawing L'}
    {c : ℝ × ℝ} {r₀ r : ℝ} (h : IsColumnPair V V' c r₀ r) : IsColumnPair V' V c r₀ r := by
  obtain ⟨g, hg⟩ := h.exists_components
  exact ⟨h.subset, h.crossing', h.crossing, h.leaves', h.leaves, h.edgeInside', h.edgeInside,
    fun x y hxy => (h.runsThrough x y hxy).symm, h.sameRunOrder.symm, g.symm,
    fun i z hz => by simpa using (hg (g.symm i) z hz).symm⟩

/-- The drawings at the two ends of the column of a move are such a pair. -/
lemma IsMoveColumn.isColumnPair {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {D D' : LinkDiagram}
    {V : D.Drawing L} {V' : D'.Drawing L'} {c : ℝ × ℝ} {r₀ r a b : ℝ}
    (h : T.IsMoveColumn c r₀ r a b V V') (hcol : T.IsColumn c r a b)
    (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
      ((z, t) ∈ T.carrier ↔ z ∈ L.image)) : IsColumnPair V V' c r₀ r := by
  obtain ⟨γ, hstat⟩ := h.exists_sweep
  exact ⟨h.subset, h.crossing, h.crossing', h.leaves, h.leaves', h.edgeInside, h.edgeInside',
    h.runsThrough, γ.sameRunOrder V V'
      (fun τ hτ z hz => (Set.ext_iff.1 (γ.isSliceAt τ hτ).1 z).symm.trans (hrest τ hτ z hz))
      fun τ hτ => hcol.radialSpeed_ne_zero hτ (γ.isSliceAt τ hτ), γ.final, hstat⟩

namespace ColumnCut

open LinkHomology.KhovanovRozansky BarNatan UnorientedVirtualTangleDiagram
  VirtualTangleDiagram
open UnorientedVirtualTangleDiagram.Triangle (Slot slide)

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r₀ r a b : ℝ}
  {D D' : LinkDiagram} {V : D.Drawing L} {V' : D'.Drawing L'}
  (K : T.ColumnCut c r a b V V')

/-- Over the disc the last piece is the first with its slots moved as by `f`, the edges going
along and the rim staying; there are no circles. -/
structure IsDiscSlide (f : Fin D.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4)
    (G : ((Fin (K.tangle (Fin.castAdd K.numOutside 0)).numCrossings × Fin 4) ⊕
        Fin (K.numEnds (Fin.castAdd K.numOutside 0))) ≃
      ((Fin (K.tangle' (Fin.castAdd K.numOutside 0)).numCrossings × Fin 4) ⊕
        Fin (K.numEnds (Fin.castAdd K.numOutside 0)))) : Prop where
  /-- Edges go to edges. -/
  map_edge : ∀ u, G ((K.tangle _).edge u) = (K.tangle' _).edge (G u)
  /-- The rim stays. -/
  map_end : ∀ o, G (inr o) = inr o
  /-- Slots go as by `f`. -/
  map_slot : ∀ y, ∃ y', G (inl y) = inl y' ∧
    f (K.cut.crossing ⟨_, y.1⟩, y.2) = (K.cut'.crossing ⟨_, y'.1⟩, y'.2)
  /-- The first piece has no circle. -/
  numFreeCircles_eq : (K.tangle (Fin.castAdd K.numOutside 0)).numFreeCircles = 0
  /-- The last has none. -/
  numFreeCircles_eq' : (K.tangle' (Fin.castAdd K.numOutside 0)).numFreeCircles = 0

variable {K}

open scoped Classical in
/-- A triangle move of the pieces over the disc along the slide of the corners is such a slide. -/
private theorem exists_isDiscSlide_of_hasTriangle {ε : Bool}
    {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4} {v' : Fin 3 ↪ Fin D'.numCrossings}
    {base' : Fin 3 → Fin 4} {ρ : Fin D.numCrossings → Fin D'.numCrossings}
    {φ : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram}
    {hT : ∀ i, (K.tangle i).IsPlanar}
    {hsame : ∀ i, i ≠ Fin.castAdd K.numOutside 0 → K.tangle i = K.tangle' i}
    (h : LinkDiagram.Drawing.IsCutBy.HasTriangle (i₀ := Fin.castAdd K.numOutside 0) K.cut K.cut'
      hT hsame ε v base v' base' ρ φ)
    {f : Fin D.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4}
    (hf : ∀ t : Slot, f (v t.1, base t.1 + orientSlot ε t.2) =
      (v' (slide t).1, base' (slide t).1 + orientSlot ε (slide t).2)) :
    ∃ G, K.IsDiscSlide f G := by
  obtain ⟨w, w', G, τ, hfree, hfree', hm, -, -, hw, hw', -⟩ := h
  refine ⟨G, hm.slide.map_edge, fun o => hm.slide.map_outer (inr o), fun ⟨z, q⟩ => ?_,
    hfree, hfree'⟩
  obtain ⟨j, rfl⟩ : ∃ j, w j = z := by
    by_contra hz
    obtain ⟨i, -⟩ := (hm.slide.frame.exists_outer_iff z).2 fun hc => by
      obtain ⟨j, -, e⟩ := Finset.mem_map.1 hc
      exact hz ⟨j, e⟩
    exact i.elim0
  have hq : ∃ x, q = base j + orientSlot ε x :=
    ⟨orientSlot ε (q - base j), by simp [orientSlot_orientSlot]⟩
  obtain ⟨x, rfl⟩ := hq
  refine ⟨_, hm.slide.map_corner (j, x), ?_⟩
  rw [hw, hw']
  exact hf (j, x)

section exists_slide

variable (hcol : T.IsColumn c r a b)
  (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
    ((z, t) ∈ T.carrier ↔ z ∈ L.image))
  (h : IsColumnPair V V' c r₀ r) (K)

include hcol hrest h

open scoped Classical in
/-- Over the column of a third move the pieces differ by the slide. -/
theorem exists_slide_three {M : ReidemeisterThreeData D D'}
    (hm : (ReidemeisterMove.three M).IsDrawnOver V V' (openRoundDisc c r₀)) :
    ∃ G, K.IsDiscSlide (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u) G := by
  obtain ⟨g, hstat⟩ := h.exists_components
  let K₀ : T.ColumnCut c r a b (DrawnDiagram.mk L D V).drawing
    (DrawnDiagram.mk L' D' V').drawing := K
  obtain ⟨hd, hout⟩ := K₀.hole_discHole
  refine exists_isDiscSlide_of_hasTriangle (K₀.isCutBy.exists_triangle_three
    (K₀.isCutBy' hcol hrest) hd hout K.isPlanar (fun i hi => K₀.tangle_eq_of_ne hi)
    (fun i s => V.shadow_mem_of_cut K.isPiece K.isFilling K.cut K.crossingPoint_cut
      K.circleSet_cut i s) h.subset h.crossing h.crossing' h.edgeInside h.edgeInside' h.leaves
    h.leaves' (fun x y hxy => (h.runsThrough x y hxy).2)
    h.sameRunOrder hstat hm) fun t => ?_
  exact ((inl_injective (M.isTriangleMove.slide.map_corner t).symm).trans
    (M.slidSlot_eq _).symm).symm

open scoped Classical in
/-- Over the column of a third move in the second configuration the pieces differ by the slide
between the mirror images. -/
theorem exists_slide_mirrorThree {M : ReidemeisterThreeData D.mirror D'.mirror}
    (hm : (ReidemeisterMove.mirrorThree M).IsDrawnOver V V' (openRoundDisc c r₀)) :
    ∃ G, K.IsDiscSlide (fun x => D'.rotateSlots (mirrorShift D')
      (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u
        ((D.rotateSlots (mirrorShift D)).symm x))) G := by
  obtain ⟨g, hstat⟩ := h.exists_components
  let K₀ : T.ColumnCut c r a b (DrawnDiagram.mk L D V).drawing
    (DrawnDiagram.mk L' D' V').drawing := K
  obtain ⟨hd, hout⟩ := K₀.hole_discHole
  let f : Fin D.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4 := fun x =>
    D'.rotateSlots (mirrorShift D') (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u
      ((D.rotateSlots (mirrorShift D)).symm x))
  have hplace : ∀ x, M.mirrorPlaceEquiv (inl x) = inl (f x) := fun x =>
    congrArg (fun y => (inl (D'.rotateSlots (mirrorShift D') y) :
      (ofLinkDiagram D').Place)) (M.slidSlot_eq _).symm
  refine exists_isDiscSlide_of_hasTriangle (K₀.isCutBy.exists_triangle_mirrorThree
    (K₀.isCutBy' hcol hrest) hd hout K.isPlanar (fun i hi => K₀.tangle_eq_of_ne hi)
    (fun i s => V.shadow_mem_of_cut K.isPiece K.isFilling K.cut K.crossingPoint_cut
      K.circleSet_cut i s) h.subset h.crossing h.crossing' h.edgeInside h.edgeInside' h.leaves
    h.leaves' (fun x y hxy => (h.runsThrough x y hxy).2)
    h.sameRunOrder hstat hm
    (φ := Sum.elim (fun x => inl (f x)) fun q => inr (Fin.cast M.numFreeCircles_eq q))
    (fun x => ⟨f x, rfl, hplace x⟩) fun _ => rfl) fun t => ?_
  exact inl_injective ((hplace _).symm.trans (M.isTriangleMove_mirror.slide.map_corner t))

end exists_slide

section follows

variable {X Y : DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing}
  {f : Fin X.diagram.numCrossings × Fin 4 → Fin Y.diagram.numCrossings × Fin 4}
  {G : ((Fin (K.tangle K.discHole).numCrossings × Fin 4) ⊕ Fin (K.numEnds K.discHole)) ≃
    ((Fin (K.tangle' K.discHole).numCrossings × Fin 4) ⊕ Fin (K.numEnds K.discHole))}

/-- Matched marks at the slots of the replacement follow a slide of the pieces over the disc that
keeps the slots at the crossings outside. -/
theorem IsDiscSlide.follows (hG : K.IsDiscSlide f G) (hcol : T.IsColumn c r a b)
    (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
      ((z, t) ∈ T.carrier ↔ z ∈ X.link.image))
    {e : Fin X.diagram.numCrossings → Fin Y.diagram.numCrossings}
    (he : ∀ x, X.drawing.crossingPoint x ∉ openRoundDisc c r →
      Y.drawing.crossingPoint (e x) = X.drawing.crossingPoint x)
    (hf : ∀ x, X.drawing.crossingPoint x.1 ∉ openRoundDisc c r → f x = (e x.1, x.2))
    (x : Fin X.diagram.numCrossings × Fin 4) {m : K.replacement.marking.InternalMark}
    {m' l : K.replacement.marking'.InternalMark} (hm : m' ∈ K.replacement.marks m)
    (hx : K.replacement.marking.slotVariable x = MvPolynomial.X m)
    (hl : K.replacement.marking'.slotVariable (f x) = MvPolynomial.X l) : m' = l := by
  obtain ⟨v, q⟩ := x
  by_cases hin : X.drawing.crossingPoint v ∈ openRoundDisc c r
  · obtain ⟨z, rfl⟩ := K.isCutBy.exists_crossing_disc K.hole_discHole.1 K.hole_discHole.2 hin
    rcases hz : (K.tangle K.discHole).edge (inl (z, q)) with y | o
    · exact absurd hm (by
        rw [(K.marks_eq_none_iff_exists_innerEdge hG.numFreeCircles_eq m).2
          ⟨(z, q), y, hz, LinkMarking.markLiesOn_slotVariable hx⟩]
        simp)
    obtain ⟨⟨z', q'⟩, hGz, hfz⟩ := hG.map_slot (z, q)
    have hz' : (K.tangle' K.discHole).edge (inl (z', q')) = inr o := by
      rw [← hGz, ← hG.map_edge, hz, hG.map_end]
    have hval : ∀ {S : VirtualTangleDiagram (K.numEnds K.discHole)}
        {y : Fin S.numCrossings × Fin 4},
        S.edge (inl y) = inr o →
          (Marking.minimal S).slotVariable y = MvPolynomial.C (MvPolynomial.X o) :=
      fun {S y} hy => Marking.slotVariable_of_edge_inr _ hy fun u hu => by
        simp only [Marking.minimal, Marking.onInnerEdges]
        rcases hu with e | e <;> simp [e, hy]
    have hsrc := K.innerTangle.source.slotVariable_crossing z q
    rw [hval hz] at hsrc
    have htgt := K.innerTangle.target.slotVariable_crossing z' q'
    rw [hval hz'] at htgt
    simp only [Marking.evalMarks, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X'] at hsrc htgt
    rw [hfz] at hl
    obtain rfl := MvPolynomial.X_injective (hx.symm.trans hsrc)
    obtain rfl := MvPolynomial.X_injective (hl.symm.trans htgt)
    exact Option.mem_unique hm (K.innerTangle.boundary_mem o)
  · rw [hf (v, q) hin] at hl
    obtain ⟨m₀, m₀', hm₀, hs, hs'⟩ := K.replacement.slot_eq v (e v)
      ((K.mem_crossings_replacement_iff hcol hrest he v (e v)).2 ⟨hin, rfl⟩) q
    obtain rfl := MvPolynomial.X_injective (hx.symm.trans hs)
    obtain rfl := MvPolynomial.X_injective (hl.symm.trans hs')
    exact Option.mem_unique hm hm₀

end follows

end ColumnCut

end LinkCobordism

end Canon

end
