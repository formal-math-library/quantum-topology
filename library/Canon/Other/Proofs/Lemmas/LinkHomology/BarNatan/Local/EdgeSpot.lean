import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.DiscArcs
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CrossingFree
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MorseStep

/-!
# The circle through an arc over a crossingless disc

In a cut given by places, an arc over a disc without crossings goes on beyond the disc along the
edges of the drawing. So at every state the spot at either of its ends reads the circle through
the edge or free circle that it is drawn on.

## Main results

* `Link.IsPiece.glueSetoid_of_segment`: a strand without crossings is joined end to end;
* `LinkDiagram.Drawing.IsCutBy.exists_glueSetoid_of_liesOn`: an arc over the disc on a marked edge
  is joined to a slot of that edge;
* `LinkDiagram.Drawing.IsCutBy.fillCircle_hole_eq_of_liesOn`.
-/

noncomputable section

open Set Function Sum Relation

namespace Canon

open BarNatan UnorientedVirtualTangleDiagram LinkHomology

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {R : PictureRegion d}
  {hole : ∀ i, Fin (k i) → PictureEnd}
  {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {T : ∀ i, VirtualTangleDiagram (k i)} {point : ∀ i, Fin (T i).numCrossings → ℝ × ℝ}
  {ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd}
  {circle' : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {L : Link}

/-- Without crossings the edge at an end goes to the end that the state joins to it. -/
theorem UnorientedVirtualTangleDiagram.edge_inr_eq_arc {n : ℕ}
    {P : UnorientedVirtualTangleDiagram n} [IsEmpty (Fin P.numCrossings)] (hP : P.IsPlanar)
    (o : Fin n) : P.edge (inr o) = inr ((stateSmoothing hP ∅).arc o) := by
  rcases hb : P.edge (inr o) with x | b
  · exact isEmptyElim x.1
  rcases (stateSetoid_inr_inr_iff hP (B := ∅)).1
      (.rel _ _ (.inl hb) : P.stateSetoid ∅ (inr o) (inr b)) with hbo | hbo
  · exact absurd (hbo ▸ hb) (P.edge_ne _)
  · rw [hbo]

/-- A slot joined along the edges to a point at a hole is read, at every state, by that point. -/
theorem fillCircle_eq_of_glueSetoid (hT : ∀ i, (T i).IsPlanar) {i₁ : Fin d}
    {x : Fin (T i₁).numCrossings} {j : Fin 4} {y : Σ i, Fin (k i)}
    (h : A.glueSetoid (fun i => (T i).edge) (inl ⟨i₁, inl (x, j)⟩) (inr (inl y)))
    (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    ArcCode.fillCircle (fun i => (T i).toUnorientedVirtualTangleDiagram) hT A B
        (inl (inl ⟨i₁, inl (inl (x, j))⟩)) =
      ArcCode.fillCircle (fun i => (T i).toUnorientedVirtualTangleDiagram) hT A B
        (inl (inr (inl y))) := by
  show ArcCode.fillCircle _ hT A B (A.pieceSpot _ (inl ⟨i₁, inl (x, j)⟩)) =
    ArcCode.fillCircle _ hT A B (A.pieceSpot _ (inr (inl y)))
  rw [ArcCode.fillCircle_pieceSpot, ArcCode.fillCircle_pieceSpot]
  exact congrArg _ (congrArg inr (Subtype.ext
    (Quotient.sound (A.gluedClasses_of_glueSetoid h))))

namespace Link

/-- A strand from a slot that meets no crossing up to the rim of a disc hole joins the slot to
the rim point. -/
theorem IsPiece.glueSetoid_of_segment (hA : L.IsPiece R hole (fun o => o.elim0) circle A.arc)
    (hT : ∀ i, (T i).IsPlanar)
    (hfill : ∀ i, L.IsFilling (R.hole i) (hole i) (T i) (point i) (ends i) (circle' i))
    (hdisc : ∀ i s, L.shadow i s ∈ openRoundDisc R.centre R.radius)
    {i₁ : Fin d} {x : Fin (T i₁).numCrossings} {j : Fin 4} {n : Fin L.numComponents} {u v : ℝ}
    (hstart : ends i₁ x j = (L.curve n u, true)) (huv : u < v) (hv : v ≤ u + 1)
    (hfree : ∀ t ∈ Ioc u v, ∀ i y, L.shadow n t ≠ point i y)
    {i₂ : Fin d} {c : ℝ × ℝ} {r : ℝ} (hH : R.hole i₂ = .disc c r) {o : Fin (k i₂)}
    (ho : (hole i₂ o).1 = L.curve n v) :
    A.glueSetoid (fun i => (T i).edge) (inl ⟨i₁, inl (x, j)⟩) (inr (inl ⟨i₂, o⟩)) := by
  obtain ⟨E, hE, hcard, hR⟩ := exists_refinedPiece hA hT hfill
  have hin : ∀ t ∈ Ioc u v,
      L.shadow n t ∈ (R.refine fun i y => .crossing (point i y)).interior := fun t ht =>
    refine_carrier_cases.2 ⟨hdisc n t, fun i y => hfree t ht i y⟩
  have hl : L.IsRimList c r (hole i₂) := by
    have := hA.isHoleList i₂
    rwa [hH] at this
  obtain ⟨z, hz, hze, hrel⟩ := hR.exists_moving_start (inl ⟨i₁, ⟨x, j⟩⟩)
  have he : glueEnd (fun i y => ends i y) hole (fun o => o.elim0) z = (L.curve n u, true) :=
    hze.trans hstart
  obtain ⟨w, -, hwe, hrel'⟩ := hR.exists_landing hz he huv hv
    (.inr ⟨i₂, c, r, hH, by rw [Link.shadow, ← ho]; exact hl.sq_add_sq o⟩)
    fun t ht => hin t ⟨ht.1, ht.2.le⟩
  obtain ⟨i, c', r', a, hH', hp, hcase⟩ := hR.place_of_mem (z := w) (by
    rw [hwe]; exact hin v (right_mem_Ioc.2 huv))
  have hpt : (hole i a).1 = (hole i₂ o).1 := by
    rcases hcase with h | h <;> rw [h] at hwe <;>
      simpa [glueEnd, setsOff, ho] using congrArg Prod.fst hwe
  obtain rfl : i = i₂ := by
    by_contra hne
    exact Set.disjoint_left.1 (hA.proper.disjoint hne) ((hA.isHoleList i).shadow_mem a)
      (hpt ▸ (hA.isHoleList i₂).shadow_mem o)
  obtain rfl : a = o := hl.injective_shadow (hA.proper.hole_radius_pos _ c r hH)
    (by simp only [hpt])
  have hlast : A.glueSetoid (fun i => (E i).arc) w (inr (inl ⟨i, a⟩)) := by
    rcases hcase with rfl | rfl
    exacts [.rel _ _ (.inr rfl), .refl _]
  exact (A.glueSetoid_placeMap (fun i => Equiv.sigmaEquivProd (Fin (T i).numCrossings) (Fin 4))
      (fun i y => edge_eq_arc (hE i) y) (x := inl ⟨i₁, inl ⟨x, j⟩⟩) (y := inr (inl ⟨i, a⟩))).2
      (.trans _ _ _ hrel (.trans _ _ _ hrel' hlast))

end Link

namespace BarNatan.Cut

variable {D : LinkDiagram}

/-- The two slots of an edge are on one circle. -/
theorem fillCircle_closedPoint_edge (hT : ∀ i, (T i).IsPlanar)
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D))
    (B : ∀ i, Finset (Fin (T i).numCrossings)) (x : Fin D.numCrossings × Fin 4) :
    ArcCode.fillCircle c.pieces hT A B (c.closedPoint (inl (D.edge x))) =
      ArcCode.fillCircle c.pieces hT A B (c.closedPoint (inl x)) := by
  refine (c.circleEquiv hT hD B).injective ?_
  rw [c.circleEquiv_fillCircle hT hD, c.circleEquiv_fillCircle hT hD]
  refine congrArg inl (Subtype.ext (closure_eq_of_stateSetoid (.symm _ _ (.rel _ _ (.inl ?_)))))
  rfl

end BarNatan.Cut

namespace LinkDiagram.Drawing.IsCutBy

variable {D : LinkDiagram} {V : D.Drawing L}
  {inner : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}

/-- The ends at a crossing of a piece are those of the drawing at the crossing. -/
theorem ends_eq_slotEnd (h : V.IsCutBy R hole circle point ends inner c) (i : Fin d)
    (x : Fin (T i).numCrossings) : ends i x = V.slotEnd (c.crossing ⟨i, x⟩) := by
  have hV : L.IsSlotList (point i x) (V.slotEnd (c.crossing ⟨i, x⟩)) := by
    rw [← h.crossingPoint_cut i x]
    exact V.isSlotList_slotEnd _
  rcases (h.isFilling i).refines with ⟨c', r', hH, hP⟩ | ⟨hk, -⟩
  · exact Link.IsSlotList.unique (hP.isHoleList x) hV
  · have hl := h.isPiece.isHoleList i
    rw [← hk.hole_eq x] at hl
    have key : ∀ n (e : n = k i), L.IsSlotList (point i x) fun a => hole i (Fin.cast e a) := by
      rintro _ rfl
      exact hl
    exact funext fun a => (hk.end_eq x a).trans
      (congrFun (Link.IsSlotList.unique (key _ (hk.card_eq x)) hV) a)

/-- An arc over a crossingless disc on a marked edge is joined at either end to a slot of that
edge. -/
theorem exists_glueSetoid_of_liesOn (h : V.IsCutBy R hole circle point ends inner c)
    (hT : ∀ i, (T i).IsPlanar)
    (hdisc : ∀ i s, L.shadow i s ∈ openRoundDisc R.centre R.radius)
    {i₂ : Fin d} {centre : ℝ × ℝ} {radius : ℝ} (hH : R.hole i₂ = .disc centre radius)
    [IsEmpty (Fin (T i₂).numCrossings)] [IsEmpty (Fin (T i₂).numFreeCircles)]
    (hne : ∀ i s, ((L.shadow i s).1 - centre.1) ^ 2 + ((L.shadow i s).2 - centre.2) ^ 2 =
      radius ^ 2 → L.radialSpeed centre i s ≠ 0)
    (hclear : ∀ x, V.crossingPoint x ∉ roundDisc centre radius)
    {x : Fin D.numCrossings × Fin 4} {p : Fin L.numComponents × ℝ} (hz : V.LiesOn (inl x) p)
    (hp : L.shadow p.1 p.2 ∈ roundDisc centre radius) {o : Fin (k i₂)}
    (ho : (hole i₂ o).1 ∈
      connectedComponentIn (L.overDisc centre radius) (L.curve p.1 p.2)) :
    ∃ i₁ w s, ((c.crossing ⟨i₁, w⟩, s) = x ∨ (c.crossing ⟨i₁, w⟩, s) = D.edge x) ∧
      A.glueSetoid (fun i => (T i).edge) (inl ⟨i₁, inl (w, s)⟩) (inr (inl ⟨i₂, o⟩)) := by
  have hf : L.IsFilling (.disc centre radius) (hole i₂) (T i₂) (point i₂) (ends i₂)
      (inner i₂) := h.isFilling_disc hH
  obtain ⟨o₀, v, hvp, hv, hin, hcomp⟩ := hf.exists_entry hne p.1 p.2 hp
  rw [← hcomp, hf.connectedComponentIn_iff hne (hT i₂)] at ho
  obtain ⟨y, hyp, hyout, hyx⟩ : ∃ y, V.LiesOn (inl y) p ∧ D.isOutgoing y = true ∧
      (y = x ∨ y = D.edge x) := by
    cases hflag : D.isOutgoing x
    · exact ⟨D.edge x, V.liesOn_edge hz, by rw [D.isOutgoing_edge, hflag]; rfl, .inr rfl⟩
    · exact ⟨x, hz, hflag, .inl rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, y = (y.1, D.outSlot y.1 b) :=
    ⟨_, LinkDiagram.eq_outSlot_of_isOutgoing hyout⟩
  obtain ⟨i', δ, hδ, ⟨q, hq⟩, hgap⟩ : p.1 = (V.strand (y.1, b)).1 ∧ ∃ δ : ℝ, 0 < δ ∧
      (∃ q : ℤ, p.2 = (V.strand (y.1, b)).2 + δ + q) ∧
      ∀ ε ∈ Ioc 0 δ, ¬ L.IsDoublePoint (p.1, (V.strand (y.1, b)).2 + ε) :=
    V.liesOn_outSlot.1 (hb ▸ hyp)
  set s := (V.strand (y.1, b)).2 with hs
  have hdbl : L.IsDoublePoint (p.1, s) := by
    have := V.toVisits.isDoublePoint_add_int (y.1, b) 0
    rw [Int.cast_zero, add_zero, ← i'] at this
    exact this
  have hδ1 : δ < 1 := by
    by_contra hge
    refine hgap 1 ⟨one_pos, not_lt.1 hge⟩ ?_
    have := (L.isDoublePoint_iff_of_eq_add_int p.1 s 1).2 hdbl
    simpa using this
  -- the entry lies beyond the crossing
  have hlo : s + q < v := by
    by_contra hle
    refine hclear y.1 ?_
    have hmem := hin (s + q) ⟨not_lt.1 hle, by linarith⟩
    rw [L.shadow_add_int, i'] at hmem
    rwa [← V.shadow_strand y.1 b]
  obtain ⟨⟨i₁, w⟩, hw⟩ := c.crossing.surjective y.1
  refine ⟨i₁, w, y.2, ?_, ?_⟩
  · rwa [show (c.crossing ⟨i₁, w⟩, y.2) = y from Prod.ext hw rfl]
  -- the entry and the other end of its arc
  suffices h₀ : A.glueSetoid (fun i => (T i).edge) (inl ⟨i₁, inl (w, y.2)⟩)
      (inr (inl ⟨i₂, o₀⟩)) by
    rcases ho with rfl | rfl
    · exact h₀
    refine .trans _ _ _ h₀ (.trans _ (inl ⟨i₂, inr o₀⟩) _ (.symm _ _ (.rel _ _ (.inr rfl)))
      (.trans _ (inl ⟨i₂, inr ((stateSmoothing (hT i₂) ∅).arc o₀)⟩) _ (.rel _ _ (.inl ?_))
        (.rel _ _ (.inr rfl))))
    exact congrArg (fun e => inl (Sigma.mk i₂ e)) (edge_inr_eq_arc (hT i₂) o₀)
  refine h.isPiece.glueSetoid_of_segment hT h.isFilling hdisc (n := p.1) (u := s + q) (v := v)
    ?_ hlo (by linarith) (fun t ht i z hpt => ?_) hH hv
  · have hslot : ends i₁ w = V.slotEnd y.1 := hw ▸ h.ends_eq_slotEnd i₁ w
    have hup : LinkDiagram.isUpper (y.1, y.2) = b := by
      show LinkDiagram.isUpper y = b
      rw [hb, LinkDiagram.isUpper_outSlot]
    rw [hslot]
    refine Prod.ext ?_ hyout
    simp only [LinkDiagram.Drawing.slotEnd, hup]
    rw [L.curve_add_int, i']
  · rw [← h.crossingPoint_cut i z] at hpt
    obtain ⟨b', hb', m, hm⟩ := V.exists_strand_of_shadow_eq hpt
    refine hgap (t - q - s) ⟨by linarith [ht.1], by linarith [ht.2]⟩ ?_
    have hd := V.toVisits.isDoublePoint_add_int (c.crossing ⟨i, z⟩, b') (m - q)
    rw [hb'] at hd
    convert hd using 2
    push_cast
    linarith

/-- An arc over a crossingless disc on a marked edge or free circle is read at either end as that
edge or circle. -/
theorem fillCircle_hole_eq_of_liesOn (h : V.IsCutBy R hole circle point ends inner c)
    (hT : ∀ i, (T i).IsPlanar)
    (hdisc : ∀ i s, L.shadow i s ∈ openRoundDisc R.centre R.radius)
    {i₂ : Fin d} {centre : ℝ × ℝ} {radius : ℝ} (hH : R.hole i₂ = .disc centre radius)
    [IsEmpty (Fin (T i₂).numCrossings)] [IsEmpty (Fin (T i₂).numFreeCircles)]
    (hne : ∀ i s, ((L.shadow i s).1 - centre.1) ^ 2 + ((L.shadow i s).2 - centre.2) ^ 2 =
      radius ^ 2 → L.radialSpeed centre i s ≠ 0)
    (hclear : ∀ x, V.crossingPoint x ∉ roundDisc centre radius)
    {z : MarkedPoint D.toUnorientedDiagram} {p : Fin L.numComponents × ℝ} (hz : V.LiesOn z p)
    (hp : L.shadow p.1 p.2 ∈ roundDisc centre radius) {o : Fin (k i₂)}
    (ho : (hole i₂ o).1 ∈
      connectedComponentIn (L.overDisc centre radius) (L.curve p.1 p.2))
    (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    ArcCode.fillCircle c.pieces hT A B (inl (inr (inl ⟨i₂, o⟩))) =
      ArcCode.fillCircle c.pieces hT A B (c.closedPoint z) := by
  have hf : L.IsFilling (.disc centre radius) (hole i₂) (T i₂) (point i₂) (ends i₂)
      (inner i₂) := h.isFilling_disc hH
  obtain ⟨o₀, v, hvp, hv, hin, hcomp⟩ := hf.exists_entry hne p.1 p.2 hp
  rw [← hcomp, hf.connectedComponentIn_iff hne (hT i₂)] at ho
  -- the other end is joined to the entry
  have hjoin : ArcCode.fillCircle c.pieces hT A B (inl (inr (inl ⟨i₂, o⟩))) =
      ArcCode.fillCircle c.pieces hT A B (inl (inr (inl ⟨i₂, o₀⟩))) := by
    rcases ho with rfl | rfl
    · rfl
    refine congrArg Smoothing.Component.toCircle (A.pointComponent_eq_of_eqvGen _ (.symm _ _
      (.rel _ _ ⟨ArcCode.holePartner (ArcCode.stateFamily c.pieces hT B),
        List.mem_cons_self, ?_⟩)))
    show (inl ⟨i₂, (stateSmoothing (hT i₂) (B i₂)).arc o₀⟩ : ArcCode.Point k 0) =
      inl ⟨i₂, (stateSmoothing (hT i₂) ∅).arc o₀⟩
    rw [Finset.eq_empty_of_isEmpty (B i₂)]
  refine hjoin.trans ?_
  have hD := V.isPlanar_ofLinkDiagram
  rcases z with x | f
  swap
  · refine h.fillCircle_eq_of_spotOn hT f B ?_
    show (hole i₂ o₀).1 ∈ range (L.curve (V.freeCircle f).1)
    rw [← show p.1 = (V.freeCircle f).1 from hz]
    exact ⟨v, hv.symm⟩
  obtain ⟨i₁, w, s, hxs, hglue⟩ :=
    h.exists_glueSetoid_of_liesOn hT hdisc hH hne hclear hz hp (o := o₀) (by
      rw [← hcomp]
      exact mem_connectedComponentIn ⟨mem_iUnion.2 ⟨p.1, v, hv.symm⟩, by
        rw [hv]; exact hin v (left_mem_Icc.2 hvp)⟩)
  refine (fillCircle_eq_of_glueSetoid hT hglue B).symm.trans ?_
  rw [← c.spot_crossing i₁ w s]
  rcases hxs with e | e
  · exact congrArg (fun y => ArcCode.fillCircle c.pieces hT A B (c.closedPoint (inl y))) e
  · exact (congrArg (fun y => ArcCode.fillCircle c.pieces hT A B (c.closedPoint (inl y))) e).trans
      (Cut.fillCircle_closedPoint_edge hT hD c B x)

end LinkDiagram.Drawing.IsCutBy

end Canon

end
