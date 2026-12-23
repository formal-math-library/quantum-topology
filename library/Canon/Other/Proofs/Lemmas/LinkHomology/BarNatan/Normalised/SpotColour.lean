import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.Multiplies

/-!
# Colours of the filling of a cut

A colouring of the points of a filling that is constant along the edges of the pieces and the arcs
and reads a coloured state of the cut diagram at its points gives each point the colour of a point
of the diagram on its circle. So colourings are kept outside the discs of columns when such
colourings of the two fillings agree there.

## Main definitions

* `Canon.BarNatan.Cut.IsSpotColour`: the colourings of a filling.

## Main results

* `Canon.BarNatan.Cut.IsSpotColour.colour_spotPoint`;
* `Canon.LinkCobordism.isKeptOutside_of_isSpotColour`.
-/

noncomputable section

namespace Canon.BarNatan.Cut

open UnorientedVirtualTangleDiagram LinkHomology Sum
open VirtualTangleDiagram (ofLinkDiagram)

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T : ∀ i, VirtualTangleDiagram (k i)}
  {D : LinkDiagram}

/-- A colouring of the filling reads `κ` at the points of the diagram and keeps colours along the
edges of the pieces and the arcs. -/
structure IsSpotColour (c : Cut A T (ofLinkDiagram D)) (κ : PointColouring D)
    (G : (A.FillSpot fun i => (c.pieces i).Spot) → Bool) : Prop where
  /-- At the points of the diagram. -/
  point : ∀ q, G (c.closedPoint q) = κ q
  /-- An edge of a piece has one colour. -/
  edge : ∀ i w, G (inl (inl ⟨i, inl ((T i).edge w)⟩)) = G (inl (inl ⟨i, inl w⟩))
  /-- An end of a piece is a marked point. -/
  rim : ∀ i o, G (inl (inl ⟨i, inl (inr o)⟩)) = G (inl (inr (inl ⟨i, o⟩)))
  /-- An arc has one colour. -/
  arc : ∀ a, G (inl (inr (A.arc a))) = G (inl (inr a))

namespace IsSpotColour

variable {c : Cut A T (ofLinkDiagram D)} {κ : PointColouring D}
  {G G' : (A.FillSpot fun i => (c.pieces i).Spot) → Bool}

/-- Glued points have one colour. -/
theorem glueSetoid (h : c.IsSpotColour κ G) {x y : ArcCode.FillPoint (l := 0) c.pieces}
    (hxy : A.glueSetoid (fun i => (c.pieces i).edge) x y) :
    G (A.pieceSpot c.pieces x) = G (A.pieceSpot c.pieces y) := by
  induction hxy with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · rcases x with ⟨i, w⟩ | a
      exacts [(h.edge i w).symm, (h.arc a).symm]
    · rcases x with ⟨i, u | o⟩ | ⟨i, o⟩ | o
      exacts [rfl, h.rim i o, (h.rim i o).symm, rfl]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The colouring of the filling is unique. -/
theorem eq (h : c.IsSpotColour κ G) (h' : c.IsSpotColour κ G') : G = G' := by
  have key : ∀ y : (A.fill c.pieces).Spot,
      G (A.fillSpot c.pieces y) = G' (A.fillSpot c.pieces y) := fun y => by
    obtain ⟨q, hq⟩ := closedSpot_surjective
      (((renumberPlace (D := A.fill c.pieces) c.renumber).sumCongr c.freeEquiv) y)
    have hy : c.closedPoint q = A.fillSpot c.pieces y := by
      rw [closedPoint, hq, spot, Equiv.symm_apply_apply]
    rw [← hy, h.point, h'.point]
  have place : ∀ x, G (A.pieceSpot c.pieces x) = G' (A.pieceSpot c.pieces x) := fun x => by
    rcases A.exists_glueSetoid_or_mem_loops (e := fun i => (c.pieces i).edge)
      (fun i => (c.pieces i).edge_edge) x with ⟨a, ha⟩ | hl
    · rw [h.glueSetoid ha, h'.glueSetoid ha]
      simpa [ArcCode.fillSpot] using key (inl (A.fillPlace c.pieces a))
    · have hx : A.glueSetoid (fun i => (c.pieces i).edge)
          (ArcCode.EdgeLoop.point (D := A) (C := c.pieces) ⟨_, hl⟩) x :=
        (A.mem_loop_iff (fun i => (c.pieces i).edge_edge) hl
          (ArcCode.EdgeLoop.point_mem (D := A) (C := c.pieces) ⟨_, hl⟩)).1
            ((A.mem_glueClass_iff fun i => (c.pieces i).edge_edge).2 (.refl _))
      rw [← h.glueSetoid hx, ← h'.glueSetoid hx]
      simpa [ArcCode.fillSpot] using key (inr ((A.fillFreeEquiv c.pieces).symm (inr ⟨_, hl⟩)))
  funext z
  rcases z with (⟨i, w | f⟩ | a) | f
  · exact place (inl ⟨i, w⟩)
  · simpa [ArcCode.fillSpot] using key (inr ((A.fillFreeEquiv c.pieces).symm (inl (inr ⟨i, f⟩))))
  · exact place (inr a)
  · simpa [ArcCode.fillSpot] using key (inr ((A.fillFreeEquiv c.pieces).symm (inl (inl f))))

/-- A coloured state gives each point of the filling the colour of a point on its circle. -/
theorem of_isColoured (hT : ∀ i, (T i).IsPlanar) (hD : (ofLinkDiagram D).IsPlanar)
    {B : ∀ i, Finset (Fin (T i).numCrossings)} (hκ : IsColoured D (c.state B) κ) :
    c.IsSpotColour κ fun s => κ (c.spotPoint hT s) where
  point := colour_spotPoint_closedPoint hκ hD
  edge i _ := colour_spotPoint_eq hκ hD (congrArg Smoothing.Component.toCircle
    (congrArg (A.holeComponent (ArcCode.stateFamily c.pieces hT B) i)
      (stateComponent_eq_of_stateSetoid (hT i) (B i) (.symm _ _ (.rel _ _ (.inl rfl))))))
  rim i o := colour_spotPoint_eq hκ hD (congrArg Smoothing.Component.toCircle
    (congrArg (A.holeComponent (ArcCode.stateFamily c.pieces hT B) i)
      (stateComponent_of_rim (hT i) (B i) (.refl (inr o)))))
  arc _ := colour_spotPoint_eq hκ hD (congrArg Smoothing.Component.toCircle
    (A.pointComponent_eq_of_eqvGen (ArcCode.stateFamily c.pieces hT B)
      (.symm _ _ (.rel _ _ ⟨A.arc, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩))))

/-- A colouring of the filling is the colour at the chosen points. -/
theorem colour_spotPoint (h : c.IsSpotColour κ G) (hT : ∀ i, (T i).IsPlanar)
    (hD : (ofLinkDiagram D).IsPlanar) {S : Finset (Fin D.numCrossings)}
    (hκ : IsColoured D S κ) (s : A.FillSpot fun i => (c.pieces i).Spot) :
    κ (c.spotPoint hT s) = G s := by
  obtain ⟨B, rfl⟩ := c.exists_state_eq S
  exact congrFun ((of_isColoured hT hD hκ).eq h) s

end IsSpotColour

end Canon.BarNatan.Cut

namespace Canon.LinkCobordism

open BarNatan LinkHomology VirtualTangleDiagram

/-- **Colours are kept outside discs** where colourings of the two fillings agree there. -/
theorem isKeptOutside_of_isSpotColour {κ : ∀ X : DrawnDiagram, PointColouring X.diagram}
    {S : ∀ X : DrawnDiagram, Finset (Fin X.diagram.numCrossings)}
    (hκ : ∀ X, IsColoured X.diagram (S X) (κ X))
    (h : ∀ {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram}
      (K : T.ColumnCut c r a b X.drawing Y.drawing), T.IsColumn c r a b → T.IsSliceAt a X.link →
        T.IsSliceAt b Y.link → ∃ G G', K.cut.IsSpotColour (κ X) G ∧
          K.cut'.IsSpotColour (κ Y) G' ∧ ∀ s, G (K.cut.outsideSpot s) =
            G' (Cut.outsideSpot' (i₀ := K.discHole) (fun _ => K.tangle_eq_of_ne) K.cut' s)) :
    IsKeptOutside κ := by
  intro L₀ L₁ T c r a b X Y K hcol hX hY s
  obtain ⟨G, G', hG, hG', hagree⟩ := h K hcol hX hY
  rw [hG.colour_spotPoint K.isPlanar X.drawing.isPlanar_ofLinkDiagram (hκ X),
    hG'.colour_spotPoint K.isPlanar' Y.drawing.isPlanar_ofLinkDiagram (hκ Y)]
  exact hagree s

end Canon.LinkCobordism

end
