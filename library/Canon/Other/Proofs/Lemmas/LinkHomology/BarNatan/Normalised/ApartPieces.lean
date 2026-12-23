import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CutSupport
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.OuterPicture
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ColumnMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.HeldMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.Determined

/-!
# Colourings determined outside two discs apart

A drawn diagram cut along an outer picture may be an end of a column over a disc apart from the
first disc of the picture. The two pieces share no crossing and no free circle, so a coloured
state is determined by its colours outside both.

## Main results

* `Canon.LinkDiagram.Drawing.eq_of_agree_outside_disjoint`;
* `Canon.OuterPicture.Section.eq_of_agree_outside_apart`,
  `Canon.OuterPicture.Section.eq_of_agree_outside_apart'`.
-/

noncomputable section

open Set Sum

namespace Canon

open BarNatan LinkHomology
open VirtualTangleDiagram (ofLinkDiagram)

namespace LinkDiagram.Drawing

variable {D : LinkDiagram} {L : Link} (V : D.Drawing L) {d d' : ℕ} {k : Fin d → ℕ}
  {k' : Fin d' → ℕ} {A : ArcCode k 0} {A' : ArcCode k' 0}
  {T : ∀ i, VirtualTangleDiagram (k i)} {T' : ∀ i, VirtualTangleDiagram (k' i)}
  {c : Cut A T (ofLinkDiagram D)} {c' : Cut A' T' (ofLinkDiagram D)}
  {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar} {i₀ : Fin d} {j₀ : Fin d'}
  {S S' : Finset (Fin D.numCrossings)} {κ μ : PointColouring D}

/-- **Coloured states that agree outside pieces of two cuts are equal**, if the fillings of the
pieces lie over disjoint holes. -/
theorem eq_of_agree_outside_disjoint (hκ : IsColoured D S κ) (hμ : IsColoured D S' μ)
    (h : ∀ s : A.FillSpot fun i => {_w : (T i).Spot // i ≠ i₀},
      κ (c.spotPoint hT (c.outsideSpot s)) = μ (c.spotPoint hT (c.outsideSpot s)))
    (h' : ∀ s : A'.FillSpot fun i => {_w : (T' i).Spot // i ≠ j₀},
      κ (c'.spotPoint hT' (c'.outsideSpot s)) = μ (c'.spotPoint hT' (c'.outsideSpot s)))
    {H H' : PictureHole} {e : Fin (k i₀) → PictureEnd} {e' : Fin (k' j₀) → PictureEnd}
    {point : Fin (T i₀).numCrossings → ℝ × ℝ} {point' : Fin (T' j₀).numCrossings → ℝ × ℝ}
    {ends : Fin (T i₀).numCrossings → Fin 4 → PictureEnd}
    {ends' : Fin (T' j₀).numCrossings → Fin 4 → PictureEnd}
    {circle : Fin (T i₀).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    {circle' : Fin (T' j₀).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hdisj : Disjoint H.carrier H'.carrier) (he : L.IsHoleList H e) (he' : L.IsHoleList H' e')
    (hfill : L.IsFilling H e (T i₀) point ends circle)
    (hfill' : L.IsFilling H' e' (T' j₀) point' ends' circle')
    (hpoint : ∀ x, V.crossingPoint (c.crossing ⟨i₀, x⟩) = point x)
    (hpoint' : ∀ x, V.crossingPoint (c'.crossing ⟨j₀, x⟩) = point' x)
    (hcircle : ∀ f, V.circleSet (c.circle (inl (inr ⟨i₀, f⟩))) = circle f)
    (hcircle' : ∀ f, V.circleSet (c'.circle (inl (inr ⟨j₀, f⟩))) = circle' f) : κ = μ := by
  obtain ⟨hcross, -, hfree⟩ := hfill.shadow_mem_carrier he
  obtain ⟨hcross', -, hfree'⟩ := hfill'.shadow_mem_carrier he'
  refine Cut.eq_of_agree_outside_pair V.isPlanar_ofLinkDiagram hκ hμ h h'
    (fun a b hab => ?_) fun f g hfg => ?_
  · exact disjoint_left.1 hdisj (hcross a)
      ((hpoint a).symm.trans ((congrArg V.crossingPoint hab).trans (hpoint' b)) ▸ hcross' b)
  · exact disjoint_left.1 hdisj (hfree f _ (hcircle f).symm)
      (hfree' g _ ((hcircle' g).symm.trans (congrArg V.circleSet hfg).symm))

end LinkDiagram.Drawing

namespace OuterPicture.Section

variable {n : ℕ} {P : OuterPicture n} {c x : ℝ × ℝ} {r ρ r' a b : ℝ} {W X Y : DrawnDiagram}
  {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {C C' : (ofLinkDiagram X.diagram).Layer 0}
  {l m : PointColouring X.diagram}

/-- Coloured states of a diagram at the start of a column are equal if they agree outside the
column's disc and outside a disc apart from it. -/
theorem eq_of_agree_outside_apart (S : P.Section c r ρ X)
    (K : T.ColumnCut x r' a b X.drawing Y.drawing)
    (hdisj : Disjoint (roundDisc x r') (roundDisc c r))
    (hl : IsColoured X.diagram C.1 l) (hm : IsColoured X.diagram C'.1 m)
    (h : ∀ sp : P.code.FillSpot fun i => {_w : (S.tangle i).Spot // i ≠ 0},
      l (S.cut.cut.spotPoint S.isPlanar_tangle (S.cut.cut.outsideSpot sp)) =
        m (S.cut.cut.spotPoint S.isPlanar_tangle (S.cut.cut.outsideSpot sp)))
    (h' : ∀ sp : K.code.FillSpot fun i => {_w : (K.tangle i).Spot // i ≠ K.discHole},
      l (K.cut.spotPoint K.isPlanar (K.cut.outsideSpot sp)) =
        m (K.cut.spotPoint K.isPlanar (K.cut.outsideSpot sp))) : l = m :=
  X.drawing.eq_of_agree_outside_disjoint hl hm h h'
    (by simpa [PictureHole.carrier, PictureRegion.ofDisc] using hdisj.symm)
    (S.fits.isPiece.isHoleList 0) (K.isPiece.isHoleList K.discHole)
    (S.fits.parts S.filling 0).isFilling (K.isFilling K.discHole)
    (S.cut.crossingPoint_cut 0) (K.crossingPoint_cut K.discHole)
    (fun _ => S.cut.circle_cut _) fun _ => K.circleSet_cut _

/-- Coloured states of a diagram at the end of a column are equal if they agree outside the
column's disc and outside a disc apart from it. -/
theorem eq_of_agree_outside_apart' (S : P.Section c r ρ X)
    (K : T.ColumnCut x r' a b W.drawing X.drawing)
    (hdisj : Disjoint (roundDisc x r') (roundDisc c r))
    (hl : IsColoured X.diagram C.1 l) (hm : IsColoured X.diagram C'.1 m)
    (h : ∀ sp : P.code.FillSpot fun i => {_w : (S.tangle i).Spot // i ≠ 0},
      l (S.cut.cut.spotPoint S.isPlanar_tangle (S.cut.cut.outsideSpot sp)) =
        m (S.cut.cut.spotPoint S.isPlanar_tangle (S.cut.cut.outsideSpot sp)))
    (h' : ∀ sp : K.code.FillSpot fun i => {_w : (K.tangle' i).Spot // i ≠ K.discHole},
      l (K.cut'.spotPoint K.isPlanar' (K.cut'.outsideSpot sp)) =
        m (K.cut'.spotPoint K.isPlanar' (K.cut'.outsideSpot sp))) : l = m :=
  X.drawing.eq_of_agree_outside_disjoint hl hm h h'
    (by simpa [PictureHole.carrier, PictureRegion.ofDisc, PictureRegion.map, PictureHole.map]
      using hdisj.symm)
    (S.fits.isPiece.isHoleList 0) (K.isPiece'.isHoleList K.discHole)
    (S.fits.parts S.filling 0).isFilling (K.isFilling' K.discHole)
    (S.cut.crossingPoint_cut 0) (K.crossingPoint_cut' K.discHole)
    (fun _ => S.cut.circle_cut _) fun _ => K.circleSet_cut' _

end OuterPicture.Section

end Canon

end
