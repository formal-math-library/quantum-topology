import Canon.Other.Proofs.Knot.Diagram.Drawing
import Canon.Other.Proofs.Knot.Cobordism.Category
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.DrawingPiece
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FillPiece
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FilledHole
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DrawnPlanar
import Canon.Other.Proofs.LinkHomology.BarNatan.Cut

/-!
# Tangle diagrams drawn in discs and their insertion

A tangle diagram drawn in a disc records its code with the places of its crossings, of its
numbered ends and of its circles. An insertion places two tangle diagrams with the same ends into
one picture outside their disc and names the two diagrams in the bigger disc so obtained.

## Main definitions

* `Canon.DrawnTangle`, `Canon.DrawnTangle.IsOver`: a tangle diagram with places, and the links
  of which it is the picture over a disc;
* `Canon.DrawnDiagram.asTangle`: a drawn link diagram as a tangle without ends;
* `Canon.DrawnTangle.Insertion`: two tangle diagrams placed in one outer picture.
-/

noncomputable section

open Set

namespace Canon

/-- The points of a link over a closed round disc: the tangle cut out of the link there. -/
def Link.imageOver (L : Link) (c : ℝ × ℝ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∈ L.image ∧ (x 0, x 1) ∈ roundDisc c r}

/-- A tangle diagram with `b` ends drawn in a based disc, that is a part of a link diagram bounded
inside a disc: the points of the tangle over the disc, whose vertical projection is the drawn
diagram, together with its code and the places of its crossings, of the ends at them, of its
numbered boundary points and of its circles. They are those of some link in general position over
some disc. The boundary points are numbered anticlockwise from the first, which marks the base
point.


-/
structure DrawnTangle (b : ℕ) where
  /-- The code. -/
  code : VirtualTangleDiagram b
  isPlanar : code.IsPlanar
  /-- The places of the crossings. -/
  point : Fin code.numCrossings → ℝ × ℝ
  /-- The four ends at each crossing. -/
  ends : Fin code.numCrossings → Fin 4 → PictureEnd
  /-- The ends on the boundary circle, anticlockwise. -/
  rim : Fin b → PictureEnd
  /-- The circles without crossings. -/
  circle : Fin code.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))
  /-- The points of the tangle, whose projection is the drawing. -/
  image : Set (EuclideanSpace ℝ (Fin 3))
  /-- The tangle and its places are those of some link in general position over some disc. -/
  isDrawn : ∃ (L : Link) (c : ℝ × ℝ) (r : ℝ),
    L.IsGeneric ∧ L.IsTangleIn c r code point ends rim circle ∧ image = L.imageOver c r

namespace DrawnTangle

variable {b : ℕ}

/-- The tangle diagram is the picture of the link over the disc of centre `c` and radius `r`. -/
def IsOver (W : DrawnTangle b) (L : Link) (c : ℝ × ℝ) (r : ℝ) : Prop :=
  L.IsTangleIn c r W.code W.point W.ends W.rim W.circle ∧ W.image = L.imageOver c r

end DrawnTangle

/-- Over a disc that holds the picture the tangle is the whole link. -/
theorem Link.imageOver_eq_image {L : Link} {c : ℝ × ℝ} {r : ℝ}
    (h : ∀ i s, L.shadow i s ∈ openRoundDisc c r) : L.imageOver c r = L.image := by
  refine Set.ext fun x => ⟨And.left, fun hx => ⟨hx, ?_⟩⟩
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
  have h' := h i s
  simp only [roundDisc, openRoundDisc, Link.shadow, mem_ofPred_eq] at h' ⊢
  linarith

/-- A drawn link diagram as a tangle diagram without boundary points, the picture of its link over
every disc that holds the picture. -/
def DrawnDiagram.asTangle (X : DrawnDiagram) : DrawnTangle 0 where
  code := VirtualTangleDiagram.ofLinkDiagram X.diagram
  isPlanar := X.drawing.isPlanar_ofLinkDiagram
  point := X.drawing.crossingPoint
  ends := X.drawing.slotEnd
  rim o := o.elim0
  circle := X.drawing.circleSet
  image := X.link.image
  isDrawn :=
    let ⟨r, hr, h⟩ := X.link.exists_openRoundDisc_shadow
    ⟨X.link, (0, 0), r, X.drawing.generic, X.drawing.isTangleIn_ofLinkDiagram hr h,
      (Link.imageOver_eq_image h).symm⟩

namespace DrawnTangle

variable {b l : ℕ}

/-- The pieces of a picture with one tangle and some crossings outside. -/
def pieces (W : DrawnTangle b) {N : ℕ} (positive : Fin N → Bool) :
    ∀ i, VirtualTangleDiagram ((Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) i) :=
  Fin.cases W.code fun x => crossingTangle (positive x)

theorem isPlanar_pieces (W : DrawnTangle b) {N : ℕ} (positive : Fin N → Bool) :
    ∀ i, (W.pieces positive i).IsPlanar :=
  Fin.cases W.isPlanar fun x => isPlanar_crossingTangle (positive x)

/-- Data showing that the tangle diagrams `W` and `W'` sit in a small disc inside two bigger
tangle diagrams `Z` and `Z'` that are otherwise equal. Over the disc of centre `c` and radius `r`
the drawn links `X` and `Y` have the pictures `W` and `W'`, over that of centre `c'` and radius
`r'` the pictures `Z` and `Z'`; between the discs both links are the same and leave one piece, a
planar arc diagram whose further holes are the crossings there; filled with those crossings and
with `W` it gives `Z`, with `W'` it gives `Z'`.


-/
structure Insertion (X Y : DrawnDiagram) (c c' : ℝ × ℝ) (r r' : ℝ) (W W' : DrawnTangle b)
    (Z Z' : DrawnTangle l) where
  /-- The number of crossings between the discs. -/
  numOutside : ℕ
  /-- Their places. -/
  outside : Fin numOutside → ℝ × ℝ
  /-- The ends at them. -/
  outsideEnds : Fin numOutside → Fin 4 → PictureEnd
  /-- The planar arc diagram. -/
  arcs : ArcCode (Fin.cons b fun _ => 4 : Fin (numOutside + 1) → ℕ) l
  /-- The circles between the discs. -/
  arcCircle : Fin arcs.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))
  isOver : W.IsOver X.link c r
  isOver' : W'.IsOver Y.link c r
  rim_eq : W'.rim = W.rim
  isOver_big : Z.IsOver X.link c' r'
  isOver_big' : Z'.IsOver Y.link c' r'
  rim_eq' : Z'.rim = Z.rim
  /-- Between the discs the two links are the same. -/
  agrees : ∀ x : EuclideanSpace ℝ (Fin 3),
    (x 0, x 1) ∈ roundDisc c' r' \ openRoundDisc c r → (x ∈ Y.link.image ↔ x ∈ X.link.image)
  isPiece : X.link.IsPiece ⟨c', r', Fin.cons (.disc c r) fun x => .crossing (outside x)⟩
    (Fin.cases W.rim outsideEnds) Z.rim arcCircle arcs.arc
  isPiece' : Y.link.IsPiece ⟨c', r', Fin.cons (.disc c r) fun x => .crossing (outside x)⟩
    (Fin.cases W'.rim outsideEnds) Z'.rim arcCircle arcs.arc
  /-- The diagram completing `W`. -/
  cut : BarNatan.Cut arcs (W.pieces fun x => (outsideEnds x 1).2) Z.code
  /-- The diagram completing `W'`. -/
  cut' : BarNatan.Cut arcs (W'.pieces fun x => (outsideEnds x 1).2) Z'.code
  point_crossing : ∀ x, Z.point (cut.crossing ⟨0, x⟩) = W.point x
  point_crossing' : ∀ x, Z'.point (cut'.crossing ⟨0, x⟩) = W'.point x
  point_outside : ∀ i x, Z.point (cut.crossing ⟨Fin.succ i, x⟩) = outside i
  point_outside' : ∀ i x, Z'.point (cut'.crossing ⟨Fin.succ i, x⟩) = outside i
  circle_eq : ∀ z, Z.circle (cut.circle z) =
    X.link.filledCircle (Fin.cases W.ends fun x _ => outsideEnds x) (Fin.cases W.rim outsideEnds) Z.rim
      arcCircle (Fin.cases W.circle fun _ a => Fin.elim0 a) (Equiv.sumAssoc _ _ _ z)
  circle_eq' : ∀ z, Z'.circle (cut'.circle z) =
    Y.link.filledCircle (Fin.cases W'.ends fun x _ => outsideEnds x) (Fin.cases W'.rim outsideEnds)
      Z'.rim arcCircle (Fin.cases W'.circle fun _ a => Fin.elim0 a) (Equiv.sumAssoc _ _ _ z)

end DrawnTangle

end Canon

end
