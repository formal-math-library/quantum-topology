/-
The graphs of the 3-cells of the cylinder over an extended surface.
-/
import Canon.CategoryTheory.Monoidal.Spherical.GraphEvaluation
import Canon.StringNet.ExtendedStateSpace
import Canon.StringNet.Loop

/-!
# The graphs of the prisms and tubes of a cylinder

The cylinder over an extended surface has a 3-cell over every 2-cell `f` of the surface: a prism, or
the tube over an embedded disc.  Its boundary is a sphere, cut into a copy of `f` at the bottom,
another one at the top and a vertical 2-cell over every side of `f`.  The graph dual to this
decomposition has a vertex in every 2-cell and a strand across every edge.  The longitude of a tube
is an arc from the vertex at the bottom to the one at the top; it lies over the marked point of the
disc and passes under the strand there.  The value of the graph is the local invariant of the
3-cell.

The vector at a vertex lies in the space of the ends around it, read clockwise from outside the
3-cell.

## Main definitions

* `TuraevViro.Cylinder.dualGraph`: the graph dual to the boundary of the 3-cell over a 2-cell.
* `TuraevViro.Cylinder.verticalGraph`: the graph that pairs the two sides of a vertical 2-cell.
* `TuraevViro.Cylinder.faceGraph`: the graph that pairs a 2-cell with the one turned over.
-/

universe w v u t

namespace TuraevViro.Cylinder

open CategoryTheory MonoidalCategory PivotalCategoryB StringDiagram Autonomous
open StringNet (walk leg boundaryWord discWord signed)

/-- An end of a strand or of an arc, coloured by an object of `C` or of its centre, true when it
leaves the vertex. -/
abbrev End (C : Type u) [Category.{v} C] [MonoidalCategory C] : Type max u v :=
  (C ⊕ Center C) × Bool

section Ends

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : StringNet.Orientation M)

/-- The end, at the vertex inside a 2-cell, of the strand across its side `d`, for the colours `X`
of the edges. -/
abbrev sideEnd (X : E → C) (d : D) : End C :=
  (.inl (X (M.edge d)), o.1 d)

/-- The end of the arc of a tube at the vertex inside a disc; an ordinary 2-cell has none. -/
def arcEnds : Option (Center C) → List (End C)
  | none => []
  | some y => [(.inr y, true)]

/-- The ends at the vertex inside the vertical 2-cell over the side `d`, clockwise: those of the
strands across the bottom edge, the vertical edge over the start of `d`, the top edge and the
vertical edge over the end of `d`.  The colours are `X` at the bottom, `X'` at the top and `a` over
the vertices. -/
abbrev verticalEnds (X : E → C) (a : V → C) (X' : E → C) (d : D) : List (End C) :=
  [(.inl (X (M.edge d)), !o.1 d), (.inl (a (M.vert d)), true), sideEnd M o X' d,
    (.inl (a (M.vert ((M.rot⁻¹ * M.flip) d))), false)]

/-- The ends opposite to those of a row, in the opposite order. -/
def oppositeEnds : List (End C) → List (End C)
  | [] => []
  | e :: a => oppositeEnds a ++ [(e.1, !e.2)]

end Ends

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The vectors at a vertex with the ends `a`. -/
abbrev VertexSpace (a : List (End C)) : Type v :=
  𝟙_ C ⟶ rowObj (endRow (colorObj C) a)

section Pairing

/-- The nested highest points over a row and the opposite one. -/
def nestedCaps : ∀ a : List (End C),
    drawingRow (crossingCoupons C) (a ++ oppositeEnds a) ⟶ drawingRow (crossingCoupons C) []
  | [] => 𝟙 _
  | e :: a => (eqToHom (congrArg (e :: ·) (List.append_assoc a (oppositeEnds a) _).symm) :
        drawingRow (crossingCoupons C) (e :: (a ++ (oppositeEnds a ++ [(e.1, !e.2)]))) ⟶
          drawingRow (crossingCoupons C) (e :: ((a ++ oppositeEnds a) ++ [(e.1, !e.2)]))) ≫
      (leftStrands [e]).map ((rightStrands [(e.1, !e.2)]).map (nestedCaps a)) ≫
        capRight (crossingCoupons C) e.1 e.2

/-- A part `d` of a graph with the ends `a`, closed by a vertex with the opposite ends. -/
def closeBy (a : List (End C))
    (d : drawingRow (crossingCoupons C) [] ⟶ drawingRow (crossingCoupons C) a)
    (ψ : VertexSpace (oppositeEnds a)) :
    drawingRow (crossingCoupons C) [] ⟶ drawingRow (crossingCoupons C) [] :=
  vertexLayer (crossingCoupons C) (oppositeEnds a) ψ ≫
    (rightStrands (oppositeEnds a)).map d ≫ nestedCaps a

variable [PivotalCategoryB C]

/-- The graph with two vertices and a strand between any two opposite ends. -/
def faceGraph (a : List (End C)) (φ : VertexSpace a) (ψ : VertexSpace (oppositeEnds a)) :
    ColoredSphereGraphWithArcs C :=
  Quot.mk _ (closeBy a (vertexLayer (crossingCoupons C) a φ) ψ)

end Pairing

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
  (o : StringNet.Orientation M)

section Word

/-- The object of an end of a strand. -/
def signedIso (x : C) : ∀ b : Bool, signed b x ≅ signedEnd (colorObj C) (.inl x, b)
  | true => Iso.refl x
  | false => Iso.refl (xᘁ : C)

/-- The product of the objects of a list of sides is the object of the row of their ends. -/
def wordIso (X : E → C) : ∀ l : List D,
    listObj (leg M o X) l ≅ rowObj (endRow (colorObj C) (l.map (sideEnd M o X)))
  | [] => Iso.refl _
  | d :: l => (signedIso (X (M.edge d)) (o.1 d) ⊗ᵢ wordIso X l) ≪≫
      (rowAppend [signedEnd (colorObj C) (sideEnd M o X d)]
        (endRow (colorObj C) (l.map (sideEnd M o X)))).symm

/-- The word of a 2-cell is the object of the row of the ends at the vertex inside it. -/
def discWordIso (X : E → C) (l : List D) : ∀ y : Option (Center C),
    discWord y (listObj (leg M o X) l) ≅
      rowObj (endRow (colorObj C) (arcEnds y ++ l.map (sideEnd M o X)))
  | none => wordIso M o X l
  | some y => whiskerLeftIso y.1 (wordIso M o X l) ≪≫
      (rowAppend [y.1] (endRow (colorObj C) (l.map (sideEnd M o X)))).symm

end Word

variable (X : E → C) (a : V → C) (X' : E → C)

/-- The vertex inside the vertical 2-cell over the side `d`: the strand across the vertical edge
over the start of `d` comes from the left and the one across the bottom edge from below; the one
across the top edge leaves upwards and the one across the vertical edge over the end of `d` to the
right. -/
def verticalVertex (d : D) (v : VertexSpace (verticalEnds M o X a X' d)) :
    drawingRow (crossingCoupons C) [(.inl (a (M.vert d)), false), sideEnd M o X d] ⟶
      drawingRow (crossingCoupons C)
        [sideEnd M o X' d, (.inl (a (M.vert ((M.rot⁻¹ * M.flip) d))), false)] :=
  (leftStrands [(.inl (a (M.vert d)), false), sideEnd M o X d]).map
      (vertexLayer (crossingCoupons C) (verticalEnds M o X a X' d) v) ≫
    (leftStrands [(.inl (a (M.vert d)), false)]).map
      ((rightStrands [(.inl (a (M.vert d)), true), sideEnd M o X' d,
        (.inl (a (M.vert ((M.rot⁻¹ * M.flip) d))), false)]).map
          (capRight (crossingCoupons C) (.inl (X (M.edge d))) (o.1 d))) ≫
    (rightStrands [sideEnd M o X' d, (.inl (a (M.vert ((M.rot⁻¹ * M.flip) d))), false)]).map
      (capRight (crossingCoupons C) (.inl (a (M.vert d))) false)

/-- The vertices inside the vertical 2-cells over `n` consecutive sides, from `d` on.  The strand
that leaves the last one to the right is joined to a strand that comes up there. -/
def verticalVertices (v : ∀ d, VertexSpace (verticalEnds M o X a X' d)) {x : C} :
    ∀ (n : ℕ) (d : D) (_ : a (M.vert ((⇑(M.rot⁻¹ * M.flip))^[n] d)) = x),
      drawingRow (crossingCoupons C) ((.inl (a (M.vert d)), false) ::
          ((List.iterate (⇑(M.rot⁻¹ * M.flip)) d n).map (sideEnd M o X) ++ [(.inl x, true)])) ⟶
        drawingRow (crossingCoupons C)
          ((List.iterate (⇑(M.rot⁻¹ * M.flip)) d n).map (sideEnd M o X'))
  | 0, _, h => drawingLayer (crossingCoupons C) [] (.inr (.inl (.inl x, false, true))) [] _ _
      (congrArg (fun z : C => ([(.inl z, false), (.inl x, true)] : List (End C))) h.symm) rfl
  | n + 1, d, h =>
    (rightStrands ((List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) d) n).map
        (sideEnd M o X) ++ [(.inl x, true)])).map (verticalVertex M o X a X' d (v d)) ≫
      (leftStrands [sideEnd M o X' d]).map (verticalVertices v n ((M.rot⁻¹ * M.flip) d) h)

/-- The arc of a tube passes under the strand, coloured by `x`, across the vertical edge over the
marked point.  In a prism there is no arc. -/
def arcCrossing (x : C) (l r : List (End C)) : ∀ y : Option (Center C),
    drawingRow (crossingCoupons C) ((.inl x, false) :: ((arcEnds y ++ l) ++ r)) ⟶
      drawingRow (crossingCoupons C) (arcEnds y ++ ((.inl x, false) :: (l ++ r)))
  | none => 𝟙 _
  | some y => (rightStrands (l ++ r)).map (crossLeft C y x false)

omit [RightRigidCategory C] in
/-- The ends at the vertex on the other side of a vertical 2-cell. -/
theorem verticalEnds_flip (d : D) : verticalEnds M o X a X' (M.flip d) =
    [sideEnd M o X d, (.inl (a (M.vert ((M.rot⁻¹ * M.flip) d))), true),
      (.inl (X' (M.edge d)), !o.1 d), (.inl (a (M.vert d)), false)] := by
  simp only [verticalEnds, sideEnd, M.edge_flip_eq, o.2, Bool.not_not,
    StringNet.vert_flip_eq_vert_next, StringNet.vert_next_flip]

/-- The vertices inside the two sides of a vertical 2-cell, over the darts `d` and `M.flip d`, with
a strand between any two ends across one edge. -/
def verticalPair (d : D) (v : VertexSpace (verticalEnds M o X a X' d))
    (w : VertexSpace (verticalEnds M o X a X' (M.flip d))) :
    drawingRow (crossingCoupons C) [] ⟶ drawingRow (crossingCoupons C) [] :=
  let x : C ⊕ Center C := .inl (a (M.vert d))
  let x' : C ⊕ Center C := .inl (a (M.vert ((M.rot⁻¹ * M.flip) d)))
  let z : C ⊕ Center C := .inl (X' (M.edge d))
  vertexLayer (crossingCoupons C) (verticalEnds M o X a X' (M.flip d)) w ≫
    drawingLayer (crossingCoupons C) [sideEnd M o X d] (.inl ⟨verticalEnds M o X a X' d, v⟩)
      [(x', true), (z, !o.1 d), (x, false)] _ _ (verticalEnds_flip M o X a X' d).symm rfl ≫
    (rightStrands [(x, true), (z, o.1 d), (x', false), (x', true), (z, !o.1 d), (x, false)]).map
      (capRight (crossingCoupons C) (.inl (X (M.edge d))) (o.1 d)) ≫
    (leftStrands [(x, true), (z, o.1 d)]).map ((rightStrands [(z, !o.1 d), (x, false)]).map
      (capRight (crossingCoupons C) x' false)) ≫
    (leftStrands [(x, true)]).map ((rightStrands [(x, false)]).map
      (capRight (crossingCoupons C) z (o.1 d))) ≫
    capRight (crossingCoupons C) x true

/-- The graph dual to the boundary of the 3-cell over a 2-cell with the first side `d`, without the
vertex at the top: the vertex at the bottom, with the vector `φ`, and around it the vertices inside
the vertical 2-cells, with the vectors `v`. -/
noncomputable def openDualGraph (y : Option (Center C)) (d : D)
    (φ : VertexSpace (arcEnds y ++ (walk M d).map (sideEnd M o X)))
    (v : ∀ d, VertexSpace (verticalEnds M o X a X' d)) :
    drawingRow (crossingCoupons C) [] ⟶
      drawingRow (crossingCoupons C) (arcEnds y ++ (walk M d).map (sideEnd M o X')) :=
  cupRight (crossingCoupons C) (.inl (a (M.vert d))) false ≫
    (leftStrands [(.inl (a (M.vert d)), false)]).map
      ((rightStrands [(.inl (a (M.vert d)), true)]).map (vertexLayer (crossingCoupons C) _ φ)) ≫
    arcCrossing (a (M.vert d)) ((walk M d).map (sideEnd M o X)) [(.inl (a (M.vert d)), true)] y ≫
    (leftStrands (arcEnds y)).map (verticalVertices M o X a X' v _ d
      (congrArg (fun d => a (M.vert d)) Function.iterate_minimalPeriod))

variable [PivotalCategoryB C]

/-- The graph that pairs the vectors of the two sides of a vertical 2-cell. -/
def verticalGraph (d : D) (v : VertexSpace (verticalEnds M o X a X' d))
    (w : VertexSpace (verticalEnds M o X a X' (M.flip d))) : ColoredSphereGraphWithArcs C :=
  Quot.mk _ (verticalPair M o X a X' d v w)

/-- The graph dual to the boundary of the 3-cell over a 2-cell with the first side `d`: the prism,
or the tube if the 2-cell is a disc coloured by `y`.  Its vertices have the vectors `φ` at the
bottom, `v d'` inside the vertical 2-cell over the side `d'` and `ψ` at the top. -/
noncomputable def dualGraph (y : Option (Center C)) (d : D)
    (φ : VertexSpace (arcEnds y ++ (walk M d).map (sideEnd M o X)))
    (v : ∀ d, VertexSpace (verticalEnds M o X a X' d))
    (ψ : VertexSpace (oppositeEnds (arcEnds y ++ (walk M d).map (sideEnd M o X')))) :
    ColoredSphereGraphWithArcs C :=
  Quot.mk _ (closeBy _ (openDualGraph M o X a X' y d φ v) ψ)

end TuraevViro.Cylinder
