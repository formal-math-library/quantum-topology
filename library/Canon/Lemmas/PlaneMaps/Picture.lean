/-
The picture in the plane of a drawing cut into layers.
-/
import Canon.CategoryTheory.Monoidal.Spherical.GraphPicture
import Canon.Lemmas.PlaneMaps.Names
import Mathlib.Topology.Connected.Basic

/-!
# The picture of a drawing

A drawing cut into layers is a figure in the plane. The ends of the `h`-th row are the points
`0 + h i, 1 + h i, 2 + h i, …`. Half way between two rows lies the piece of the layer, as a point,
and beside it the strands; all these points are joined by segments.

## Main definitions

* `CategoryTheory.PivotalCategoryB.picture`: the figure of a drawing in the plane.
* `CategoryTheory.PivotalCategoryB.vertexPoints`: its vertices.
* `CategoryTheory.PivotalCategoryB.edgeAt`: the edge through a point, as a subset of the sphere.
* `CategoryTheory.PivotalCategoryB.drawnVertices`: the vertices with names for their edges.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w t v u z

namespace CategoryTheory.PivotalCategoryB

/-- The figure of a layer between the heights `h` and `h + 1`: a piece at the point
`p + (h + 1 / 2) i` with `m` ends below and `n` above, among `a` strands below and `b` above. -/
def layerPicture (h p m n a b : ℕ) : Set ℂ :=
  {(⟨p, h + 1 / 2⟩ : ℂ)} ∪
    (⋃ i ∈ Set.Iio a, segment ℝ (⟨i, h⟩ : ℂ) ⟨midPlace p m i, h + 1 / 2⟩) ∪
    ⋃ i ∈ Set.Iio b, segment ℝ (⟨midPlace p n i, h + 1 / 2⟩ : ℂ) ⟨i, h + 1⟩

/-- The entries of a list with names. -/
theorem map_fst_mapIdx {A : Type t} {E : Type z} (a : List A) (f : ℕ → E) :
    (a.mapIdx fun j x => (x, f j)).map _root_.Prod.fst = a :=
  List.ext_getElem (by simp) (by simp)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {X : Type w} (K : X → SignedCoupon obj) {E : Type z}

/-- The figure of a drawing in the plane. -/
def picture {a : Drawings K} : ∀ {b : Drawings K}, (a ⟶ b) → Set ℂ
  | _, .nil => ∅
  | c, .cons (b := b) d l => picture d ∪ layerPicture d.length l.1.1.length
      (pieceDom K l.1.2.1).length (pieceCod K l.1.2.1).length (List.length b) (List.length c)

/-- The vertices of the figure. -/
def vertexPoints {a : Drawings K} : ∀ {b : Drawings K}, (a ⟶ b) → Set ℂ
  | _, .nil => ∅
  | _, .cons d l => vertexPoints d ∪
      {x | l.1.2.1.isLeft ∧ x = ⟨l.1.1.length, d.length + 1 / 2⟩}

/-- The vertices of a drawing, each end with the name of the point where it comes to the next
row. -/
def drawnVertices (name : ℂ → E) {a : Drawings K} :
    ∀ {b : Drawings K}, (a ⟶ b) → List (NamedVertex obj E)
  | _, .nil => []
  | _, .cons d ⟨(p, .inl v, _), _⟩ => drawnVertices name d ++
      [⟨v.1.mapIdx fun j x => (x, name ⟨p.length + j, d.length + 1⟩),
        v.2 ≫ eqToHom (congrArg (fun a => rowObj (endRow obj a)) (map_fst_mapIdx _ _).symm)⟩]
  | _, .cons d ⟨(_, .inr _, _), _⟩ => drawnVertices name d

/-- The edge through a point of a closed drawing, as a subset of the sphere. -/
def edgeAt (D : drawingRow K [] ⟶ drawingRow K []) (x : ℂ) : Set (OnePoint ℂ) :=
  (↑) '' connectedComponentIn (picture K D \ vertexPoints K D) x

variable [PivotalCategoryB C]

/-- A homeomorphism of the sphere carries the graph of one drawing to that of the other: the
figure to the figure, and at the vertices the ends in their cyclic order, along the edges to which
the edges are carried, and the vectors. -/
structure CarriesGraph (φ : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (D D' : drawingRow K [] ⟶ drawingRow K []) : Prop where
  /-- The figure is carried to the figure. -/
  image_picture : φ '' ((↑) '' picture K D) = (↑) '' picture K D'
  /-- The vertices are carried to the vertices. -/
  sameVertices : SameVertices K (drawnVertices K (fun x => φ '' edgeAt K D x) D)
    (drawnVertices K (edgeAt K D') D')

end CategoryTheory.PivotalCategoryB
