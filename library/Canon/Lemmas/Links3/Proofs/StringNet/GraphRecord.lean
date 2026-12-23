import Canon.BordismPresentation.StringNet.Graph
import Canon.Other.Proofs.QuantumInvariant.StringNet.Graph

/-!
# The data of coloured graphs without legs

The proofs about string nets use coloured graphs with legs, edges that end at a boundary point.  In
the official data of a graph every edge ends at a vertex.  So the official data is the data of the
proofs without legs, and all of it if there are no boundary points.

## Main definitions and results

* `Published3.Links.GraphRecord.officialEquiv`: the data of graphs without legs is the official one.
* `Published3.Links.GraphRecord.bijective_ofOfficial`: without boundary points they are the same.
-/

open CategoryTheory MonoidalCategory Function
open BordismPresentation.StringNet (GraphData lineObj)
open Canon (endsObject)
open Canon.StringNet (BoundaryValue)

universe s v u

namespace Published3.Links.GraphRecord

variable {S : Type s} {C : Type u} [Category.{v} C]

/-- A morphism carried along an equality of objects and back. -/
theorem comp_eqToHom_comp_eqToHom {X Y Z : C} (φ : X ⟶ Y) (h : Y = Z) (h' : Z = Y) :
    (φ ≫ eqToHom h) ≫ eqToHom h' = φ := by
  simp

variable [MonoidalCategory C] [RightRigidCategory C] {B : BoundaryValue S C}

/-- The products of the colours of a line in the two conventions. -/
theorem endsObject_id : ∀ L : List (C × Bool), endsObject id L = lineObj L
  | [] => rfl
  | (X, true) :: L => congrArg (X ⊗ ·) (endsObject_id L)
  | (X, false) :: L => congrArg (Xᘁ ⊗ ·) (endsObject_id L)

/-- The data of a coloured graph as official data, if all edges end at vertices. -/
def toOfficial (G : Canon.StringNet.GraphData B) (hG : ∀ e, (G.target e).isLeft) :
    GraphData C S where
  numVertices := G.numVertices
  numEdges := G.numEdges
  vertex := G.vertex
  edge := G.edge
  source := G.source
  target e := (G.target e).getLeft (hG e)
  colour := G.colour
  halfEdges := G.halfEdges
  vertexColour v := G.vertexColour v ≫ eqToHom (endsObject_id (G.ends v))

/-- Official data as the data of a graph without legs. -/
def ofOfficial (G : GraphData C S) : Canon.StringNet.GraphData B where
  numVertices := G.numVertices
  numEdges := G.numEdges
  vertex := G.vertex
  edge := G.edge
  source := G.source
  target e := .inl (G.target e)
  colour := G.colour
  halfEdges := G.halfEdges
  vertexColour v := G.vertexColour v ≫ eqToHom (endsObject_id (G.ends v)).symm

/-- **The data of graphs without legs** is the official data. -/
def officialEquiv :
    {G : Canon.StringNet.GraphData B // ∀ e, (G.target e).isLeft} ≃ GraphData C S where
  toFun G := toOfficial G.1 G.2
  invFun G := ⟨ofOfficial G, fun _ => rfl⟩
  left_inv G := by
    obtain ⟨⟨n, m, p, γ, s, t, c, h, φ⟩, hG⟩ := G
    simp only [ofOfficial, toOfficial, Subtype.mk.injEq, Canon.StringNet.GraphData.mk.injEq,
      heq_eq_eq, true_and]
    exact ⟨funext fun e => Sum.inl_getLeft _ _, funext fun v => comp_eqToHom_comp_eqToHom ..⟩
  right_inv G := by
    obtain ⟨n, m, p, γ, s, t, c, h, φ⟩ := G
    simp only [ofOfficial, toOfficial, GraphData.mk.injEq, heq_eq_eq, true_and]
    exact ⟨rfl, funext fun v => comp_eqToHom_comp_eqToHom ..⟩

/-- **Without boundary points** the data of a graph is the official data. -/
theorem bijective_ofOfficial (hB : B.size = 0) :
    Bijective (ofOfficial : GraphData C S → Canon.StringNet.GraphData B) := by
  have : IsEmpty (Fin B.size) := by
    rw [hB]
    infer_instance
  refine ⟨fun G G' h => officialEquiv.symm.injective (Subtype.ext h), fun G => ?_⟩
  have hG (e : Fin G.numEdges) : (G.target e).isLeft := by
    rcases G.target e with v | b
    exacts [rfl, isEmptyElim b]
  exact ⟨toOfficial G hG, congrArg Subtype.val (officialEquiv.symm_apply_apply ⟨G, hG⟩)⟩

end Published3.Links.GraphRecord
