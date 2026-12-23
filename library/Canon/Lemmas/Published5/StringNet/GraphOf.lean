import Canon.BordismPresentation.StringNet.Graph

/-!
# Coloured graphs given by their data

## Main definitions

* `Published5.StringNet.numbered`: the data of a graph with named vertices and edges.
* `Published5.StringNet.graphOf`: the coloured graph with given data.
-/

open CategoryTheory MonoidalCategory
open BordismPresentation.StringNet
open scoped Manifold

universe s v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- The data of a coloured graph whose vertices and edges are the elements of two finite types,
which are numbered. -/
noncomputable abbrev numbered {V E : Type} [Fintype V] [Fintype E] (vertex : V → S)
    (edge : E → ℝ → S) (source target : E → V) (colour : E → C) (halfEdges : V → List (E × Bool))
    (vertexColour : ∀ v, 𝟙_ C ⟶ lineObj ((halfEdges v).map fun a => (colour a.1, a.2))) :
    GraphData C S where
  numVertices := Fintype.card V
  numEdges := Fintype.card E
  vertex i := vertex ((Fintype.equivFin V).symm i)
  edge j := edge ((Fintype.equivFin E).symm j)
  source j := Fintype.equivFin V (source ((Fintype.equivFin E).symm j))
  target j := Fintype.equivFin V (target ((Fintype.equivFin E).symm j))
  colour j := colour ((Fintype.equivFin E).symm j)
  halfEdges i := (halfEdges ((Fintype.equivFin V).symm i)).map
    fun a => (Fintype.equivFin E a.1, a.2)
  vertexColour i := vertexColour ((Fintype.equivFin V).symm i) ≫
    eqToHom (congrArg lineObj (by simp [Function.comp_def]))

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S}

/-- The coloured graph with given data, when there is one. -/
abbrev graphOf (D : GraphData C S) (h : ∃ G : ColouredGraph C σ U, G.toGraphData = D) :
    ColouredGraph C σ U where
  toGraphData := D
  vertex_injective := h.elim fun G hG => hG ▸ G.vertex_injective
  vertex_mem := h.elim fun G hG => hG ▸ G.vertex_mem
  isPLPath := h.elim fun G hG => hG ▸ G.isPLPath
  edge_zero := h.elim fun G hG => hG ▸ G.edge_zero
  edge_one := h.elim fun G hG => hG ▸ G.edge_one
  edge_injOn := h.elim fun G hG => hG ▸ G.edge_injOn
  edge_mem := h.elim fun G hG => hG ▸ G.edge_mem
  edge_disjoint := h.elim fun G hG => hG ▸ G.edge_disjoint
  nodup_halfEdges := h.elim fun G hG => hG ▸ G.nodup_halfEdges
  mem_halfEdges := h.elim fun G hG => hG ▸ G.mem_halfEdges
  star := h.elim fun G hG => hG ▸ G.star

end Published5.StringNet
