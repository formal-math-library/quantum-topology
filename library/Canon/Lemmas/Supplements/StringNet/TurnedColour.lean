import Canon.Lemmas.Supplements.StringNet.Turned

/-!
# Other half-edges first and other colours at the vertices

A coloured graph stays one when the half-edges at its vertices are listed from other ones, whatever
colours the vertices are given.

## Main results

* `Supplements.StringNet.exists_turnGraph`: the graph.
-/

namespace Supplements.StringNet

open CategoryTheory MonoidalCategory
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}

/-- **The half-edges at the vertices may be listed from others**, with any colours of the
vertices. -/
theorem exists_turnGraph (G : ColouredGraph C σ U) (n : Fin G.numVertices → ℕ)
    (c : ∀ v, 𝟙_ C ⟶ lineObj (((G.halfEdges v).rotate (n v)).map fun a => (G.colour a.1, a.2))) :
    ∃ G' : ColouredGraph C σ U, G'.toGraphData =
      { G.toGraphData with
        halfEdges := fun v => (G.halfEdges v).rotate (n v)
        vertexColour := c } :=
  ⟨{ turnGraph G n with vertexColour := c }, rfl⟩

end Supplements.StringNet
