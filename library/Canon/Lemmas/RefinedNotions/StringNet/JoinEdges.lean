import Canon.Published5.StringNet.Join

/-!
# Edges and vertices of a composite graph

Two coloured graphs that meet only in ends of legs are composed by joining these legs. Every edge of
the two graphs is contained in one of the composite, and every vertex off the other graph is one of
the composite with the same half-edges.

## Main definitions

* `RefinedNotions.StringNet.joinEdge`: the edge of the composite that contains a given edge.

## Main results

* `RefinedNotions.StringNet.joinEdge_eq`, `edge_joinEdge`: the joined legs.
* `RefinedNotions.StringNet.edge_joinEdge_of_forall`: the other edges.
* `RefinedNotions.StringNet.exists_vertex_join`: the vertices.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {G₁ G₂ : ColouredGraph C σ U} (h : MeetAtLegs G₁ G₂)

open scoped Classical in
/-- The edge of the composite that contains an edge of the first graph, for `b = true`, or of the
second one. -/
noncomputable def joinEdge (b : Bool) (e : Fin (twoGraphs G₁ G₂ b).numEdges) :
    Fin h.join.numEdges :=
  Fintype.equivFin _ (place (legOf G₁ G₂) b e)

/-- It has the same colour. -/
theorem colour_joinEdge (b : Bool) (e : Fin (twoGraphs G₁ G₂ b).numEdges) :
    h.join.colour (joinEdge h b e) = (twoGraphs G₁ G₂ b).colour e := by
  refine Eq.trans ?_ (h.isJoint.colour_place b e)
  exact congrArg h.isJoint.drawing.colour (Equiv.symm_apply_apply _ _)

/-- **A leg of the first graph and the leg of the second one that starts where it ends** are in one
edge. -/
theorem joinEdge_eq {e₁ : Fin G₁.numEdges} {e₂ : Fin G₂.numEdges}
    (he : G₁.edge e₁ 1 = G₂.edge e₂ 0) : joinEdge h true e₁ = joinEdge h false e₂ :=
  congrArg _ ((h.isJoint.place_eq true ⟨(e₁, e₂), he⟩).trans
    (h.isJoint.place_eq false ⟨(e₁, e₂), he⟩).symm)

/-- This edge runs through the first leg and then through the second one. -/
theorem edge_joinEdge {e₁ : Fin G₁.numEdges} {e₂ : Fin G₂.numEdges}
    (he : G₁.edge e₁ 1 = G₂.edge e₂ 0) :
    h.join.edge (joinEdge h true e₁) = joinPath (G₁.edge e₁) (G₂.edge e₂) :=
  congrArg h.isJoint.drawing.edge ((Equiv.symm_apply_apply _ _).trans
    (h.isJoint.place_eq true ⟨(e₁, e₂), he⟩))

/-- The edges that are not joined stay. -/
theorem edge_joinEdge_of_forall (b : Bool) {e : Fin (twoGraphs G₁ G₂ b).numEdges}
    (he : ∀ i, legOf G₁ G₂ b i ≠ e) :
    h.join.edge (joinEdge h b e) = (twoGraphs G₁ G₂ b).edge e :=
  congrArg h.isJoint.drawing.edge ((Equiv.symm_apply_apply _ _).trans (place_of_forall he))

/-- **A vertex of one of the graphs off the other one** is a vertex of the composite with the same
half-edges. -/
theorem exists_vertex_join (b : Bool) {v : Fin (twoGraphs G₁ G₂ b).numVertices}
    (hv : (twoGraphs G₁ G₂ b).vertex v ∉ (twoGraphs G₁ G₂ !b).support) : ∃ w,
      h.join.vertex w = (twoGraphs G₁ G₂ b).vertex v ∧
        h.join.halfEdges w =
          ((twoGraphs G₁ G₂ b).halfEdges v).map (fun a => (joinEdge h b a.1, a.2)) ∧
            HEq (h.join.vertexColour w) ((twoGraphs G₁ G₂ b).vertexColour v) := by
  classical
  have hv' : ∀ i, endVertex (twoGraphs G₁ G₂ b).toGraphData (legOf G₁ G₂ b i) (!b) ≠ v := by
    rintro i rfl
    refine hv ?_
    cases b
    · exact .inl ⟨_, h.isJoint.vertex i⟩
    · exact .inl ⟨_, (h.isJoint.vertex i).symm⟩
  obtain ⟨w, hw⟩ := (Fintype.equivFin _).symm.surjective
    (⟨b, v, hv'⟩ : JoinVertex (twoGraphs G₁ G₂) (legOf G₁ G₂))
  refine ⟨w, congrArg h.isJoint.drawing.vertex hw, ?_, (comp_eqToHom_heq _ _).trans ?_⟩
  · change (h.isJoint.drawing.halfEdges ((Fintype.equivFin _).symm w)).map _ = _
    rw [hw]
    exact List.map_map
  · rw [hw]
    exact comp_eqToHom_heq _ _

end RefinedNotions.StringNet
