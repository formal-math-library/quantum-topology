import Canon.Lemmas.BordismPresentation.StringNet.Local.StarOrder

/-!
# The order of the half-edges at a vertex

The embedded graph and the orientation of the surface determine in which order a coloured graph
lists the half-edges at a vertex, up to the choice of the first one.

## Main results

* `Supplements.StringNet.isRotated_halfEdges`: two coloured graphs on one embedded graph list the
  half-edges at a vertex in the same cyclic order.
-/

namespace Supplements.StringNet

open CategoryTheory MonoidalCategory Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S}

/-- **The cyclic order of the half-edges is that of the surface.** Coloured graphs with the same
vertices, edges and edge colours list the half-edges at a vertex in the same cyclic order. -/
theorem isRotated_halfEdges {G G' : ColouredGraph C σ U}
    {E : Fin G.numVertices → List (Fin G.numEdges × Bool)}
    {c : ∀ v, 𝟙_ C ⟶ lineObj ((E v).map fun a => (G.colour a.1, a.2))}
    (h : G'.toGraphData = { G.toGraphData with halfEdges := E, vertexColour := c })
    (v : Fin G.numVertices) : E v ~r G.halfEdges v := by
  obtain ⟨hn, hmem, d, hd, hs⟩ : (E v).Nodup ∧
      (∀ a, a ∈ E v ↔ cond a.2 (G.source a.1 = v) (G.target a.1 = v)) ∧
      ∃ d : ℂ → S, IsEmbeddedDisc σ U d ∧
        ({ G.toGraphData with halfEdges := E, vertexColour := c } : GraphData C S).IsStar d
          unitSquare v ⟨1 / 2, 1 / 2⟩ ((List.range (E v).length).map fun i =>
            ⟨(i + 1 : ℝ) / ((E v).length + 1), 0⟩) := by
    have key : ∀ D : GraphData C S, G'.toGraphData = D → ∀ v : Fin D.numVertices,
        (D.halfEdges v).Nodup ∧
        (∀ a, a ∈ D.halfEdges v ↔ cond a.2 (D.source a.1 = v) (D.target a.1 = v)) ∧
        ∃ d : ℂ → S, IsEmbeddedDisc σ U d ∧ D.IsStar d unitSquare v ⟨1 / 2, 1 / 2⟩
          ((List.range (D.halfEdges v).length).map fun i =>
            ⟨(i + 1 : ℝ) / ((D.halfEdges v).length + 1), 0⟩) := by
      rintro _ rfl v
      exact ⟨G'.nodup_halfEdges v, G'.mem_halfEdges v, G'.star v⟩
    exact key _ h v
  classical
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
    comp_def] at hs
  -- the end of the leg of a half-edge
  set f : Fin G.numEdges × Bool → ℂ := fun a =>
    ⟨((E v).idxOf a + 1 : ℝ) / ((E v).length + 1), 0⟩ with hf
  have hE : (List.range (E v).length).map (fun i : ℕ =>
      (⟨(i + 1 : ℝ) / ((E v).length + 1), 0⟩ : ℂ)) = (E v).map f := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp [hf, hn.idxOf_getElem]
  have h₁ := isCcwList_bottom (E v).length
  rw [hE, IsCcwList, List.triplewise_map] at h₁
  rw [hE] at hs
  obtain ⟨hm, hfr, -, hv, hleg, huniq, hedge⟩ := hs
  have hiff : ∀ a, a ∈ E v ↔ a ∈ G.halfEdges v := fun a =>
    (hmem a).trans (G.mem_halfEdges v a).symm
  have h₂ : IsCcwList (⟨1 / 2, 1 / 2⟩ : ℂ) id ((G.halfEdges v).map f) := by
    refine isCcwList_of_isStar G hd (Q := unitSquare) (v := v)
      ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
      ⟨hm, fun z hz => hfr z ?_, by simp, hv, fun i a z ha hz => ?_, huniq, fun e t ht he => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
      exact List.mem_map_of_mem ((hiff a).2 ha)
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ((hiff a).2 (List.mem_of_getElem? ha))
      refine hleg j a z hj ?_
      rw [List.getElem?_map, ha] at hz
      rw [List.getElem?_map, hj]
      exact hz
    · obtain ⟨z, hz, hz'⟩ := hedge e t ht he
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
      exact ⟨_, List.mem_map_of_mem ((hiff a).1 ha), hz'⟩
  rw [IsCcwList, List.triplewise_map] at h₂
  exact IsCcwList.isRotated_of_mem_iff (pos := f) h₁ h₂ hn (G.nodup_halfEdges v) hiff

end Supplements.StringNet
