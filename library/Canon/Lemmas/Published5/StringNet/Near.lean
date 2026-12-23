import Canon.Lemmas.FurtherTheorems.AnnularNets.Agreement
import Canon.Lemmas.FurtherTheorems.AnnularNets.HeightMap
import Canon.Lemmas.Published5.StringNet.SurfaceEmbedding

/-!
# Graphs that agree near a point

## Main definitions

* `Published5.StringNet.AgreeNear`: two graphs agree near a point.

## Main results

* `Published5.StringNet.AgreeNear.image`: images under open maps.
* `Published5.StringNet.agreeOutside_of_near`: graphs that agree near all points, except for
  finitely many points that are no vertices, agree everywhere.
-/

open CategoryTheory MonoidalCategory Set Topology Filter
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

universe s t v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] {x : S} {G G' G'' : GraphData C S}

/-- Two graphs agree in a neighbourhood of a point. -/
def AgreeNear (x : S) (G G' : GraphData C S) : Prop :=
  ∃ N ∈ 𝓝 x, G.AgreeOutside G' Nᶜ

namespace AgreeNear

theorem symm (h : AgreeNear x G G') : AgreeNear x G' G :=
  let ⟨N, hN, h₁, h₂⟩ := h
  ⟨N, hN, h₂, h₁⟩

theorem trans (h : AgreeNear x G G') (h' : AgreeNear x G' G'') : AgreeNear x G G'' := by
  obtain ⟨N, hN, h⟩ := h
  obtain ⟨N', hN', h'⟩ := h'
  exact ⟨N ∩ N', inter_mem hN hN', AgreeOutside.trans
    (agreeOutside_mono (compl_subset_compl.2 inter_subset_left) h)
    (agreeOutside_mono (compl_subset_compl.2 inter_subset_right) h')⟩

/-- Graphs that agree outside a closed set agree near the points outside it. -/
theorem of_agreeOutside {K : Set S} (hK : IsClosed K) (h : G.AgreeOutside G' K) (hx : x ∉ K) :
    AgreeNear x G G' :=
  ⟨Kᶜ, hK.isOpen_compl.mem_nhds hx, by rwa [compl_compl]⟩

/-- A vertex of a graph is one of every graph that agrees with it near this point, with the same
colour. -/
theorem exists_vertex (h : AgreeNear x G' G) (v : Fin G.numVertices) (hv : G.vertex v = x) :
    ∃ w, G'.vertex w = x ∧ ∃ he : G.ends v = G'.ends w,
      G.vertexColour v ≫ eqToHom (congrArg lineObj he) = G'.vertexColour w := by
  obtain ⟨N, hN, -, h⟩ := h
  obtain ⟨w, hw, he, hc, -⟩ := h.2 v fun h => h (hv ▸ mem_of_mem_nhds hN)
  exact ⟨w, hw.trans hv, he, hc⟩

theorem mem_range (h : AgreeNear x G G') (hx : x ∈ range G.vertex) : x ∈ range G'.vertex :=
  let ⟨v, hv⟩ := hx
  let ⟨w, hw, _⟩ := h.symm.exists_vertex v hv
  ⟨w, hw⟩

/-- Graphs that agree near a point have images that do so under open maps. -/
theorem image {T : Type t} [TopologicalSpace T] {φ : S → T} (hφ : IsOpenMap φ)
    (hi : Function.Injective φ) (h : AgreeNear x G G') :
    AgreeNear (φ x) (mapData φ G) (mapData φ G') := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨φ '' N, hφ.image_mem_nhds hN, agreeOutside_mono ?_ (agreeOutside_image h)⟩
  rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, e⟩
  exact hy (hi e ▸ hz)

end AgreeNear

variable [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {U U' : Set S}

/-- Graphs agree near the points that are on neither of them. -/
theorem agreeNear_of_notMem (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U')
    (h : x ∉ G.support) (h' : x ∉ G'.support) : AgreeNear x G.toGraphData G'.toGraphData :=
  have := σ.t2Space
  .of_agreeOutside ((isClosed_support G).union (isClosed_support G'))
    (agreeOutside_of_support_subset subset_union_left subset_union_right) fun hx => hx.elim h h'

/-- A point of a graph is one of every graph that agrees with it near this point. -/
theorem AgreeNear.mem_support {G : ColouredGraph C σ U} {G' : ColouredGraph C σ U'}
    (h : AgreeNear x G.toGraphData G'.toGraphData) (hx : x ∈ G.support) : x ∈ G'.support := by
  obtain ⟨N, hN, h⟩ := h
  exact support_sdiff_subset isOpen_interior.isClosed_compl
    (agreeOutside_mono (compl_subset_compl.2 interior_subset) h).1
      ⟨hx, not_not_intro (mem_interior_iff_mem_nhds.2 hN)⟩

/-- **Graphs that agree near all points agree**, and finitely many points that are no vertices do
not matter. -/
theorem agreeOutside_of_near (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U') {F : Set S}
    (hF : F.Finite) (hv : ∀ x ∈ F, x ∉ range G.vertex) (hv' : ∀ x ∈ F, x ∉ range G'.vertex)
    (h : ∀ x ∉ F, AgreeNear x G.toGraphData G'.toGraphData) : G.AgreeOutside G'.toGraphData ∅ :=
  have := σ.t2Space
  agreeOutside_of_finite G G' hF (disjoint_left.2 fun {x} => hv x)
    (disjoint_left.2 fun {x} => hv' x)
    (agreeOutside_of_local G G' fun x hx => h x fun hxF => hx (.inr hxF))

end Published5.StringNet
