import Canon.Lemmas.Published5.StringNet.StackNear
import Canon.Published5.StringNet.Insertion

/-!
# A composite of a graph on a surface with graphs on annuli near a point

On each collar the composite is below the middle height the graph on the annulus squeezed downwards.
Elsewhere it is the graph on the surface pushed away from the circles. At the middle height it has
only points of the legs that are joined, and no vertex.

## Main results

* `Published5.StringNet.Collars.insertion_near_pushed`, `insertion_near_collar`: the two parts.
* `Published5.StringNet.Collars.insertion_vertex_ne`: no vertices at the middle height.
* `Published5.StringNet.Collars.exists_of_mem_insertion`: the points at the middle height.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

universe s v u

namespace Published5.StringNet.Collars

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {A : Type} [Fintype A] (c : Collars σ A) {V W : A → CircleValue C}
  (Γ : GraphWithLegs σ c.interior (c.value V)) (F : ∀ a, AnnulusGraph (V a) (W a))

/-- The loose ends of the pushed graph. -/
theorem mem_pushedGraph {a : A} {p : ℝ × C} (hp : p ∈ (V a).points) :
    c.map a (proj ⟨p.1, 1 / 2⟩) ∈ (c.pushedGraph Γ).support := by
  obtain ⟨e, -, -, he⟩ := c.exists_looseEnd Γ hp
  rw [pushedGraph, support_mapData]
  refine ⟨_, edge_mem_support Γ.toGraphData e ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [he, c.shift_map]
  exact congrArg (c.map a) (Prod.ext rfl (show max (-1 : ℝ) ((-1 + 3) / 4) = 1 / 2 by norm_num))

/-- On one collar the graphs on the collars are the one on this collar. -/
theorem collarGraph_near (a : A) (y : Cylinder) : AgreeNear (c.map a y)
    (c.collarGraph F).toGraphData (mapData (c.map a) (lowerGraph (F a)).toGraphData) :=
  .of_agreeOutside ((c.isSurfaceEmbedding a).isOpenMap.isOpen_range.isClosed_compl)
    (familyUnion_agreeOutside (fun a => imageGraph (c.isSurfaceEmbedding a)
      (fun y _ => mem_range_self y) (lowerGraph (F a))) c.disjoint a) fun h => h ⟨y, rfl⟩

/-- The points of the graphs on one collar. -/
theorem map_mem_collarGraph {a : A} {y : Cylinder} :
    c.map a y ∈ (c.collarGraph F).support ↔ y ∈ (lowerGraph (F a)).support := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨b, z, hz, e⟩ := c.exists_of_mem_collarGraph F h
    obtain ⟨rfl, rfl⟩ := c.eq_of_map_eq e
    exact hz
  · refine support_sdiff_subset isClosed_empty (occursOutside_familyUnion (fun a => imageGraph
      (c.isSurfaceEmbedding a) (fun y _ => mem_range_self y) (lowerGraph (F a))) c.disjoint a ∅)
        ⟨?_, notMem_empty _⟩
    rw [support_mapData]
    exact mem_image_of_mem _ h

/-- **Away from the lower halves of the collars** the composite is the graph on the surface. -/
theorem insertion_near_pushed {x : S} (hx : ∀ a y, c.map a y = x → 1 / 2 < y.2) :
    AgreeNear x (collarInsertion Γ F).toGraphData (c.pushedGraph Γ).toGraphData :=
  have := σ.t2Space
  .of_agreeOutside (isClosed_support (c.collarGraph F)) (c.meetAtLegs Γ F).join_agreeOutside_left
    fun h => by
      obtain ⟨a, y, hy, rfl⟩ := c.exists_of_mem_collarGraph F h
      exact (height_of_mem_lowerGraph (F a) hy).1.not_gt (hx a y rfl)

/-- **On the lower half of a collar** the composite is the graph on the annulus. -/
theorem insertion_near_collar {a : A} {y : Cylinder} (hy : y.2 < 1 / 2) : AgreeNear (c.map a y)
    (collarInsertion Γ F).toGraphData (mapData (c.map a) (lowerGraph (F a)).toGraphData) :=
  have := σ.t2Space
  (AgreeNear.of_agreeOutside (isClosed_support (c.pushedGraph Γ))
    (c.meetAtLegs Γ F).join_agreeOutside_right fun h =>
      (c.height_of_mem_pushedGraph Γ h).1.not_gt hy).trans (c.collarGraph_near F a y)

/-- At the middle height of a collar the composite has only points of the legs that are joined. -/
theorem exists_of_mem_insertion {a : A} {y : Cylinder}
    (hy : c.map a y ∈ (collarInsertion Γ F).support) (h : y.2 = 1 / 2) :
    ∃ p ∈ (V a).points, y = proj ⟨p.1, 1 / 2⟩ :=
  ((c.meetAtLegs Γ F).support_join_subset hy).elim
    (fun hy => (c.height_of_mem_pushedGraph Γ hy).2 h) fun hy =>
      (height_of_mem_lowerGraph (F a) ((c.map_mem_collarGraph F).1 hy)).2 h

/-- The composite has no vertex at the middle height of a collar. -/
theorem insertion_vertex_ne {a : A} {y : Cylinder} (h : y.2 = 1 / 2) :
    c.map a y ∉ range (collarInsertion Γ F).vertex := by
  rintro ⟨v, hv⟩
  obtain ⟨p, hp, rfl⟩ := c.exists_of_mem_insertion Γ F (.inl ⟨v, hv⟩) h
  exact (c.meetAtLegs Γ F).vertex_join_notMem v
    ((hv : (c.meetAtLegs Γ F).join.vertex v = _).symm ▸ c.mem_pushedGraph Γ hp)
    ((hv : (c.meetAtLegs Γ F).join.vertex v = _).symm ▸
      (c.map_mem_collarGraph F).2 (mem_lowerGraph (F a) hp))

end Published5.StringNet.Collars
