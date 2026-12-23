/-
Counting the link of a vertex in a subdivided gluing.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.DualSpineCharts

/-!
# The link of a vertex of a subdivided gluing, counted on the gluing

In the polyhedron of a subdivided gluing the triangles of the link of a vertex are the corners at
the vertex and its points are the edge ends there.  So when two triangles meet at each edge of the
link, twice its Euler characteristic is twice the number of ends less the number of corners.

## Main results

* `NormalSurfaces.two_mul_eulerChar_linkTriangles`: the count.
-/

open Equiv Finset Geometry Canon Canon.GluingSpines TetrahedralGluing

noncomputable section

namespace NormalSurfaces

variable {σ : Type} [Finite σ] (L : TetrahedralGluing σ) [Fintype (subdivision L).Vertices]
  [DecidableEq (subdivision L).Vertices] [DecidableEq ((subdivision L).Vertices → ℝ)]
  (hL : ∀ f, L.vertexMap f = 1) (v : (subdivision L).Vertices)

/-- The link triangles of a vertex in the polyhedron of the subdivision. -/
def linkSurface : Finset (Finset ((subdivision L).Vertices → ℝ)) :=
  linkTriangles (SpineModels.finite_faces_realise
    (subdivision L).simplicialComplex.toPreAbstractSimplicialComplex) (SpineModels.corner v)

include hL

/-- The triangles of the link are the corners at the vertex. -/
theorem card_linkTriangles :
    (linkSurface L v).card = Nat.card ((subdivision L).CornerAt v.1) := by
  classical
  let := Fintype.ofFinite σ
  let : Fintype ((subdivision L).CornerAt v.1) := Fintype.ofFinite _
  have hmem : ∀ c : (subdivision L).CornerAt v.1,
      SpineModels.corner v ∈ L.facetPoints c.1.1 := fun c =>
    mem_image.2 ⟨c.1.2, mem_univ _, congrArg SpineModels.corner (Subtype.ext c.2)⟩
  have hcard : ∀ z, (L.facetPoints z).card = 4 := fun z => by
    rw [facetPoints, card_image_of_injective _ (L.cornerPosition_injective hL z), card_univ,
      Fintype.card_fin]
  rw [Nat.card_eq_fintype_card, eq_comm, ← card_univ]
  refine Finset.card_bij (fun c _ => (L.facetPoints c.1.1).erase (SpineModels.corner v))
    (fun c _ => (mem_linkTriangles (SpineModels.finite_faces_realise _)).2
        ⟨notMem_erase _ _, ?_, ?_⟩) (fun c _ d _ h => ?_)
    fun t ht => ?_
  · rw [insert_erase (hmem c)]
    exact L.mem_faces_iff_facetPoints.2 ⟨⟨_, hmem c⟩, c.1.1, subset_rfl⟩
  · rw [card_erase_of_mem (hmem c), hcard]
  · have e := congrArg (insert (SpineModels.corner v)) h
    rw [insert_erase (hmem c), insert_erase (hmem d)] at e
    have e1 := L.facetPoints_injective hL e
    refine Subtype.ext (Prod.ext e1 ((L.cellLabels_eq hL (x := c.1.1) (y := d.1.1) ?_).1))
    exact c.2.trans d.2.symm
  · obtain ⟨hvt, hf, hc⟩ := (mem_linkTriangles (SpineModels.finite_faces_realise _)).1 ht
    obtain ⟨-, z, hz⟩ := L.mem_faces_iff_facetPoints.1 hf
    obtain ⟨i, -, hi⟩ := mem_image.1 (hz (mem_insert_self _ _))
    refine ⟨⟨(z, i), congrArg Subtype.val (SpineModels.corner_injective hi)⟩, mem_univ _, ?_⟩
    show (L.facetPoints z).erase _ = t
    rw [← eq_of_subset_of_card_le hz (by rw [hcard, card_insert_of_notMem hvt, hc]),
      erase_insert hvt]

/-- The points of the link are the edge ends at the vertex. -/
theorem card_vertices_linkTriangles :
    (TriangleSurface.vertices (linkSurface L v)).card =
      Nat.card ((subdivision L).EdgeFrom v.1) := by
  classical
  let := Fintype.ofFinite σ
  let : Fintype ((subdivision L).EdgeFrom v.1) := Fintype.ofFinite _
  have htail : ∀ w, (subdivision L).tail ((subdivision L).tail w) = (subdivision L).tail w :=
    (subdivision L).tail_tail
  have hrep : ∀ e : (subdivision L).EdgeFrom v.1, ∃ z i j, i ≠ j ∧
      (subdivision L).endPair (z, i, j) = e.1 ∧ (subdivision L).cornerClass (z, i) = v.1 := by
    rintro ⟨e, he, hne⟩
    obtain ⟨⟨z, i, j⟩, rfl⟩ := (subdivision L).exists_endPair e
    exact ⟨z, i, j, fun h => hne (by subst h; exact he), rfl, he⟩
  have hcard : ∀ z, (L.facetPoints z).card = 4 := fun z => by
    rw [facetPoints, card_image_of_injective _ (L.cornerPosition_injective hL z), card_univ,
      Fintype.card_fin]
  let far : (subdivision L).EdgeFrom v.1 → ((subdivision L).Vertices → ℝ) := fun e =>
    SpineModels.corner ⟨(subdivision L).tail ((subdivision L).reverse e.1), htail _⟩
  have hfar : ∀ e z i j, (subdivision L).endPair (z, i, j) = e.1 →
      far e = L.cornerPosition (z, j) := fun e z i j he =>
    congrArg SpineModels.corner (Subtype.ext (by rw [← he]; rfl))
  rw [Nat.card_eq_fintype_card, eq_comm, ← card_univ]
  refine Finset.card_bij (fun e _ => far e) (fun e _ => ?_) (fun d _ e _ h => ?_) fun w hw => ?_
  · obtain ⟨z, i, j, hij, he, hi⟩ := hrep e
    have hv : L.cornerPosition (z, i) = SpineModels.corner v :=
      congrArg SpineModels.corner (Subtype.ext hi)
    have hvz : SpineModels.corner v ∈ L.facetPoints z := hv ▸ mem_image_of_mem _ (mem_univ i)
    rw [hfar e z i j he]
    refine TriangleSurface.mem_vertices.2 ⟨(L.facetPoints z).erase (SpineModels.corner v),
      (mem_linkTriangles (SpineModels.finite_faces_realise _)).2
          ⟨notMem_erase _ _, ?_, by rw [card_erase_of_mem hvz, hcard]⟩,
      mem_erase.2 ⟨fun h => hij (L.cornerPosition_injective hL z (hv.trans h.symm)),
        mem_image_of_mem _ (mem_univ j)⟩⟩
    rw [insert_erase hvz]
    exact L.mem_faces_iff_facetPoints.2 ⟨⟨_, hvz⟩, z, subset_rfl⟩
  · obtain ⟨z, i, j, hij, he, hi⟩ := hrep d
    obtain ⟨z', i', j', hij', he', hi'⟩ := hrep e
    rw [hfar d z i j he, hfar e z' i' j' he', L.cornerPosition_eq_iff] at h
    obtain rfl := (L.cellLabels_eq hL (hi.trans hi'.symm)).1
    obtain rfl := (L.cellLabels_eq hL h).1
    exact Subtype.ext (he.symm.trans ((L.endPair_eq_of_cornerClass hL hij
      (hi.trans hi'.symm) h).trans he'))
  · obtain ⟨t, ht, hwt⟩ := TriangleSurface.mem_vertices.1 hw
    obtain ⟨hvt, hf, -⟩ := (mem_linkTriangles (SpineModels.finite_faces_realise _)).1 ht
    obtain ⟨-, z, hz⟩ := L.mem_faces_iff_facetPoints.1 hf
    obtain ⟨i, -, hi⟩ := mem_image.1 (hz (mem_insert_self _ _))
    obtain ⟨j, -, hj⟩ := mem_image.1 (hz (mem_insert_of_mem hwt))
    have hi' : (subdivision L).cornerClass (z, i) = v.1 :=
      congrArg Subtype.val (SpineModels.corner_injective hi)
    have hij : i ≠ j := fun h => hvt ((hi.symm.trans (h ▸ hj)) ▸ hwt)
    refine ⟨⟨(subdivision L).endPair (z, i, j), hi', fun h => hij ?_⟩, mem_univ _, ?_⟩
    · exact ((subdivision L).isVertexPair_iff_of_eq (x := (z, i, i)) (y := (z, i, j))
        (hi'.trans h.symm)).1 rfl
    · exact (hfar _ z i j rfl).trans hj

/-- When two triangles meet at each edge of the link of a vertex, twice the Euler characteristic
of the link is twice the number of edge ends at the vertex less the number of corners there. -/
theorem two_mul_eulerChar_linkTriangles
    (hdeg : ∀ e ∈ TriangleSurface.edges (linkSurface L v), TriangleSurface.degree (linkSurface L v)
        e = 2) :
    2 * TriangleSurface.eulerChar (linkSurface L v)
        = 2 * (Nat.card ((subdivision L).EdgeFrom v.1) : ℤ) -
      Nat.card ((subdivision L).CornerAt v.1) := by
  classical
  have h3 : ∀ t ∈ (linkSurface L v), t.card = 3 := fun t ht =>
      ((mem_linkTriangles (SpineModels.finite_faces_realise _)).1 ht).2.2
  have hsum := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := TriangleSurface.edges (linkSurface L v)) (t := (linkSurface L v)) (r := fun e t => e ⊆ t)
  have hbelow : ∀ t ∈ (linkSurface L v),
      ((TriangleSurface.edges (linkSurface L v)).bipartiteBelow (fun e t => e ⊆ t) t).card = 3 :=
          fun t ht => by
    rw [show (TriangleSurface.edges (linkSurface L v)).bipartiteBelow (fun e t => e ⊆ t) t =
        t.powersetCard 2 from Finset.ext fun e => by
      simp only [mem_bipartiteBelow, TriangleSurface.mem_edges, mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, t, ht, h.1⟩, h.1⟩⟩, card_powersetCard, h3 t ht]
    rfl
  rw [sum_congr rfl hbelow, sum_congr rfl (show ∀ e ∈ TriangleSurface.edges (linkSurface L v),
    ((linkSurface L v).bipartiteAbove (fun e t => e ⊆ t) e).card = 2 from hdeg), sum_const,
        sum_const,
    smul_eq_mul, smul_eq_mul] at hsum
  rw [TriangleSurface.eulerChar, card_vertices_linkTriangles L hL v,
    ← card_linkTriangles L hL v]
  omega

end NormalSurfaces

end
