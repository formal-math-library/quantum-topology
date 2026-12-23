import Canon.Other.Proofs.Lemmas.Manifold.Bistellar.Move
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Tetrahedra
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Vertex

/-!
# The star of a vertex of a triangulated three-manifold

The tetrahedra at a vertex are connected through triangles at it, and at a vertex of a boundary
triangle the link, read on the numbered vertices, is a disc: of Euler characteristic one.

## Main results

* `Canon.Triangulation.linkTriangles_geometricComplex`.
* `Canon.Triangulation.reflTransGen_starAdj_vertex`.
* `Canon.Triangulation.card_link_add_card_eq`.
-/

open Finset
open Canon.TriangleSurface (edges vertices degree)

namespace Canon.Triangulation

open Bistellar (StarAdj)

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M)

open scoped Classical in
/-- The link triangles of a vertex are the faces opposite it in the tetrahedra at it. -/
theorem linkTriangles_geometricComplex (v : Fin T.numVertices) :
    linkTriangles T.finite_faces_geometricComplex (unitVertex v) =
      ((T.tetraComplex.tets.filter (v ∈ ·)).image (·.erase v)).image (·.map unitVertex) := by
  rw [linkTriangles, T.topFaces_geometricComplex, filter_image, image_image, image_image]
  rw [filter_congr (q := (v ∈ ·)) fun s _ => mem_map' unitVertex]
  exact Finset.image_congr fun s _ => (map_erase ..).symm

open scoped Classical in
/-- The tetrahedra at a vertex are connected through triangles at it. -/
theorem reflTransGen_starAdj_vertex (hM : IsTopologicalManifoldWithBoundary 3 M)
    {v : Fin T.numVertices} {f g : Finset (Fin T.numVertices)} (hf : f ∈ T.tetraComplex.tets)
    (hg : g ∈ T.tetraComplex.tets) (hvf : v ∈ f) (hvg : v ∈ g) :
    Relation.ReflTransGen (StarAdj T.tetraComplex.tets {v}) f g := by
  have hK := T.finite_faces_geometricComplex
  have hvK : ({unitVertex v} : Finset (Fin T.numVertices → ℝ)) ∈ T.geometricComplex.faces :=
    ⟨{v}, T.complex.singleton_mem v, map_singleton _ _⟩
  have hconn : TriangleSurface.IsConnected (linkTriangles hK (unitVertex v)) := by
    rcases isDisc_linkTriangles_or_isSphere hK (hM.of_homeomorph T.spaceHomeo.symm) hvK with
      h | ⟨-, h, -⟩
    exacts [h.connected, h]
  have hmem : ∀ q, q ∈ linkTriangles hK (unitVertex v) ↔
      ∃ s ∈ T.tetraComplex.tets, v ∈ s ∧ (s.erase v).map unitVertex = q := fun q => by
    rw [T.linkTriangles_geometricComplex, image_image]
    simp [and_assoc]
  have hwalk := hconn.2 _ ((hmem _).2 ⟨f, hf, hvf, rfl⟩) _ ((hmem _).2 ⟨g, hg, hvg, rfl⟩)
  suffices h : ∀ p, Relation.ReflTransGen (TriangleSurface.Adj (linkTriangles hK (unitVertex v))
      fun _ => True) ((f.erase v).map unitVertex) p → ∀ u ∈ T.tetraComplex.tets, v ∈ u →
        (u.erase v).map unitVertex = p →
        Relation.ReflTransGen (StarAdj T.tetraComplex.tets {v}) f u from
    h _ hwalk g hg hvg rfl
  intro p hp
  induction hp with
  | refl =>
    intro u _ hvu hu
    rw [← insert_erase hvu, Finset.map_injective _ hu, insert_erase hvf]
  | @tail p q _ hpq ih =>
    obtain ⟨hp, -, e, he, -, hep, heq⟩ := hpq
    rintro u hu hvu rfl
    obtain ⟨r, hr, hvr, rfl⟩ := (hmem p).1 hp
    rcases eq_or_ne r u with rfl | hne
    · exact ih r hr hvr rfl
    obtain ⟨w, hw, rfl⟩ := subset_map_iff.1 hep
    have hw2 : w.card = 2 := (card_map _).symm.trans (TriangleSurface.mem_edges.1 he).1
    have hwu : w ⊆ u := (map_subset_map.1 heq).trans (erase_subset _ _)
    have hvw : v ∉ w := fun h => notMem_erase v r (hw h)
    have h3 : 3 ≤ (r ∩ u).card := by
      have h := card_le_card (show insert v w ⊆ r ∩ u from insert_subset (mem_inter.2 ⟨hvr, hvu⟩)
        (subset_inter (hw.trans (erase_subset _ _)) hwu))
      rwa [card_insert_of_notMem hvw, hw2] at h
    have hr4 := (T.mem_tets.1 hr).2
    have hu4 := (T.mem_tets.1 hu).2
    refine (ih r hr hvr rfl).tail ⟨hr, hu, singleton_subset_iff.2 hvr, singleton_subset_iff.2 hvu,
      le_antisymm ?_ h3⟩
    by_contra hlt
    have hsub : r ∩ u = r := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact hne (eq_of_subset_of_card_le (hsub ▸ inter_subset_right) (by omega))

open scoped Classical in
/-- At a vertex of a boundary triangle the link has one more vertex and triangle than edges. -/
theorem card_link_add_card_eq (hM : IsTopologicalManifoldWithBoundary 3 M)
    {v : Fin T.numVertices} {F : Finset (Fin T.numVertices)}
    (hF : T.tetraComplex.IsBoundaryTriangle F) (hvF : v ∈ F) :
    let L := (T.tetraComplex.tets.filter (v ∈ ·)).image (·.erase v)
    (L.biUnion id).card + L.card = (L.biUnion (powersetCard 2)).card + 1 := by
  intro L
  have hK := T.finite_faces_geometricComplex
  have hL : linkTriangles hK (unitVertex v) = L.image (·.map unitVertex) :=
    T.linkTriangles_geometricComplex v
  have hvK : ({unitVertex v} : Finset (Fin T.numVertices → ℝ)) ∈ T.geometricComplex.faces :=
    ⟨{v}, T.complex.singleton_mem v, map_singleton _ _⟩
  have hD : TriangleSurface.IsDisc (linkTriangles hK (unitVertex v)) := by
    refine (isDisc_linkTriangles_or_isSphere hK (hM.of_homeomorph T.spaceHomeo.symm) hvK
      ).resolve_right fun h => Finset.notMem_empty ((F.erase v).map unitVertex) (h.2.2.1 ▸ ?_)
    have hev : unitVertex v ∉ (F.erase v).map unitVertex := by simp
    obtain ⟨t, ht, hFt, -⟩ := (TetraComplex.mem_triangles _).1 hF.1
    refine mem_filter.2 ⟨TriangleSurface.mem_edges.2 ⟨?_, (t.erase v).map unitVertex, ?_,
      map_subset_map.2 (erase_subset_erase v hFt)⟩, ?_⟩
    · rw [card_map, card_erase_of_mem hvF, TetraComplex.card_of_mem_triangles hF.1]
    · rw [hL]
      exact mem_image_of_mem _ (mem_image_of_mem _ (mem_filter.2 ⟨ht, hFt hvF⟩))
    · rw [degree_linkTriangles hK hev,
        show insert (unitVertex v) ((F.erase v).map unitVertex) = F.map unitVertex by
          rw [← map_insert, insert_erase hvF]]
      exact T.degree_topFaces_map.trans hF.2
  have hV : vertices (linkTriangles hK (unitVertex v)) = (L.biUnion id).map unitVertex := by
    ext x
    simp [hL, vertices]
    grind
  have hE : edges (linkTriangles hK (unitVertex v)) =
      (L.biUnion (powersetCard 2)).map ⟨(·.map unitVertex), Finset.map_injective _⟩ := by
    simp only [hL, edges, image_biUnion, powersetCard_map]
    ext x
    simp
    grind
  have hχ := hD.eulerChar_eq
  rw [TriangleSurface.eulerChar, hV, hE, hL, card_map, card_map,
    card_image_of_injective _ (Finset.map_injective _)] at hχ
  omega

end Canon.Triangulation
