/-
Triangulations of topological 3-manifolds are combinatorial manifolds.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.LevelSphere
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ManifoldComplex
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Cells.SimplexCells
import Canon.Lemmas.SimplicialComplex.BasisRealization
import Canon.Topology.PiecewiseLinear.PiecewiseLinearManifold
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.SphereLinks
import Canon.Triangulation.Basic

/-!
# A triangulated 3-manifold is a combinatorial manifold

The space opposite a vertex of a finite complex whose space is a topological 3-manifold with
boundary consists of a disc or a sphere of triangles, hence is a piecewise-linear ball or sphere.
So the complex is a combinatorial 3-manifold with boundary, in whatever coordinates.

## Main results

* `ShortProofs.TuraevViroExtended.isCombinatorialManifoldWithBoundary_of_topological`
* `ShortProofs.TuraevViroExtended.isCombinatorialManifoldWithBoundary_onFinsupp`
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends HandleCalculus
open StandardSimplex (verts affineIndependent_verts)

namespace ShortProofs.TuraevViroExtended

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : SimplicialComplex ℝ E}

/-- The polyhedron of the link of a vertex in a triangulated 3-manifold is covered by the
triangles opposite the vertex. -/
theorem space_link_eq_biUnion_linkTriangles (hK : K.faces.Finite)
    (hM : IsTopologicalManifoldWithBoundary 3 K.space) (v : E) :
    (K.link {v}).space = ⋃ q ∈ linkTriangles hK v, convexHull ℝ (q : Set E) := by
  refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun q hq => ?_)
  · obtain ⟨t, ⟨-, hd, htv⟩, hxt⟩ := mem_space_iff.1 hx
    obtain ⟨a, ha, hta⟩ := exists_topFace_superset_of_manifold hK hM htv
    obtain ⟨haf, hac⟩ := (mem_topFaces hK).1 ha
    have hva : v ∈ a := hta (Finset.mem_union_left _ (Finset.mem_singleton_self v))
    refine mem_biUnion ((mem_linkTriangles hK).2 (?_ : v ∉ a.erase v ∧ _ ∧ _))
      (convexHull_mono (Finset.coe_subset.2 fun w hw => Finset.mem_erase.2
        ⟨fun h => Finset.disjoint_left.1 hd (Finset.mem_singleton.2 h) hw,
          hta (Finset.mem_union_right _ hw)⟩) hxt)
    exact ⟨Finset.notMem_erase v a, by rwa [Finset.insert_erase hva],
      by rw [Finset.card_erase_of_mem hva, hac]⟩
  · obtain ⟨hvq, hqf, hqc⟩ := (mem_linkTriangles hK).1 hq
    refine (K.link {v}).convexHull_subset_space ⟨K.down_closed hqf (Finset.subset_insert v q)
      (Finset.card_pos.1 (by omega)), Finset.disjoint_singleton_left.2 hvq, ?_⟩
    rwa [← Finset.insert_eq]

/-- **A triangulated topological 3-manifold is a combinatorial manifold.**  The links of the
vertices of a finite complex whose space is a topological 3-manifold with boundary are
piecewise-linear balls and spheres. -/
theorem isCombinatorialManifoldWithBoundary_of_topological (hK : K.faces.Finite)
    (hM : IsTopologicalManifoldWithBoundary 3 K.space) :
    K.IsCombinatorialManifoldWithBoundary 3 := by
  refine ⟨hK, fun v hv => ?_⟩
  show (K.link {v}).IsCombinatorialSphere 2 ∨ (K.link {v}).IsCombinatorialBall 2
  have hfaces : ∀ q ∈ linkTriangles hK v, q ∈ K.faces := fun q hq => by
    obtain ⟨-, h2, h3⟩ := (mem_linkTriangles hK).1 hq
    exact K.down_closed h2 (Finset.subset_insert v q) (Finset.card_pos.1 (by omega))
  have hsp := space_link_eq_biUnion_linkTriangles hK hM v
  rcases isDisc_linkTriangles_or_isSphere hK hM hv with hD | ⟨hS, hc, hb, hχ⟩
  · obtain ⟨j, hj, -⟩ := hD.exists_bijOn_plBall (g := id) (fun q hq => K.indep (hfaces q hq))
      fun s hs t ht => by
        simpa only [image_id, Finset.coe_inter] using
          K.inter_subset_convexHull (hfaces s hs) (hfaces t ht)
    simp only [image_id] at hj
    obtain ⟨-, p, -, hp, -⟩ := IsPLCell.exists_chart (n := 1)
      (⟨j, hj, rfl⟩ : IsPLCell 1 _ (j '' plSphere 1))
    obtain ⟨j₀, hj₀, -⟩ := Canon.ShadowRow.isPLCell_faceComplex 1
    exact .inr ((isCombinatorialBall_iff (finite_link hK {v})).2 ⟨j₀ ∘ p, hj₀.comp (hsp ▸ hp)⟩)
  · obtain ⟨j, hj⟩ := exists_bijOn_plSphere_of_realised (g := id) hS hb hc hχ
      (fun q hq => K.indep (hfaces q hq)) fun s hs t ht => by
        simpa only [image_id, Finset.coe_inter] using
          K.inter_subset_convexHull (hfaces s hs) (hfaces t ht)
    simp only [image_id] at hj
    exact .inl (isCombinatorialSphere_of_plSphere (finite_link hK {v}) (hsp.symm ▸ hj))

/-- **An abstract complex whose realisation is a topological 3-manifold with boundary is a
combinatorial 3-manifold.** -/
theorem isCombinatorialManifoldWithBoundary_onFinsupp {m : ℕ}
    {L : AbstractSimplicialComplex (Fin m)}
    (hM : IsTopologicalManifoldWithBoundary 3 L.stdRealization) :
    (onFinsupp (𝕜 := ℝ) L.toPreAbstractSimplicialComplex).IsCombinatorialManifoldWithBoundary 3 := by
  have h : IsBasisRealization (standardRealization L.toPreAbstractSimplicialComplex)
      L.toPreAbstractSimplicialComplex := rfl
  have hsp : (standardRealization L.toPreAbstractSimplicialComplex).space = L.stdRealization := by
    ext x
    rw [h.mem_space_iff]
    simp only [mem_iUnion, exists_prop]
    refine exists_congr fun s => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨⟨h0, ?_⟩, h2⟩
      rwa [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => h2 i hi]
    · rintro ⟨⟨h0, h1⟩, h2⟩
      refine ⟨h0, ?_, h2⟩
      rwa [Finset.sum_subset (Finset.subset_univ s) fun i _ hi => h2 i hi]
  exact (h.isCombinatorialManifoldWithBoundary_iff 3).1
    (isCombinatorialManifoldWithBoundary_of_topological h.finite_faces (hsp ▸ hM))

end ShortProofs.TuraevViroExtended

end
