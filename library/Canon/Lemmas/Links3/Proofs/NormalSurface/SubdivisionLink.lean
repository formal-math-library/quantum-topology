/-
The link triangles of a vertex of a subdivided gluing as a vertex-linking surface.
-/
import Canon.NormalSurface.Gluing
import Canon.NormalSurfaces.ZeroEfficient.Proofs.VertexLinks.LinkCount

/-!
# The link of a vertex of a subdivided gluing

The proofs realise a subdivided gluing of tetrahedra as a simplicial complex and take the triangles
opposite to a vertex.  Half way from the vertex to these triangles lies a surface in the glued space
that is a vertex-linking surface in the official sense.

## Main results

* `Published3.Links.SubdivisionLink.isVertexLink_halfway`: the surface is a vertex link.
* `Published3.Links.SubdivisionLink.halfwayHomeo`: it is homeomorphic to the union of the triangles.
* `Published3.Links.SubdivisionLink.exists_isVertexLink`: so the triangles form a vertex link.
-/

open Equiv Finset Geometry Canon Canon.GluingSpines TetrahedralGluing NormalSurface NormalSurfaces

noncomputable section

namespace Published3.Links.SubdivisionLink

variable {σ : Type} (L : TetrahedralGluing σ) [DecidableEq (subdivision L).Vertices]

/-- The weights of a point of the glued space at the vertices. -/
def weights : (subdivision L).space → (subdivision L).Vertices → ℝ :=
  Quot.lift L.vertexWeights fun _ _ => L.vertexWeights_eq_of_glued

/-- The points half way between the vertex `v` and the triangles opposite to it. -/
def halfway (v : (subdivision L).Vertices) : Set (subdivision L).space :=
  {p | weights L p v = 1 / 2}

/-- A tetrahedron in which a point has a weight at a vertex has a corner there. -/
theorem exists_cornerVertex_eq {x : σ × Perm (Fin 4)} {y : stdSimplex ℝ (Fin 4)}
    {v : (subdivision L).Vertices} (h : weights L (Quot.mk _ ⟨x, y⟩) v ≠ 0) :
    ∃ i, (subdivision L).cornerVertex (x, i) = v := by
  change ∑ i, (if (subdivision L).cornerVertex (x, i) = v then (y : Fin 4 → ℝ) i else 0) ≠ 0 at h
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, (ite_ne_right_iff.1 hi).1⟩

/-- The weights of a point are its coordinates along the corners of the tetrahedron. -/
theorem weights_eq_sum (x : σ × Perm (Fin 4)) (y : stdSimplex ℝ (Fin 4)) :
    weights L (Quot.mk _ ⟨x, y⟩) = ∑ i, (y : Fin 4 → ℝ) i • L.cornerPosition (x, i) := by
  funext v
  show L.vertexWeights _ v = _
  rw [vertexWeights, Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  simp [cornerPosition, SpineModels.corner, Pi.single_apply, eq_comm]

/-- The weights of a vertex. -/
theorem weights_vertex (x : σ × Perm (Fin 4)) (i : Fin 4) :
    weights L ((subdivision L).vertex x i) = L.cornerPosition (x, i) := by
  rw [vertex, weights_eq_sum, sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- The weights depend continuously on the point. -/
theorem continuous_weights : Continuous (weights L) :=
  continuous_quot_lift _ <| continuous_sigma fun x => (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const).congr fun y =>
      (weights_eq_sum L x y).symm

variable (hL : ∀ f, L.vertexMap f = 1)
include hL

/-- A point of the glued space is known by its weights. -/
theorem weights_injective : Function.Injective (weights L) := by
  rintro ⟨p⟩ ⟨q⟩ h
  exact L.eq_of_vertexWeights_eq hL h

/-- Corners with the same name are at one vertex. -/
theorem vertex_eq_iff {x y : σ × Perm (Fin 4)} {i j : Fin 4} :
    (subdivision L).vertex x i = (subdivision L).vertex y j ↔
      (subdivision L).cornerVertex (x, i) = (subdivision L).cornerVertex (y, j) := by
  rw [← (weights_injective L hL).eq_iff, weights_vertex, weights_vertex]
  exact SpineModels.corner_injective.eq_iff

/-- The weight at a corner is the coordinate. -/
theorem weights_apply (x : σ × Perm (Fin 4)) (y : stdSimplex ℝ (Fin 4)) (i : Fin 4) :
    weights L (Quot.mk _ ⟨x, y⟩) ((subdivision L).cornerVertex (x, i)) = y i :=
  L.vertexWeights_apply hL ⟨x, y⟩ i

omit hL in
/-- The points of a tetrahedron half way to a corner form a normal triangle. -/
theorem isDiscSeparating_half (a : Fin 4) :
    IsDiscSeparating {a} {y : stdSimplex ℝ (Fin 4) | (y : Fin 4 → ℝ) a = 1 / 2} := by
  refine ⟨.refl _, fun j => if j = a then -1 else 1, fun _ _ => Iff.rfl, ?_, ?_, ?_⟩
  · simp
  · intro j hj
    simp [Finset.notMem_singleton.1 hj]
  · have h : ∀ y : stdSimplex ℝ (Fin 4),
        affineValue (fun j => if j = a then -1 else 1) y = 1 - 2 * (y : Fin 4 → ℝ) a := fun y => by
      have h1 : ∑ j, (y : Fin 4 → ℝ) j = 1 := y.2.2
      have e : ∀ j, (if j = a then (-1 : ℝ) else 1) * (y : Fin 4 → ℝ) j =
          (y : Fin 4 → ℝ) j - if j = a then 2 * (y : Fin 4 → ℝ) j else 0 := fun j => by
        split_ifs <;> ring
      rw [affineValue, sum_congr rfl fun j _ => e j, sum_sub_distrib, h1]
      simp
    refine (Set.ext fun y => ?_).trans (Set.image_id _).symm
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h]
    constructor <;> intro h <;> linarith

/-- The surface half way to the link of a vertex is a vertex-linking surface. -/
theorem isVertexLink_halfway (x : σ × Perm (Fin 4)) (i : Fin 4) :
    (subdivision L).IsVertexLink ((subdivision L).vertex x i)
      (halfway L ((subdivision L).cornerVertex (x, i))) := by
  refine ⟨⟨x, i, rfl⟩, fun t => ⟨fun a => {y | (subdivision L).vertex t a =
    (subdivision L).vertex x i ∧ (y : Fin 4 → ℝ) a = 1 / 2}, fun a ha => ?_, fun a ha => ?_,
    fun a b hab => Set.disjoint_left.2 fun y ha hb => hab ?_, ?_⟩⟩
  · simpa only [ha, true_and] using isDiscSeparating_half a
  · simp only [ha, false_and, Set.ofPred_false]
  · exact (L.cellLabels_eq hL (L.cornerVertex_eq_iff.1
      ((vertex_eq_iff L hL).1 (ha.1.trans hb.1.symm)))).1
  · ext y
    simp only [tetrahedronPart, halfway, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨a, ha⟩ := exists_cornerVertex_eq L (h.trans_ne (by norm_num))
      rw [← ha, weights_apply L hL] at h
      exact ⟨a, (vertex_eq_iff L hL).2 ha, h⟩
    · rintro ⟨a, hv, ha⟩
      rwa [← (vertex_eq_iff L hL).1 hv, weights_apply L hL]

variable [Fintype (subdivision L).Vertices] [DecidableEq ((subdivision L).Vertices → ℝ)]

/-- Away from the vertex at double scale, the surface fills the triangles opposite to the vertex. -/
theorem image_halfway (v : (subdivision L).Vertices) :
    (fun p => (2 : ℝ) • weights L p - SpineModels.corner v) '' halfway L v =
      ⋃ t ∈ linkSurface L v, convexHull ℝ (t : Set ((subdivision L).Vertices → ℝ)) := by
  have hf := SpineModels.finite_faces_realise
    (subdivision L).simplicialComplex.toPreAbstractSimplicialComplex
  refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun t ht q hq => ?_)
  · rintro _ ⟨⟨x, y⟩, h, rfl⟩
    obtain ⟨a, rfl⟩ := exists_cornerVertex_eq L (h.trans_ne (by norm_num))
    replace h : (y : Fin 4 → ℝ) a = 1 / 2 := (weights_apply L hL x y a).symm.trans h
    have hmem : L.cornerPosition (x, a) ∈ L.facetPoints x := mem_image_of_mem _ (mem_univ a)
    refine Set.mem_iUnion₂.2 ⟨(L.facetPoints x).erase (L.cornerPosition (x, a)),
      (mem_linkTriangles hf).2 ⟨notMem_erase _ _, ?_, ?_⟩, ?_⟩
    · exact (insert_erase hmem).symm ▸ L.mem_faces_iff_facetPoints.2 ⟨⟨_, hmem⟩, x, subset_rfl⟩
    · rw [card_erase_of_mem hmem, facetPoints,
        card_image_of_injective _ (L.cornerPosition_injective hL x), card_univ, Fintype.card_fin]
    · have e : (2 : ℝ) • weights L (Quot.mk _ ⟨x, y⟩) - L.cornerPosition (x, a) =
          ∑ i ∈ univ.erase a, (2 * (y : Fin 4 → ℝ) i) • L.cornerPosition (x, i) := by
        rw [weights_eq_sum, ← add_sum_erase _ _ (mem_univ a), h, smul_add, smul_smul, smul_sum]
        simp [smul_smul]
      refine (congrArg (· ∈ _) e).mpr ((convex_convexHull ℝ _).sum_mem
        (fun i _ => mul_nonneg zero_le_two (y.2.1 i)) ?_ fun i hi => subset_convexHull ℝ _ ?_)
      · have h1 : ∑ i, (y : Fin 4 → ℝ) i = 1 := y.2.2
        rw [← add_sum_erase _ _ (mem_univ a), h] at h1
        rw [← mul_sum]
        linarith
      · exact mem_erase.2 ⟨fun h => ne_of_mem_erase hi (L.cornerPosition_injective hL x h),
          mem_image_of_mem _ (mem_univ i)⟩
  · obtain ⟨hvt, ht, -⟩ := (mem_linkTriangles hf).1 ht
    have hz : (1 / 2 : ℝ) • SpineModels.corner v + (1 / 2 : ℝ) • q ∈
        Set.range L.vertexWeights := by
      rw [L.range_vertexWeights hL]
      refine SimplicialComplex.convexHull_subset_space ht (convex_convexHull ℝ _
        (subset_convexHull ℝ _ (mem_insert_self _ _))
        (convexHull_mono (coe_subset.2 (subset_insert _ _)) hq) ?_ ?_ ?_) <;> norm_num
    have hqv : q v = 0 := by
      refine convexHull_min (t := {q | q v = 0}) (fun w hw => ?_)
        (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) v)).convex hq
      obtain ⟨-, x, hx⟩ := L.mem_faces_iff_facetPoints.1 ht
      obtain ⟨i, -, rfl⟩ := mem_image.1 (hx (mem_insert_of_mem hw))
      refine Pi.single_eq_of_ne (fun h => hvt ?_) _
      exact (congrArg SpineModels.corner h).symm ▸ hw
    obtain ⟨p, hp⟩ := hz
    refine ⟨Quot.mk _ p, ?_, ?_⟩
    · show L.vertexWeights p v = _
      rw [hp]
      simp [hqv, SpineModels.corner]
    · show (2 : ℝ) • L.vertexWeights p - _ = _
      rw [hp]
      simp [smul_smul]

/-- The surface is homeomorphic to the union of the triangles opposite to the vertex. -/
def halfwayHomeo [Finite σ] (v : (subdivision L).Vertices) :
    halfway L v ≃ₜ ⋃ t ∈ linkSurface L v, convexHull ℝ (t : Set ((subdivision L).Vertices → ℝ)) :=
  have := (subdivision L).compactSpace_space
  have hc : Continuous fun p => (2 : ℝ) • weights L p - SpineModels.corner v :=
    ((continuous_weights L).const_smul (2 : ℝ)).sub continuous_const
  ((hc.isClosedEmbedding fun _ _ h => weights_injective L hL (smul_right_injective _ two_ne_zero
    (sub_left_injective h))).isEmbedding.homeomorphImage _).trans
      (.setCongr (image_halfway L hL v))

/-- **The link of a vertex.** The union of the triangles opposite to a vertex is homeomorphic to a
vertex-linking surface. -/
theorem exists_isVertexLink [Finite σ] (x : σ × Perm (Fin 4)) (i : Fin 4) :
    ∃ S, (subdivision L).IsVertexLink ((subdivision L).vertex x i) S ∧
      Nonempty (S ≃ₜ ⋃ t ∈ linkSurface L ((subdivision L).cornerVertex (x, i)),
        convexHull ℝ (t : Set ((subdivision L).Vertices → ℝ))) :=
  ⟨_, isVertexLink_halfway L hL x i, ⟨halfwayHomeo L hL _⟩⟩

end Published3.Links.SubdivisionLink
