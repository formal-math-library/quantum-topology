import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Tetrahedra
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.SingularManifold
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Smoothing.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The link of a vertex is a sphere

In a triangulation of a three-manifold without boundary, or of any space which is a three-manifold
without boundary near the vertex `v`, the points of the realisation opposite `v`, in the simplices
at
`v`, are carried continuously and bijectively onto the unit sphere.

## Main definitions

* `Canon.PLSmoothing.vertexLink`: the points opposite a vertex.

## Main results

* `Canon.Triangulation.boundary_linkTriangles_eq_empty`
* `Canon.Triangulation.exists_bijOn_sphere`
* `Canon.Triangulation.exists_bijOn_sphere_of_isManifoldVertex`
-/

noncomputable section

open Set Metric WithLp

namespace Canon

namespace PLSmoothing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The points without weight at `v` whose simplex spans a face with `v`. -/
def vertexLink (K : AbstractSimplicialComplex V) (v : V) : Set (V → ℝ) :=
  {y ∈ geometricRealization K | y v = 0 ∧ insert v (positiveSupport y) ∈ K.faces}

end PLSmoothing

namespace Triangulation

open PLSmoothing TriangleSurface

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M)

open scoped Classical in
/-- Where two tetrahedra meet at each triangle the link triangles of a vertex have no boundary. -/
theorem boundary_linkTriangles_eq_empty
    (htwo : ∀ F ∈ T.complex.faces, F.card = 3 → (T.tetraComplex.tetsAt F).card = 2)
    (v : Fin T.numVertices) :
    boundary (linkTriangles T.finite_faces_geometricComplex (unitVertex v)) = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.2 fun e he ↦ ?_
  obtain ⟨he, hdeg⟩ := TriangleSurface.mem_boundary.1 he
  obtain ⟨hec, q, hq, heq⟩ := mem_edges.1 he
  obtain ⟨hvq, hqf, -⟩ := (mem_linkTriangles _).1 hq
  have hve : unitVertex v ∉ e := fun h ↦ hvq (heq h)
  obtain ⟨F, hF, hFe⟩ := T.mem_faces_geometricComplex.1 (T.geometricComplex.down_closed hqf
    (Finset.insert_subset_insert (unitVertex v) heq) (Finset.insert_nonempty _ e))
  have hFc : F.card = 3 := by
    rw [← Finset.card_map unitVertex, hFe, Finset.card_insert_of_notMem hve, hec]
  rw [degree_linkTriangles _ hve, ← hFe] at hdeg
  have h2 := htwo F hF hFc
  rw [← T.degree_topFaces_map] at h2
  unfold degree at h2
  omega

open scoped Classical in
/-- The link of a vertex near which a triangulated space is a three-manifold, with no boundary
triangle at the vertex, is carried continuously and bijectively onto the unit sphere. -/
theorem exists_bijOn_sphere_of_isManifoldVertex {v : Fin T.numVertices}
    (hV : IsManifoldVertex T.finite_faces_geometricComplex (unitVertex v))
    (hb0 : boundary (linkTriangles T.finite_faces_geometricComplex (unitVertex v)) = ∅) :
    ∃ θ : (Fin T.numVertices → ℝ) → EuclideanSpace ℝ (Fin 3),
      ContinuousOn θ (vertexLink T.complex v) ∧
        BijOn θ (vertexLink T.complex v) (sphere 0 1) := by
  have hK := T.finite_faces_geometricComplex
  have hv : {unitVertex v} ∈ T.geometricComplex.faces :=
    ⟨{v}, T.complex.singleton_mem v, Finset.map_singleton _ _⟩
  obtain ⟨hS, hc⟩ := isSurface_linkTriangles_of_manifold hK hV hv
  have hχ : eulerChar (linkTriangles hK (unitVertex v)) = 2 := by
    rcases hS.isDisc_or_eulerChar_eq_two hc (hasTrivialCocycles_linkTriangles hK hV hv) with h | h
    · exact absurd h.boundary_nonempty (by rw [hb0]; exact Finset.not_nonempty_empty)
    · exact h.2
  obtain ⟨φ, hφ⟩ := exists_bijOn_gaugeSphere hS hc hb0 hχ fun q hq ↦ by
    obtain ⟨-, h2, h3⟩ := (mem_linkTriangles hK).1 hq
    exact T.geometricComplex.down_closed h2 (Finset.subset_insert _ q)
      (Finset.card_pos.1 (by omega))
  have hB : (⋃ q ∈ linkTriangles hK (unitVertex v),
      convexHull ℝ (q : Set (Fin T.numVertices → ℝ))) = vertexLink T.complex v := by
    ext y
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨q, hq, hy⟩
      obtain ⟨hvq, hqf, hqc⟩ := (mem_linkTriangles hK).1 hq
      obtain ⟨t, ht, hte⟩ := T.mem_faces_geometricComplex.1 hqf
      obtain ⟨s, -, rfl⟩ := Finset.subset_map_iff.1
        ((Finset.subset_insert (unitVertex v) q).trans hte.ge)
      rw [convexHull_map_unitVertex] at hy
      rw [Finset.card_map] at hqc
      rw [← Finset.map_insert, Finset.map_inj] at hte
      subst hte
      have hvs : v ∉ s := fun h ↦ hvq (Finset.mem_map_of_mem _ h)
      refine ⟨mem_geometricRealization ((T.complex.isRelLowerSet_faces ht).2
        (Finset.subset_insert v s) (Finset.card_pos.1 (by omega))) hy.1.1 hy.1.2 hy.2,
        hy.2 v hvs, (T.complex.isRelLowerSet_faces ht).2 (Finset.insert_subset_insert v ?_)
          (Finset.insert_nonempty _ _)⟩
      intro u hu
      by_contra hus
      exact (mem_positiveSupport.1 hu).ne' (hy.2 u hus)
    · rintro ⟨hy, hyv, hyf⟩
      obtain ⟨q, hq, hsub⟩ := hV.exists_topFace_superset (T.map_mem_faces_geometricComplex.2 hyf)
        (Finset.mem_map_of_mem _ (Finset.mem_insert_self _ _))
      rw [T.topFaces_geometricComplex, Finset.mem_image] at hq
      obtain ⟨t, ht, rfl⟩ := hq
      rw [Finset.map_subset_map] at hsub
      obtain ⟨htf, htc⟩ := T.mem_tets.1 ht
      have hvt : v ∈ t := hsub (Finset.mem_insert_self _ _)
      refine ⟨(t.erase v).map unitVertex, (mem_linkTriangles hK).2 ⟨by simp, ?_, ?_⟩, ?_⟩
      · rw [← Finset.map_insert, Finset.insert_erase hvt]
        exact T.map_mem_faces_geometricComplex.2 htf
      · rw [Finset.card_map, Finset.card_erase_of_mem hvt, htc]
      · rw [convexHull_map_unitVertex]
        refine ⟨⟨nonneg_of_mem hy, sum_eq_one_of_mem hy⟩, fun u hu ↦ ?_⟩
        rcases eq_or_ne u v with rfl | huv
        · exact hyv
        · exact eq_zero_of_notMem_positiveSupport hy fun h ↦
            hu (Finset.mem_erase.2 ⟨huv, hsub (Finset.mem_insert_of_mem h)⟩)
  rw [hB] at hφ
  have hne : ∀ y ∈ vertexLink T.complex v, toLp 2 (φ y) ≠ (0 : EuclideanSpace ℝ (Fin 3)) := by
    intro y hy h
    have h1 : squareGauge (φ y) = 1 := hφ.bijOn.mapsTo hy
    rw [show φ y = 0 from congrArg ofLp h, ← zero_smul ℝ (0 : Fin 3 → ℝ),
      squareGauge_smul le_rfl, zero_mul] at h1
    exact zero_ne_one h1
  refine ⟨fun y ↦ ‖toLp 2 (φ y)‖⁻¹ • toLp 2 (φ y), ?_, fun y hy ↦ ?_, fun y hy z hz h ↦ ?_,
    fun p hp ↦ ?_⟩
  · have hc' : ContinuousOn (fun y ↦ toLp 2 (φ y) :
        _ → EuclideanSpace ℝ (Fin 3)) (vertexLink T.complex v) :=
      (PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℝ).comp_continuousOn hφ.isPiecewiseAffineOn.1
    exact (hc'.norm.inv₀ fun y hy ↦ norm_ne_zero_iff.2 (hne y hy)).smul hc'
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne y hy))]
  · have ha : 0 < ‖toLp 2 (φ y)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hne y hy))
    have hb' : 0 < ‖toLp 2 (φ z)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hne z hz))
    have h' : ‖toLp 2 (φ y)‖⁻¹ • φ y = ‖toLp 2 (φ z)‖⁻¹ • φ z := congrArg ofLp h
    have hg := congrArg squareGauge h'
    rw [squareGauge_smul ha.le, squareGauge_smul hb'.le, hφ.bijOn.mapsTo hy,
      hφ.bijOn.mapsTo hz, mul_one, mul_one] at hg
    rw [← hg] at h'
    exact hφ.bijOn.injOn hy hz (smul_right_injective _ ha.ne' h')
  · have hp0 : ofLp p ≠ 0 := fun h ↦ by
      have : p = 0 := ofLp_injective 2 h
      simp [this] at hp
    have hs := squareGauge_pos hp0
    obtain ⟨y, hy, hyp⟩ := hφ.bijOn.surjOn
      (show (squareGauge (ofLp p))⁻¹ • ofLp p ∈ {y | squareGauge y = 1} by
        rw [mem_ofPred_eq, squareGauge_smul (inv_nonneg.2 hs.le), inv_mul_cancel₀ hs.ne'])
    refine ⟨y, hy, ?_⟩
    simp only [hyp, toLp_smul, toLp_ofLp, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos hs, mem_sphere_zero_iff_norm.1 hp, mul_one, inv_inv, smul_smul,
      mul_inv_cancel₀ hs.ne', one_smul]

/-- The link of a vertex of a triangulated three-manifold without boundary is carried continuously
and bijectively onto the unit sphere. -/
theorem exists_bijOn_sphere (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hb : manifoldBoundary 3 M = ∅) (v : Fin T.numVertices) :
    ∃ θ : (Fin T.numVertices → ℝ) → EuclideanSpace ℝ (Fin 3),
      ContinuousOn θ (vertexLink T.complex v) ∧
        BijOn θ (vertexLink T.complex v) (sphere 0 1) := by
  classical
  exact T.exists_bijOn_sphere_of_isManifoldVertex
    (isManifoldVertex_of_manifold _ (hM.of_homeomorph T.spaceHomeo.symm))
    (T.boundary_linkTriangles_eq_empty (fun _ ↦ T.card_tetsAt_eq_two hM hb) v)

end Triangulation

end Canon

end
