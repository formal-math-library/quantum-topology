import Canon.Other.Proofs.Lemmas.Manifold.PL.Arrangement

/-!
# Polyhedral neighbourhoods of a compact set

In a compact union of convex polyhedra every compact set lies where the function equal to one at
some vertices of a fine triangulation and zero at the others is one, while that function reaches a
half only in a given neighbourhood of the set.
-/

open Set Topology Metric

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A compact union of polyhedra has a triangulation and a set of its vertices whose indicator,
extended affinely on the faces, is one on a given compact part and is less than a half outside a
given neighbourhood of it. -/
theorem exists_vertexMap_indicator {P : Set (Finset (E →ᴬ[ℝ] ℝ))} (hP : P.Finite)
    (hcpt : IsCompact (⋃ Q ∈ P, halfSpaceInter Q)) {C : Set E} (hC : IsCompact C)
    (hCU : C ⊆ ⋃ Q ∈ P, halfSpaceInter Q) {G : Set E} (hG : IsOpen G) (hCG : C ⊆ G) :
    ∃ (K : Geometry.SimplicialComplex ℝ E) (S : Set E), K.faces.Finite ∧
      K.space = (⋃ Q ∈ P, halfSpaceInter Q) ∧
      (∀ x ∈ C, vertexMap K (S.indicator (fun _ ↦ (1 : ℝ))) x = 1) ∧
      ∀ x ∈ K.space, 1 / 2 ≤ vertexMap K (S.indicator (fun _ ↦ (1 : ℝ))) x → x ∈ G := by
  classical
  obtain ⟨δ, hδ, hδG⟩ := hC.exists_thickening_subset_open hG hCG
  obtain ⟨L₁, hL₁⟩ := exists_dist_le_of_isSignFace hcpt.isBounded (show 0 < δ / 8 by positivity)
  let L₀ : Finset (E →ᴬ[ℝ] ℝ) := hP.toFinset.biUnion id
  have hU : IsSignClosed (L₀ ∪ L₁) (⋃ Q ∈ P, halfSpaceInter Q) :=
    IsSignClosed.biUnion fun Q hQ ↦ (isSignClosed_halfSpaceInter fun ℓ hℓ ↦
      Finset.mem_biUnion.2 ⟨Q, hP.mem_toFinset.2 hQ, hℓ⟩).mono Finset.subset_union_left
  let K := signComplex (L₀ ∪ L₁) (⋃ Q ∈ P, halfSpaceInter Q)
  have hspace := hU.space_signComplex hcpt.isBounded
  have hmesh : ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E), ∀ y ∈ convexHull ℝ (s : Set E),
      dist x y ≤ 2 * (δ / 8) := fun s hs x hx y hy ↦
    dist_le_of_mem_signComplex (fun u hu z hz ↦
      hL₁ u hu z (hz.anti Finset.subset_union_right)) hs hx hy
  let S : Set E := {v | ∃ t ∈ K.faces, v ∈ t ∧ (convexHull ℝ (t : Set E) ∩ C).Nonempty}
  refine ⟨K, S, finite_faces_signComplex _ _, hspace, fun x hx ↦ ?_, fun x hx hhalf ↦ ?_⟩
  · obtain ⟨t, ht, hxt⟩ :=
      Geometry.SimplicialComplex.mem_space_iff.1 (hspace.symm.subset (hCU hx))
    rw [vertexMap_eq_sum ht hxt]
    conv_rhs => rw [← (bary_spec ht hxt).2.2.1]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [indicator_of_mem (show v ∈ S from ⟨t, ht, hv, x, hxt, hx⟩), smul_eq_mul, mul_one]
  · obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    rw [vertexMap_eq_sum ht hxt] at hhalf
    obtain ⟨v, hv, t', ht', hvt', c, hct', hc⟩ : ∃ v ∈ t, v ∈ S := by
      by_contra! h
      rw [Finset.sum_eq_zero fun v hv ↦ by
        rw [indicator_of_notMem (h v hv), smul_zero]] at hhalf
      norm_num at hhalf
    refine hδG (mem_thickening_iff.2 ⟨c, hc, ?_⟩)
    have h1 := hmesh t ht x hxt v (subset_convexHull ℝ _ hv)
    have h2 := hmesh t' ht' v (subset_convexHull ℝ _ hvt') c hct'
    linarith [dist_triangle x v c]

end Canon
