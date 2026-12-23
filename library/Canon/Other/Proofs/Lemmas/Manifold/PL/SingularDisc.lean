import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscImage
import Canon.Other.Proofs.Lemmas.Manifold.PL.PLBall
import Canon.Other.Proofs.Lemmas.Manifold.PL.SimplicialApproximation

/-!
# Simplicial approximation of singular discs

A continuous map of the square into the space of a complex is approximated by a piecewise-affine
one which sends each point into the face that carries its image, so that a rim in the boundary
stays there.
-/

open Set Filter Geometry

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E}

/-- A finite complex has a finite subdivision with small faces. -/
theorem exists_isSubdivision_dist_le (hK : K.faces.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ K' : SimplicialComplex ℝ E, K'.faces.Finite ∧ IsSubdivision K' K ∧
      ∀ s ∈ K'.faces, ∀ x ∈ convexHull ℝ (s : Set E), ∀ y ∈ convexHull ℝ (s : Set E),
        dist x y ≤ ε := by
  classical
  have hb := isBounded_space hK
  obtain ⟨L₀, hL₀⟩ := exists_isSignClosed_convexHull hK
  obtain ⟨L₁, hL₁⟩ := exists_dist_le_of_isSignFace hb (half_pos hε)
  refine ⟨signComplex (L₀ ∪ L₁) K.space, finite_faces_signComplex _ _,
    isSubdivision_signComplex (fun t ht ↦ (hL₀ t ht).mono Finset.subset_union_left) hb,
    fun s hs x hx y hy ↦ ?_⟩
  have := dist_le_of_mem_signComplex (fun u hu z hz ↦
    hL₁ u hu z (hz.anti Finset.subset_union_right)) hs hx hy
  linarith

/-- A continuous singular disc in a manifold complex with rim in an open part of the boundary is
approximated by a piecewise-affine one, whose rim is joined to the given one by segments in that
part. -/
theorem exists_piecewiseAffine_singular_disc (hK : K.faces.Finite)
    (hX : IsPLManifoldSet 3 K.space) {U : Set E} (hU : IsOpen U) {f : (Fin 2 → ℝ) → E}
    (hf : ContinuousOn f (plBall 2)) (hfK : MapsTo f (plBall 2) K.space)
    (hrim : MapsTo f (plSphere 1) (plBoundary 3 K.space ∩ U)) :
    ∃ g, IsPiecewiseAffineOn g (plBall 2) ∧ MapsTo g (plBall 2) K.space ∧
      ∀ x ∈ plSphere 1, segment ℝ (f x) (g x) ⊆ plBoundary 3 K.space ∩ U := by
  classical
  obtain ⟨ε, hε, hεU⟩ := ((isCompact_plSphere 1).image_of_continuousOn
    (hf.mono (plSphere_subset_plBall 1))).exists_cthickening_subset_open hU
    (image_subset_iff.2 fun x hx ↦ (hrim hx).2)
  obtain ⟨K₂, hK₂, hsub, hmesh⟩ := exists_isSubdivision_dist_le hK hε
  have hX₂ : IsPLManifoldSet 3 K₂.space := hsub.space_eq ▸ hX
  rw [← hsub.space_eq] at hfK
  obtain ⟨δ, hδ, happrox⟩ :=
    exists_simplicial_approximation hK₂ (isCompact_plBall 2) hf hfK
  obtain ⟨Q, hQ, hQs⟩ := exists_complex_plBall_two
  obtain ⟨L, hL, hLQ, hLmesh⟩ := exists_isSubdivision_dist_le hQ (half_pos hδ)
  have hLs : L.space = plBall 2 := hLQ.space_eq.trans hQs
  obtain ⟨w, -, hkey⟩ := happrox L hLs.le fun a ha u hu v hv ↦
    (hLmesh a ha u (subset_convexHull ℝ _ hu) v (subset_convexHull ℝ _ hv)).trans_lt
      (half_lt_self hδ)
  rw [hLs] at hkey
  refine ⟨vertexMap L w, hLs ▸ isPiecewiseAffineOn_vertexMap hL w, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K₂ (hfK hx)
    exact hsub.space_eq ▸ K₂.convexHull_subset_space hs (hkey x hx s hs hxs)
  have hxball := plSphere_subset_plBall 1 hx
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K₂ (hfK hxball)
  have hfx := openFace_subset_convexHull s hxs
  refine ((convex_convexHull ℝ _).segment_subset hfx (hkey x hxball s hs hxs)).trans
    fun y hy ↦ ⟨?_, hεU ?_⟩
  · obtain ⟨u, hu, hsu⟩ := exists_boundaryTriangle_superset hK₂ hX₂ hs hxs
      (hsub.space_eq.symm ▸ (hrim hx).1)
    exact hsub.space_eq ▸ convexHull_subset_plBoundary hK₂ hX₂ hu
      (convexHull_mono (Finset.coe_subset.2 hsu) hy)
  · exact Metric.mem_cthickening_of_dist_le y (f x) ε _ (mem_image_of_mem f hx)
      (hmesh s hs y hy _ hfx)

end Canon
