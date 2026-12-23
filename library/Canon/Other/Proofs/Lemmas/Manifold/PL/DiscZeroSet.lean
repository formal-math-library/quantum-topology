import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscImage
import Canon.Other.Proofs.Lemmas.Manifold.PL.Push

/-!
# Discs as zero sets

A piecewise-linear disc of a polyhedral 3-manifold with essential rim can be replaced by one which
is, in an open set, the zero set of a map that is affine on the faces of a subdivision and
vanishes at none of its vertices.
-/

open Set Topology
open Canon.TriangleSurface

namespace Canon

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] {K : Geometry.SimplicialComplex ℝ E} {R : Set E}

omit [TopologicalSpace Y] in
/-- A piecewise-linear disc is, after a subdivision, a full disc of triangles meeting the boundary
in its rim. -/
theorem exists_full_disc_of_isPLDiscIn [DecidableEq E] (hK : K.faces.Finite)
    {j : (Fin 2 → ℝ) → E} (hj : IsPLDiscIn K.space R j) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, K'.faces.Finite ∧ IsSubdivision K' K ∧
      ∃ T : Finset (Finset E), IsDisc T ∧ (∀ t ∈ T, t ∈ K'.faces) ∧
        (∀ s ∈ K'.faces, s ⊆ vertices T → ∃ t ∈ T, s ⊆ t) ∧
        (∀ s ∈ simplices T,
          convexHull ℝ (s : Set E) ⊆ plBoundary 3 K'.space ↔ s ∈ simplices (boundary T)) ∧
        ⋃ e ∈ boundary T, convexHull ℝ (e : Set E) = j '' plSphere 1 := by
  classical
  obtain ⟨K₁, -, hK₁, hspace₁, -, -⟩ :=
    exists_complex_image_plBall hj.isPiecewiseAffineOn hj.injOn
  obtain ⟨K', hK', hsub, -, hfull⟩ := exists_subdivision hK ∅ (S := K₁.faces) hK₁
  set D := j '' plBall 2 with hDdef
  have hcl : ∀ s ∈ K'.faces, (↑s ⊆ D ∨ (openFace s ∩ D).Nonempty) →
      convexHull ℝ (s : Set E) ⊆ D := by
    intro s hs h
    have hU : ⋃ t ∈ K₁.faces, convexHull ℝ (t : Set E) = D := by
      rw [← hspace₁]; rfl
    have := hfull K₁.faces subset_rfl s hs
    rw [hU] at this
    exact this h
  let K₂ : Geometry.SimplicialComplex ℝ E :=
    { faces := {s | s ∈ K'.faces ∧ convexHull ℝ (s : Set E) ⊆ D}
      isRelLowerSet_faces := fun s hs ↦ ⟨K'.nonempty_of_mem_faces hs.1, fun u hu hne ↦
        ⟨K'.down_closed hs.1 hu hne, (convexHull_mono (Finset.coe_subset.2 hu)).trans hs.2⟩⟩
      indep := fun hs ↦ K'.indep hs.1
      inter_subset_convexHull := fun hs ht ↦ K'.inter_subset_convexHull hs.1 ht.1 }
  have hK₂ : K₂.faces.Finite := hK'.subset fun s hs ↦ hs.1
  have hsp : D = K₂.space := by
    refine Subset.antisymm (fun y hy ↦ ?_) fun y hy ↦ ?_
    · have hyK : y ∈ K'.space := by
        rw [hsub.space_eq]
        obtain ⟨x, hx, rfl⟩ := hy
        exact hj.mapsTo hx
      obtain ⟨t, ht, hyt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hyK
      obtain ⟨s, hst, hne, hys⟩ := exists_mem_openFace hyt
      have hs := K'.down_closed ht hst hne
      exact Geometry.SimplicialComplex.mem_space_iff.2
        ⟨s, ⟨hs, hcl s hs (.inr ⟨y, hys, hy⟩)⟩, openFace_subset_convexHull s hys⟩
    · obtain ⟨s, hs, hys⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hy
      exact hs.2 hys
  obtain ⟨hT, hrim, hsimp⟩ :=
    isDisc_topFaces_of_image_eq hK₂ hj.isPiecewiseAffineOn hj.injOn hsp
  set T := topFaces hK₂ 2
  have hTK : ∀ t ∈ T, t ∈ K'.faces ∧ convexHull ℝ (t : Set E) ⊆ D := fun t ht ↦
    ((mem_topFaces hK₂).1 ht).1
  refine ⟨K', hK', hsub, T, hT, fun t ht ↦ (hTK t ht).1, fun s hs hsV ↦ ?_, fun s hs ↦ ?_, hrim⟩
  · have hsD : (s : Set E) ⊆ D := fun v hv ↦ by
      obtain ⟨t, ht, hvt⟩ := mem_vertices.1 (hsV (Finset.mem_coe.1 hv))
      exact (hTK t ht).2 (subset_convexHull ℝ _ hvt)
    have hs₂ : s ∈ simplices T := by
      rw [hsimp, hK₂.mem_toFinset]
      exact ⟨hs, hcl s hs (.inl hsD)⟩
    exact (mem_simplices.1 hs₂).2
  · rw [hsimp, hK₂.mem_toFinset] at hs
    rw [hsub.space_eq]
    constructor
    · intro h
      obtain ⟨y, hy⟩ := openFace_nonempty (K'.nonempty_of_mem_faces hs.1)
      have hyr : y ∈ j '' plSphere 1 := hj.inter_plBoundary ▸
        ⟨hs.2 (openFace_subset_convexHull s hy), h (openFace_subset_convexHull s hy)⟩
      rw [← hrim] at hyr
      obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 hyr
      obtain ⟨-, t, ht, het⟩ := mem_edges.1 (TriangleSurface.mem_boundary.1 he).1
      have hne : e.Nonempty := Finset.coe_nonempty.1
        ((convexHull_nonempty_iff (𝕜 := ℝ)).1 ⟨y, hye⟩)
      exact mem_simplices.2 ⟨K'.nonempty_of_mem_faces hs.1, e, he,
        face_subset_of_mem hs.1 (K'.down_closed (hTK t ht).1 het hne) hy hye⟩
    · intro h
      obtain ⟨-, e, he, hse⟩ := mem_simplices.1 h
      refine (convexHull_mono (Finset.coe_subset.2 hse)).trans fun y hy ↦ ?_
      have hy' : y ∈ j '' plSphere 1 := hrim ▸ mem_iUnion₂.2 ⟨e, he, hy⟩
      rw [← hj.inter_plBoundary] at hy'
      exact hy'.2

/-- A piecewise-linear disc with essential rim in an open part of the boundary gives such a disc
which is an open piece of the zero set of a map given by non-zero values at the vertices of a
subdivision. -/
theorem exists_disc_eq_zero_set (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
    (hR : ∃ U, IsOpen U ∧ R = plBoundary 3 K.space ∩ U) (ρ : C(R, Y))
    {j : (Fin 2 → ℝ) → E} (hj : IsPLDiscIn K.space R j)
    (hess : IsEssential R ρ (j '' plSphere 1)) :
    ∃ (K' : Geometry.SimplicialComplex ℝ E) (h : E → ℝ) (j' : (Fin 2 → ℝ) → E),
      K'.faces.Finite ∧ IsSubdivision K' K ∧ (∀ v, h v ≠ 0) ∧ IsPLDiscIn K.space R j' ∧
      IsEssential R ρ (j' '' plSphere 1) ∧
      ∃ U, IsOpen U ∧ j' '' plBall 2 = U ∩ {x | x ∈ K.space ∧ vertexMap K' h x = 0} := by
  classical
  obtain ⟨K', hK', hsub, T, hT, hTK, hfull, hbd, hrim⟩ := exists_full_disc_of_isPLDiscIn hK hj
  rw [← hsub.space_eq] at hX hR ⊢
  obtain ⟨ε, hε, hpush⟩ :=
    exists_pushed_disc hK' hX hT hTK hfull (.inl hbd) hR ρ (hrim.symm ▸ hess)
  obtain ⟨j', hj', hess', hU⟩ := hpush (fun v ↦ if v ∈ vertices T then ε / 2 else -1)
    (fun v hv ↦ by simp [hv, hε]) (fun b _ hb ↦ by simp [hb])
    (fun v hv b _ hb ↦ by simp [hv, hb, hε])
  refine ⟨K', _, j', hK', hsub, fun v ↦ ?_, hj', hess', hU⟩
  split_ifs <;> simp [hε.ne']

end Canon
