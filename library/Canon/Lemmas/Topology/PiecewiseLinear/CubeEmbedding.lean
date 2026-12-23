/-
Facts on PL embeddings of cubes used by the tests of local flatness and handle decompositions.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.SimpleModels
import Canon.Lemmas.Brouwer.InvarianceOfDimension

/-!
# PL embedded cubes

* `Geometry.SimplicialComplex.IsPLEmbeddingOn.continuousOn`: PL embeddings are continuous.
* `Geometry.SimplicialComplex.IsPLEmbeddingOn.continuousOn_invFunOn`: so are their inverses.
* `Geometry.SimplicialComplex.mem_interior_image_cube`: a cube embedded in a space of its own
  dimension is a neighbourhood of the image of its centre.
* `Geometry.SimplicialComplex.isPLEmbeddingOn_translate`: translations of a cube.
-/

noncomputable section

namespace Geometry.SimplicialComplex

open Set Topology Filter Module

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A PL embedding is continuous. -/
theorem IsPLEmbeddingOn.continuousOn {X : Set E} {f : E → F} (hf : IsPLEmbeddingOn X f) :
    ContinuousOn f X := by
  obtain ⟨-, T, rfl, -, S, hS, hST, hS'⟩ := hf
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_of_forall_faces_exists_affineMap S hS hST (fun x : T.space => f x) hS'

/-- The inverse of a PL embedding of a compact set is continuous on the image. -/
theorem IsPLEmbeddingOn.continuousOn_invFunOn [Nonempty E] {X : Set E} {f : E → F}
    (hf : IsPLEmbeddingOn X f) (hX : IsCompact X) :
    ContinuousOn (Function.invFunOn f X) (f '' X) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨f '' (X ∩ t),
    ((hX.inter_right ht).image_of_continuousOn (hf.continuousOn.mono inter_subset_left)).isClosed,
    ?_⟩
  ext y
  constructor
  · rintro ⟨hy, p, hp, rfl⟩
    exact ⟨⟨p, ⟨hp, by simpa [hf.1.leftInvOn_invFunOn hp] using hy⟩, rfl⟩, p, hp, rfl⟩
  · rintro ⟨⟨p, ⟨hp, hpt⟩, rfl⟩, -⟩
    exact ⟨by simpa [hf.1.leftInvOn_invFunOn hp] using hpt, p, hp, rfl⟩

/-- The centre of the cube is an interior point. -/
theorem zero_mem_interior_cube (n : ℕ) : (0 : Fin n → ℝ) ∈ interior (Icc (-1) 1) :=
  mem_interior_iff_mem_nhds.2 <| mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) fun p hp =>
    ⟨fun i => (abs_le.1 ((norm_le_pi_norm p i).trans (by simpa using hp))).1,
      fun i => (abs_le.1 ((norm_le_pi_norm p i).trans (by simpa using hp))).2⟩

/-- A PL embedding of a cube in a space of the same dimension covers a neighbourhood of the image
of the centre. -/
theorem mem_interior_image_cube [FiniteDimensional ℝ F] {n : ℕ} (h : finrank ℝ F = n)
    {g : (Fin n → ℝ) → F} (hg : IsPLEmbeddingOn (Icc (-1) 1) g) :
    g 0 ∈ interior (g '' Icc (-1) 1) :=
  Brouwer.mem_interior_image_of_injOn (by simp [h]) hg.continuousOn hg.1
    (zero_mem_interior_cube n)

/-- A translation is a PL embedding of the cube. -/
theorem isPLEmbeddingOn_translate {n : ℕ} (x : Fin n → ℝ) :
    IsPLEmbeddingOn (Icc (-1 : Fin n → ℝ) 1) fun p => x + p := by
  convert isPLEmbeddingOn_affine (isCompactPolyhedron_Icc (-1 : Fin n → ℝ) 1)
    (AffineMap.const ℝ (Fin n → ℝ) x + AffineMap.id ℝ (Fin n → ℝ))
    (fun p _ q _ h => add_left_cancel h) using 0
  rfl

/-- The translated cube is a neighbourhood of the new centre. -/
theorem image_translate_mem_nhds {n : ℕ} (x : Fin n → ℝ) :
    (fun p => x + p) '' Icc (-1) 1 ∈ 𝓝 x := by
  have := (Homeomorph.addLeft x).isOpenMap.image_mem_nhds
    (mem_interior_iff_mem_nhds.1 (zero_mem_interior_cube n))
  simpa using this

end Geometry.SimplicialComplex
