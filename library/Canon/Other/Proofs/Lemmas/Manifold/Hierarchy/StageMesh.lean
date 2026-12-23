import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageChain
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.IsMesh
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Stages in a mesh

The stages of a chain in a 3-manifold are compared with a mesh around the outermost of them, and
are read on its complex through the map of the mesh. In general position their edges cross the
edges of the complex in finitely many points, whose number is the weight; the pieces in the
tetrahedra are discs when each is a disc with its rim, and nothing else, on the facets of its
tetrahedron.

## Main definitions

* `Canon.Chartwise.IsTransverseTo`: transverse to all faces.
* `Canon.Chartwise.IsMeshed`: the first stage is inside the mesh, the others are transverse to it.
* `Canon.Chartwise.stageWeight`: the points of the later edges on the edges of the mesh.
* `Canon.Chartwise.HasDiscPieces`
-/

open Set Metric Geometry
open scoped Manifold ContDiff Topology

namespace Canon.Chartwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At every zero on a face the derivative does not vanish on all directions of the face; so there
is no zero at a vertex. -/
def IsTransverseTo (K : SimplicialComplex ℝ E) (f : E → ℝ) : Prop :=
  ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E), f x = 0 →
    ∃ v ∈ vectorSpan ℝ (s : Set E), fderiv ℝ f x v ≠ 0

section

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The stages `h 0, …, h n` are meshed by `K` and `φ`: the first is inside the mesh and the edges
of the others, read on the complex, are in general position. -/
structure IsMeshed (K : SimplicialComplex ℝ E) (φ : E → N) (h : ℕ → N → ℝ) (n : ℕ) : Prop where
  isMesh : IsMesh K φ
  zero_subset : {x | 0 ≤ h 0 x} ⊆ interior (φ '' K.space)
  isTransverseTo : ∀ j ∈ Finset.Icc 1 n, IsTransverseTo K (h j ∘ φ)

end

variable (K : SimplicialComplex ℝ E) (h : ℕ → E → ℝ) (n : ℕ)

/-- The number of points in which the zeros of the functions `1, …, n` cross the edges of `K`. -/
noncomputable def stageWeight : ℕ :=
  ∑ j ∈ Finset.Icc 1 n, {x | h j x = 0 ∧
    ∃ s ∈ K.faces, s.card = 2 ∧ x ∈ convexHull ℝ (s : Set E)}.ncard

/-- Every component of the zeros of one of the functions `1, …, n` in a tetrahedron of `K` is a
disc that meets the facets of the tetrahedron exactly in its rim. -/
def HasDiscPieces : Prop :=
  ∀ j ∈ Finset.Icc 1 n, ∀ s ∈ K.faces, s.card = 4 →
    ∀ x ∈ {y | h j y = 0} ∩ convexHull ℝ (s : Set E),
      ∃ e : closedBall (0 : ℂ) 1 ≃ₜ connectedComponentIn
          ({y | h j y = 0} ∩ convexHull ℝ (s : Set E)) x,
        ∀ z, (∃ v ∈ s, (e z).1 ∈ convexHull ℝ ((s : Set E) \ {v})) ↔ ‖z.1‖ = 1

variable {K h n}

/-- A function transverse to all faces has no zero at a vertex. -/
theorem IsTransverseTo.apply_vertex_ne_zero {f : E → ℝ} (hf : IsTransverseTo K f) {v : E}
    (hv : {v} ∈ K.faces) : f v ≠ 0 := by
  intro h0
  obtain ⟨w, hw, hne⟩ := hf {v} hv v (subset_convexHull ℝ _ (Finset.mem_coe.2 (by simp))) h0
  rw [Finset.coe_singleton, vectorSpan_singleton, Submodule.mem_bot] at hw
  exact hne (by rw [hw, map_zero])

/-- Transversality depends only on the function near the space of the complex. -/
theorem IsTransverseTo.congr {f g : E → ℝ} (hf : IsTransverseTo K f)
    (hfg : g =ᶠ[𝓝ˢ K.space] f) : IsTransverseTo K g := fun s hs x hx h0 => by
  have hev : g =ᶠ[𝓝 x] f := hfg.filter_mono (nhds_le_nhdsSet (K.convexHull_subset_space hs hx))
  rw [hev.fderiv_eq]
  exact hf s hs x hx (hev.self_of_nhds.symm.trans h0)

namespace IsMeshed

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {φ : E → N} {h : ℕ → N → ℝ} {g : ℕ → N → Circle} {O : Set N}

/-- The complex of a mesh is finite. -/
theorem finite (hm : IsMeshed K φ h n) : K.faces.Finite :=
  hm.isMesh.finite

/-- The later stages lie inside the mesh too. -/
theorem subset_interior (hm : IsMeshed K φ h n) (hc : IsStageChain O h g n) {j : ℕ} (hj : j ≤ n) :
    {x | 0 ≤ h j x} ⊆ interior (φ '' K.space) :=
  (hc.subset_of_le (Nat.zero_le j) hj).trans hm.zero_subset

/-- A stage read on the complex is smooth near its space. -/
theorem isSmoothNear (hm : IsMeshed K φ h n) (hc : IsStageChain O h g n) {j : ℕ} (hj : j ≤ n) :
    IsSmoothNear K (h j ∘ φ) :=
  hm.isMesh.isSmoothNear (hc.isCompactSide j hj).contMDiff

/-- A later stage read on the complex agrees near it with a smooth transverse function. -/
theorem exists_contDiff [FiniteDimensional ℝ E] (hm : IsMeshed K φ h n)
    (hc : IsStageChain O h g n) {j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ F =ᶠ[𝓝ˢ K.space] h j ∘ φ ∧ IsTransverseTo K F := by
  obtain ⟨F, hF, heq⟩ := (hm.isSmoothNear hc (Finset.mem_Icc.1 hj).2).exists_contDiff hm.finite
  exact ⟨F, hF, heq, (hm.isTransverseTo j hj).congr heq⟩

/-- Near a point of the space whose image is inside the mesh the faces through the point cover the
manifold near the image. -/
theorem eventually_mem_faces [T2Space N] (hm : IsMeshed K φ h n) {y : E} (hy : y ∈ K.space)
    (hyi : φ y ∈ interior (φ '' K.space)) :
    ∀ᶠ z in 𝓝 (φ y), ∃ t ∈ K.faces, y ∈ convexHull ℝ (t : Set E) ∧
      z ∈ φ '' convexHull ℝ (t : Set E) := by
  have hcont := hm.isMesh.isSmoothComplex.continuousOn
  have hev : ∀ᶠ z in 𝓝 (φ y), ∀ t ∈ K.faces, y ∉ convexHull ℝ (t : Set E) →
      z ∉ φ '' convexHull ℝ (t : Set E) := by
    refine (Filter.eventually_all_finite hm.finite).2 fun t ht => ?_
    by_cases hyt : y ∈ convexHull ℝ (t : Set E)
    · exact Filter.Eventually.of_forall fun z hz => absurd hyt hz
    · refine Filter.mem_of_superset
        (((t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image_of_continuousOn
        (hcont.mono (K.convexHull_subset_space ht))).isClosed.isOpen_compl.mem_nhds ?_)
        fun z hz _ => hz
      rintro ⟨x, hx, hxy⟩
      exact hyt (hm.isMesh.injOn (K.convexHull_subset_space ht hx) hy hxy ▸ hx)
  filter_upwards [hev, mem_interior_iff_mem_nhds.1 hyi] with z hz hzK
  obtain ⟨x, hx, rfl⟩ := hzK
  obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
  exact ⟨t, ht, by_contra fun h' => hz t ht h' (mem_image_of_mem φ hxt), mem_image_of_mem φ hxt⟩

end IsMeshed

end Canon.Chartwise
