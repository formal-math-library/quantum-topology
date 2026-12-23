/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Geometry/Manifold/IsManifold/InteriorBoundary.lean
  Copyright (c) 2023 Michael Rothgang. Authors: Michael Rothgang, Ben Eltschig
-/
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Immersions of codimension zero

A point of a manifold with boundary that is an interior point is sent into the interior of the
model half-space by every chart of the maximal atlas, and an immersion of an `n`-manifold with
boundary into an `n`-dimensional vector space maps a neighbourhood of such a point onto a
neighbourhood of its image.
-/

open Set Function
open scoped Topology Manifold ContDiff

namespace Manifold

section ChartIndependence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : WithTop ℕ∞} {e e' : OpenPartialHomeomorph M H} {x : M}

/-- For two charts `e`, `e'` of the maximal atlas around a point `x` of a `C¹` manifold, if `e`
maps `x` to the interior of the model space, then so does `e'`. -/
theorem mem_interior_extend_target_of_mem_maximalAtlas (hn : n ≠ 0)
    (he : e ∈ IsManifold.maximalAtlas I n M) (he' : e' ∈ IsManifold.maximalAtlas I n M)
    (hex : x ∈ e.source) (hex' : x ∈ e'.source)
    (hx : e.extend I x ∈ interior (e.extend I).target) :
    e'.extend I x ∈ interior (e'.extend I).target := by
  let φ := I.extendCoordChange e e'
  have hφ : ContDiffOn ℝ n φ φ.source := ModelWithCorners.contDiffOn_extendCoordChange he he'
  suffices h : Function.Surjective (fderivWithin ℝ φ φ.source (e.extend I x)) →
      e'.extend I x ∈ interior (range I) by
    refine e'.mem_interior_extend_target (by simp [hex']) <| h ?_
    exact (ModelWithCorners.isInvertible_fderivWithin_extendCoordChange hn he he' <| by
      simp [hex, hex']).surjective
  intro hφx'
  have hφx : φ.source ∈ 𝓝 (e.extend I x) := by
    simp_rw [φ, ModelWithCorners.extendCoordChange, PartialEquiv.trans_source,
      PartialEquiv.symm_source, Filter.inter_mem_iff, mem_interior_iff_mem_nhds.1 hx, true_and,
      e'.extend_source]
    exact e.extend_preimage_mem_nhds hex <| e'.open_source.mem_nhds hex'
  rw [fderivWithin_of_mem_nhds hφx] at hφx'
  rw [show e'.extend I x = φ (e.extend I x) by simp [φ, hex]]
  replace hφ := (hφ.differentiableOn hn).differentiableAt hφx
  exact hφ.mem_interior_convex_of_surjective_fderiv hφx I.convex_range I.isClosed_range
    I.nonempty_interior (φ.mapsTo.mono_right <| by simp [φ, inter_assoc]) hφx'

end ChartIndependence

section CodimensionZero

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {n : ℕ}
  [NeZero n] {M : Set W} [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- If the inclusion of a subset `M` of an `n`-dimensional space `W` is an immersion of an
`n`-manifold with boundary, then `M` is a neighbourhood in `W` of each of its interior points. -/
theorem mem_nhds_of_isImmersion_of_isInteriorPoint (hW : Module.finrank ℝ W = n)
    (hf : IsImmersion (𝓡∂ n) 𝓘(ℝ, W) ∞ (Subtype.val : M → W)) {x : M}
    (hx : (𝓡∂ n).IsInteriorPoint x) : M ∈ 𝓝 (x : W) := by
  obtain ⟨F, _, _, hF⟩ := hf.isImmersionAt x
  set φ := hF.domChart
  set ψ := hF.codChart
  let g : EuclideanSpace ℝ (Fin n) →L[ℝ] W :=
    (hF.equiv : (EuclideanSpace ℝ (Fin n) × F) →L[ℝ] W).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) F)
  have hg : IsOpenMap g := by
    apply ContinuousLinearMap.isOpenMap
    have hinj : Function.Injective (g : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] W) := fun u w huw =>
      (Prod.mk.inj (hF.equiv.injective huw)).1
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hW])).1 hinj
  have hxφ : x ∈ φ.source := hF.mem_domChart_source
  have h0 : φ.extend (𝓡∂ n) x ∈ interior (φ.extend (𝓡∂ n)).target :=
    mem_interior_extend_target_of_mem_maximalAtlas (by simp)
      (IsManifold.chart_mem_maximalAtlas x) hF.domChart_mem_maximalAtlas (mem_chart_source _ x)
      hxφ (ModelWithCorners.isInteriorPoint_iff.1 hx)
  have key : ∀ u ∈ (φ.extend (𝓡∂ n)).target, ((φ.extend (𝓡∂ n)).symm u : W) ∈ ψ.source ∧
      ψ ((φ.extend (𝓡∂ n)).symm u : W) = g u := fun u hu => by
    have hp : (φ.extend (𝓡∂ n)).symm u ∈ φ.source := by
      have := (φ.extend (𝓡∂ n)).map_target hu
      rwa [φ.extend_source] at this
    refine ⟨hF.source_subset_preimage_source hp, ?_⟩
    have h1 := hF.writtenInCharts hu
    rw [show g u = hF.equiv (u, 0) from rfl]
    simpa using h1
  set O := interior (φ.extend (𝓡∂ n)).target
  have hsub : g '' O ⊆ ψ.target := by
    rintro _ ⟨u, hu, rfl⟩
    have := key u (interior_subset hu)
    rw [← this.2]
    exact ψ.map_source this.1
  refine mem_nhds_iff.2 ⟨ψ.symm '' (g '' O), ?_,
    ψ.isOpen_image_symm_of_subset_target (hg _ isOpen_interior) hsub, ?_⟩
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have := key u (interior_subset hu)
    rw [← this.2, ψ.left_inv this.1]
    exact ((φ.extend (𝓡∂ n)).symm u).2
  · refine ⟨g (φ.extend (𝓡∂ n) x), ⟨_, h0, rfl⟩, ?_⟩
    have := key _ (interior_subset h0)
    rw [(φ.extend (𝓡∂ n)).left_inv (by rwa [φ.extend_source])] at this
    rw [← this.2, ψ.left_inv this.1]

end CodimensionZero

end Manifold
