/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.CodimensionZero
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Immersions of codimension zero reach interior points only

An immersion of a manifold without boundary, modelled on a finite-dimensional normed space, into
a manifold with boundary of the same dimension sends every point to an interior point.  So the
range of a ball chart of a manifold with boundary, a smooth embedding of `ℝᵐ` into a manifold of
dimension `m`, misses the boundary.

## Main statements

* `Manifold.IsImmersionAt.isInteriorPoint_of_finrank_eq`: the image of the point is interior.
* `Manifold.IsSmoothEmbedding.notMem_boundary_of_finrank_eq`: a smooth embedding of a space of
  the dimension of the target takes no value on the boundary.
* `Manifold.IsImmersionAt.mfderiv_injective`: the differential of an immersion at a point,
  between manifolds with any models, is injective.
-/

open Set Function
open scoped Topology Manifold ContDiff

namespace Manifold

variable {E E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {J : ModelWithCorners ℝ E'' H''} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace H'' N] {k : WithTop ℕ∞} {f : M → N}

/-- A map that is an immersion at `x`, from a manifold modelled on a normed space into a manifold
with boundary of the same finite dimension, sends `x` to an interior point: in suitable charts it
is a linear isomorphism, so that the chart of the target covers a neighbourhood of the image of
`x` in the model vector space. -/
theorem IsImmersionAt.isInteriorPoint_of_finrank_eq [IsManifold J k N] (hk : k ≠ 0)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E'') {x : M}
    (hf : IsImmersionAt 𝓘(ℝ, E) J k f x) : J.IsInteriorPoint (f x) := by
  obtain ⟨F, _, _, hF⟩ := hf
  set φ := hF.domChart
  set ψ := hF.codChart
  let g : E →L[ℝ] E'' := (hF.equiv : (E × F) →L[ℝ] E'').comp (ContinuousLinearMap.inl ℝ E F)
  have hg : IsOpenMap g := by
    apply ContinuousLinearMap.isOpenMap
    have hinj : Function.Injective (g : E →ₗ[ℝ] E'') := fun u w huw =>
      (Prod.mk.inj (hF.equiv.injective huw)).1
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
  have hxφ : x ∈ φ.source := hF.mem_domChart_source
  have key : ∀ u ∈ (φ.extend 𝓘(ℝ, E)).target, f ((φ.extend 𝓘(ℝ, E)).symm u) ∈ ψ.source ∧
      ψ.extend J (f ((φ.extend 𝓘(ℝ, E)).symm u)) = g u := fun u hu => by
    have hp : (φ.extend 𝓘(ℝ, E)).symm u ∈ φ.source := by
      have := (φ.extend 𝓘(ℝ, E)).map_target hu
      rwa [φ.extend_source] at this
    exact ⟨hF.source_subset_preimage_source hp, hF.writtenInCharts hu⟩
  have hO : IsOpen (φ.extend 𝓘(ℝ, E)).target := by
    rw [φ.extend_target]
    simpa using φ.open_target
  have hx0 : φ.extend 𝓘(ℝ, E) x ∈ (φ.extend 𝓘(ℝ, E)).target :=
    (φ.extend 𝓘(ℝ, E)).map_source (by rwa [φ.extend_source])
  have hsub : g '' (φ.extend 𝓘(ℝ, E)).target ⊆ (ψ.extend J).target := by
    rintro _ ⟨u, hu, rfl⟩
    rw [← (key u hu).2]
    exact (ψ.extend J).map_source (by rw [ψ.extend_source]; exact (key u hu).1)
  have h0 : ψ.extend J (f x) ∈ interior (ψ.extend J).target := by
    refine mem_interior.2 ⟨_, hsub, hg _ hO, ?_⟩
    have := (key _ hx0).2
    rw [(φ.extend 𝓘(ℝ, E)).left_inv (by rwa [φ.extend_source])] at this
    exact ⟨_, hx0, this.symm⟩
  exact ModelWithCorners.isInteriorPoint_iff.2 <|
    mem_interior_extend_target_of_mem_maximalAtlas hk hF.codChart_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (f x)) hF.mem_codChart_source (mem_chart_source _ (f x))
      h0

/-- A smooth embedding of a manifold modelled on a normed space into a manifold with boundary of
the same finite dimension takes no value on the boundary. -/
theorem IsSmoothEmbedding.notMem_boundary_of_finrank_eq [IsManifold J k N] (hk : k ≠ 0)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E'') (hf : IsSmoothEmbedding 𝓘(ℝ, E) J k f)
    (x : M) : f x ∉ J.boundary N := fun hx =>
  (J.isBoundaryPoint_iff_not_isInteriorPoint (f x)).1 hx
    ((hf.isImmersion.isImmersionAt x).isInteriorPoint_of_finrank_eq hk hdim)

section ImmersionDifferential

universe u

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} {E'' : Type u} {F : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {H : Type*} [TopologicalSpace H] {G : Type*}
  [TopologicalSpace G] {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E'' G}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  {k : WithTop ℕ∞} {f : M → N} {x : M}

/-- The differential of an immersion at a point, between manifolds with any models, is injective:
in the charts of the immersion the map is a linear injection, and the differentials of the
charts are injective. -/
theorem IsImmersionAtOfComplement.mfderiv_injective [IsManifold I k M] [IsManifold J k N]
    (hk : k ≠ 0) (h : IsImmersionAtOfComplement F I J k f x) :
    Injective (mfderiv I J f x) := by
  have h1 : (1 : WithTop ℕ∞) ≤ k := ENat.one_le_iff_ne_zero_withTop.mpr hk
  set φ := h.domChart with hφ
  set ψ := h.codChart with hψ
  have hx : x ∈ φ.source := h.mem_domChart_source
  have hfx : f x ∈ ψ.source := h.mem_codChart_source
  have hφm : φ ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le h1 h.domChart_mem_maximalAtlas
  have hψm : ψ ∈ IsManifold.maximalAtlas J 1 N :=
    IsManifold.maximalAtlas_subset_of_le h1 h.codChart_mem_maximalAtlas
  have hφd : φ.MDifferentiable I I :=
    ⟨fun y hy => (mdifferentiableAt_of_mem_maximalAtlas hφm hy).mdifferentiableWithinAt,
      fun y hy => (mdifferentiableAt_symm_of_mem_maximalAtlas hφm hy).mdifferentiableWithinAt⟩
  have hfd : MDifferentiableAt I J f x := h.contMDiffAt.mdifferentiableAt hk
  have hψd : MDifferentiableAt J 𝓘(𝕜, E'') (ψ.extend J) (f x) :=
    ((ψ.contMDiffOn_extend hψm).contMDiffAt (ψ.open_source.mem_nhds hfx)).mdifferentiableAt
      one_ne_zero
  -- the linear inclusion `u ↦ equiv (u, 0)`
  let ι : E →L[𝕜] E'' := (h.equiv : (E × F) →L[𝕜] E'').comp (ContinuousLinearMap.inl 𝕜 E F)
  have hι : Injective ι := fun u v huv => by
    have := h.equiv.injective huv
    simpa using this
  -- the identity `ψ ∘ f = ι ∘ I ∘ φ` near `x`
  have heq : ((ψ.extend J) ∘ f) =ᶠ[𝓝 x] (ι ∘ (I ∘ φ)) := by
    filter_upwards [φ.open_source.mem_nhds hx] with y hy
    have hu : φ.extend I y ∈ (φ.extend I).target :=
      (φ.extend I).map_source (by rwa [φ.extend_source])
    have := h.writtenInCharts hu
    have hy' : h.domChart.symm (φ y) = y := φ.left_inv hy
    simpa [ι, hy'] using this
  have hcomp1 : mfderiv I 𝓘(𝕜, E'') ((ψ.extend J) ∘ f) x =
      (mfderiv J 𝓘(𝕜, E'') (ψ.extend J) (f x)).comp (mfderiv I J f x) :=
    mfderiv_comp x hψd hfd
  have hIφ : MDifferentiableAt I 𝓘(𝕜, E) (I ∘ φ) x :=
    I.mdifferentiableAt.comp x (hφd.mdifferentiableAt hx)
  have hcomp3 : mfderiv I 𝓘(𝕜, E) (I ∘ φ) x =
      (mfderiv I 𝓘(𝕜, E) I (φ x)).comp (mfderiv I I φ x) :=
    mfderiv_comp x I.mdifferentiableAt (hφd.mdifferentiableAt hx)
  have hιd : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E'') ι ((I ∘ φ) x) :=
    ι.contMDiff.mdifferentiableAt (n := 1) one_ne_zero
  have hcomp2 : mfderiv I 𝓘(𝕜, E'') (ι ∘ (I ∘ φ)) x =
      (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') ι ((I ∘ φ) x)).comp (mfderiv I 𝓘(𝕜, E) (I ∘ φ) x) :=
    mfderiv_comp x hιd hIφ
  have hιf : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') ι ((I ∘ φ) x) = ι := by
    rw [mfderiv_eq_fderiv]; exact ι.fderiv
  have hI : mfderiv I 𝓘(𝕜, E) I (φ x) = ContinuousLinearMap.id 𝕜 _ := I.hasMFDerivAt.mfderiv
  intro v w hvw
  have key : mfderiv I 𝓘(𝕜, E'') ((ψ.extend J) ∘ f) x v =
      mfderiv I 𝓘(𝕜, E'') ((ψ.extend J) ∘ f) x w := by
    rw [hcomp1]
    show (mfderiv J 𝓘(𝕜, E'') (ψ.extend J) (f x)) ((mfderiv I J f x) v) =
      (mfderiv J 𝓘(𝕜, E'') (ψ.extend J) (f x)) ((mfderiv I J f x) w)
    rw [hvw]
  rw [heq.mfderiv_eq, hcomp2, hιf, hcomp3, hI] at key
  exact hφd.mfderiv_injective hx (hι key)

/-- The differential of an immersion at a point is injective. -/
theorem IsImmersionAt.mfderiv_injective [IsManifold I k M] [IsManifold J k N] (hk : k ≠ 0)
    (h : IsImmersionAt I J k f x) : Injective (mfderiv I J f x) := by
  obtain ⟨F, _, _, hF⟩ := h
  exact hF.mfderiv_injective hk

end ImmersionDifferential

end Manifold
