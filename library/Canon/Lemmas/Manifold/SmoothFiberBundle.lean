import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Fibre bundles whose total space is a smooth manifold

Let `E → B` be a fibre bundle with model fibre a real normed space `F` over a smooth manifold
`B`.  Its total space carries the charts built from the local trivialisations of the atlas of
the bundle and the charts of the base.  If these charts make the total space a smooth manifold,
then every local trivialisation of the atlas is a diffeomorphism from its source onto its target
in `B × F`.

## Main statements

* `FiberBundle.trans_prod_mem_atlas`: a local trivialisation of the atlas followed by a chart of
  the base is a chart of the total space.
* `FiberBundle.contMDiffOn_trivialization`, `FiberBundle.contMDiffOn_trivialization_symm`: a
  local trivialisation of the atlas and its inverse are smooth.
* `ContinuousLinearMap.bijective_iff_forall_exists_ne`: in finite dimension a bilinear form with
  trivial kernel is bijective onto the dual.
-/

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace FiberBundle

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E]

omit [NormedSpace ℝ F] in
/-- The chart of the total space of a fibre bundle built from a local trivialisation of the
atlas of the bundle and a chart of the atlas of the base. -/
theorem trans_prod_mem_atlas {e : Trivialization F (π F E)} (he : e ∈ trivializationAtlas F E)
    (b : B) :
    e.toOpenPartialHomeomorph ≫ₕ (chartAt HB b).prod (OpenPartialHomeomorph.refl F) ∈
      atlas (ModelProd HB F) (TotalSpace F E) :=
  Set.mem_image2_of_mem (Set.mem_image_of_mem _ he)
    (Set.mem_image2_of_mem (chart_mem_atlas HB b) (mem_singleton _))

variable [IsManifold IB ∞ B] [IsManifold (IB.prod 𝓘(ℝ, F)) ∞ (TotalSpace F E)]

/-- In a fibre bundle whose total space is a smooth manifold, a local trivialisation of the
atlas is smooth on its source. -/
theorem contMDiffOn_trivialization {e : Trivialization F (π F E)}
    (he : e ∈ trivializationAtlas F E) :
    ContMDiffOn (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) ∞ e e.source := by
  intro x hx
  obtain ⟨ψ, hψ⟩ : ∃ ψ : OpenPartialHomeomorph (B × F) (ModelProd HB F),
      ψ = (chartAt HB x.proj).prod (OpenPartialHomeomorph.refl F) := ⟨_, rfl⟩
  have hψm : ψ ∈ IsManifold.maximalAtlas (IB.prod 𝓘(ℝ, F)) ∞ (B × F) := by
    rw [hψ]
    exact IsManifold.subset_maximalAtlas
      (Set.mem_image2_of_mem (chart_mem_atlas HB x.proj) (mem_singleton _))
  have hΦm : e.toOpenPartialHomeomorph ≫ₕ ψ ∈
      IsManifold.maximalAtlas (IB.prod 𝓘(ℝ, F)) ∞ (TotalSpace F E) := by
    rw [hψ]
    exact IsManifold.subset_maximalAtlas (trans_prod_mem_atlas he x.proj)
  have hxψ : e x ∈ ψ.source := by
    rw [hψ, OpenPartialHomeomorph.prod_source]
    exact ⟨by rw [e.coe_fst hx]; exact mem_chart_source HB x.proj, mem_univ _⟩
  have hxΦ : x ∈ (e.toOpenPartialHomeomorph ≫ₕ ψ).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hx, hxψ⟩
  have h3 : ContMDiffOn (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) ∞
      (ψ.symm ∘ (e.toOpenPartialHomeomorph ≫ₕ ψ)) (e.toOpenPartialHomeomorph ≫ₕ ψ).source :=
    (contMDiffOn_symm_of_mem_maximalAtlas hψm).comp (contMDiffOn_of_mem_maximalAtlas hΦm)
      fun y hy => by
        have h := (e.toOpenPartialHomeomorph ≫ₕ ψ).map_source hy
        rw [OpenPartialHomeomorph.trans_target] at h
        exact h.1
  have hnhds := (e.toOpenPartialHomeomorph ≫ₕ ψ).open_source.mem_nhds hxΦ
  refine ((h3.contMDiffAt hnhds).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hnhds] with y hy
  rw [OpenPartialHomeomorph.trans_source] at hy
  exact (ψ.left_inv hy.2).symm

/-- In a fibre bundle whose total space is a smooth manifold, the inverse of a local
trivialisation of the atlas is smooth on its target. -/
theorem contMDiffOn_trivialization_symm {e : Trivialization F (π F E)}
    (he : e ∈ trivializationAtlas F E) :
    ContMDiffOn (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) ∞ e.toOpenPartialHomeomorph.symm
      e.target := by
  intro p hp
  obtain ⟨ψ, hψ⟩ : ∃ ψ : OpenPartialHomeomorph (B × F) (ModelProd HB F),
      ψ = (chartAt HB p.1).prod (OpenPartialHomeomorph.refl F) := ⟨_, rfl⟩
  have hψm : ψ ∈ IsManifold.maximalAtlas (IB.prod 𝓘(ℝ, F)) ∞ (B × F) := by
    rw [hψ]
    exact IsManifold.subset_maximalAtlas
      (Set.mem_image2_of_mem (chart_mem_atlas HB p.1) (mem_singleton _))
  have hΦm : e.toOpenPartialHomeomorph ≫ₕ ψ ∈
      IsManifold.maximalAtlas (IB.prod 𝓘(ℝ, F)) ∞ (TotalSpace F E) := by
    rw [hψ]
    exact IsManifold.subset_maximalAtlas (trans_prod_mem_atlas he p.1)
  have hpψ : p ∈ ψ.source := by
    rw [hψ, OpenPartialHomeomorph.prod_source]
    exact ⟨mem_chart_source HB p.1, mem_univ _⟩
  have hmaps : ∀ q ∈ ψ.source ∩ e.target, ψ q ∈ (e.toOpenPartialHomeomorph ≫ₕ ψ).target := by
    intro q hq
    rw [OpenPartialHomeomorph.trans_target]
    exact ⟨ψ.map_source hq.1, by rw [mem_preimage, ψ.left_inv hq.1]; exact hq.2⟩
  have h3 : ContMDiffOn (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) ∞
      ((e.toOpenPartialHomeomorph ≫ₕ ψ).symm ∘ ψ) (ψ.source ∩ e.target) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hΦm).comp
      ((contMDiffOn_of_mem_maximalAtlas hψm).mono inter_subset_left) hmaps
  have hnhds : ψ.source ∩ e.target ∈ 𝓝 p :=
    (ψ.open_source.inter e.open_target).mem_nhds ⟨hpψ, hp⟩
  refine ((h3.contMDiffAt hnhds).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hnhds] with q hq
  change e.toOpenPartialHomeomorph.symm q = e.toOpenPartialHomeomorph.symm (ψ.symm (ψ q))
  rw [ψ.left_inv hq.1]

end FiberBundle

/-- On a finite-dimensional real normed space, a continuous bilinear form has trivial kernel
exactly when it is bijective as a map to the dual space. -/
theorem ContinuousLinearMap.bijective_iff_forall_exists_ne {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (H : F →L[ℝ] F →L[ℝ] ℝ) :
    Function.Bijective H ↔ ∀ u : F, u ≠ 0 → ∃ v : F, H u v ≠ 0 := by
  have hfin : Module.finrank ℝ F = Module.finrank ℝ (F →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F) (F' := ℝ)).finrank_eq,
      ← Subspace.dual_finrank_eq (K := ℝ) (V := F)]
  have hinj : Function.Injective H ↔ ∀ u : F, u ≠ 0 → ∃ v : F, H u v ≠ 0 := by
    rw [injective_iff_map_eq_zero]
    constructor
    · intro h u hu
      by_contra hc
      push Not at hc
      exact hu (h u (ContinuousLinearMap.ext fun v => by simpa using hc v))
    · intro h u hu0
      by_contra hu
      obtain ⟨v, hv⟩ := h u hu
      exact hv (by rw [hu0]; rfl)
  rw [← hinj]
  have h := LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
    (f := (H : F →ₗ[ℝ] F →L[ℝ] ℝ))
  exact ⟨fun hb => hb.1, fun hi => ⟨hi, h.1 hi⟩⟩
