/-
Injective maps from open surfaces to subspaces of surfaces.
-/
import Canon.Lemmas.Surface.PlanarPoint
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Injective maps of surfaces

An injective continuous map from a surface without boundary to a space all of whose points are
planar is open, and into a subspace of such a space it is an open embedding with planar image.

## Main results

* `StableMappingClass.EarleEells.isOpenEmbedding_of_injective_into`.
-/

open Set Filter Topology Function

namespace StableMappingClass.EarleEells

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Z : Type*} [TopologicalSpace Z]

/-- Invariance of domain. -/
theorem isOpenMap_of_injective (hZ : ∀ z : Z, Surface.IsPlanarAt z) {f : M → Z}
    (hf : Continuous f) (hi : Injective f) : IsOpenMap f := by
  intro U hU
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨ψ, hψ⟩ := hZ (f p)
  set φ := chartAt ℂ p
  set V : Set ℂ := φ.target ∩ φ.symm ⁻¹' (U ∩ f ⁻¹' ψ.source)
  have hVo : IsOpen V := φ.isOpen_inter_preimage_symm (hU.inter (ψ.open_source.preimage hf))
  have hc : ContinuousOn (ψ ∘ f ∘ φ.symm) V :=
    ψ.continuousOn.comp (hf.comp_continuousOn (φ.continuousOn_symm.mono inter_subset_left))
      fun v hv => hv.2.2
  have hinj : InjOn (ψ ∘ f ∘ φ.symm) V := fun v hv w hw h =>
    φ.symm.injOn hv.1 hw.1 (hi (ψ.injOn hv.2.2 hw.2.2 h))
  have hopen := isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two
    Complex.finrank_real_complex finrank_euclideanSpace_fin hVo hc hinj
  have hsub : ψ ∘ f ∘ φ.symm '' V ⊆ ψ.target := by
    rintro _ ⟨v, hv, rfl⟩
    exact ψ.map_source hv.2.2
  refine mem_of_superset ((ψ.isOpen_image_symm_of_subset_target hopen hsub).mem_nhds
    ⟨ψ (f p), ⟨φ p, ⟨φ.map_source (mem_chart_source ℂ p), ?_⟩, ?_⟩, ψ.left_inv hψ⟩) ?_
  · rw [mem_preimage, φ.left_inv (mem_chart_source ℂ p)]
    exact ⟨hp, hψ⟩
  · simp [φ.left_inv (mem_chart_source ℂ p)]
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨φ.symm v, hv.2.1, (ψ.left_inv hv.2.2).symm⟩

/-- An injective continuous map into a space which embeds in a surface is an open embedding, and
its image consists of planar points. -/
theorem isOpenEmbedding_of_injective_into {Y : Type*} [TopologicalSpace Y]
    (hZ : ∀ z : Z, Surface.IsPlanarAt z) {A : Set Z} (e : Y ≃ₜ A) {f : M → Y}
    (hf : Continuous f) (hi : Injective f) :
    IsOpenEmbedding f ∧ ∀ p, Surface.IsPlanarAt (f p) := by
  set F : M → Z := fun p => (e (f p) : Z)
  have hFc : Continuous F := continuous_subtype_val.comp (e.continuous.comp hf)
  have hFi : Injective F := Subtype.val_injective.comp (e.injective.comp hi)
  have hFo := isOpenMap_of_injective hZ hFc hFi
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hf hi fun U hU => ?_, fun p => ?_⟩
  · have h : f '' U = (fun y => (e y : Z)) ⁻¹' (F '' U) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩
      · rintro ⟨p, hp, h⟩
        exact ⟨p, hp, e.injective (Subtype.ext h)⟩
    rw [h]
    exact (hFo U hU).preimage (continuous_subtype_val.comp e.continuous)
  · have hint : F p ∈ interior A :=
      interior_maximal (range_subset_iff.2 fun q => (e (f q)).2) hFo.isOpen_range
        (mem_range_self p)
    exact (Surface.isPlanarAt_homeomorph_iff e).1 ((hZ (F p)).of_mem_interior hint)

end StableMappingClass.EarleEells
