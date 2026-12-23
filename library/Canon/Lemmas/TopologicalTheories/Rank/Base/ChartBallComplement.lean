import Canon.Lemmas.Surface.TypeUnion

/-!
# The torus without a ball of a chart

* `FarTopology.Rank.Base.isOfType_compl_chartBall`: the torus without the chart image of the open
  unit ball has type `(1, 1, 0)`, and its boundary is the image of the circle.
* `FarTopology.Rank.Base.mem_compl_chartBall_iff`: a chart point lies off the removed ball exactly
  when its parameter has norm at least one.
-/

open Metric Set Topology Function Filter
open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Rank.Base

variable {X : Type*} [TopologicalSpace X]

variable {ι : ℂ → X} (hι : IsOpenEmbedding ι)

include hι

/-- The torus without the chart image of the open unit ball has type `(1, 1, 0)`, and its boundary
is the image of the circle. -/
theorem isOfType_compl_chartBall [T2Space X] (h : X ≃ₜ Surface.standard 1) :
    Surface.IsOfType ↥(ι '' ball 0 1)ᶜ 1 1 0 ∧
      ∀ x : ↥(ι '' ball 0 1)ᶜ, (x : X) ∈ ι '' sphere 0 1 → ¬ Surface.IsPlanarAt x := by
  classical
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  have he : e '' ball 0 1 = ball 0 1 := by
    show Complex.orthonormalBasisOneI.repr.symm '' ball 0 1 = ball 0 1
    rw [LinearIsometryEquiv.image_ball, map_zero]
  have hD : IsOpenEmbedding (h ∘ ι ∘ e) :=
    h.isOpenEmbedding.comp (hι.comp e.isOpenEmbedding)
  have hset : ((⋃ _ : Fin 1, (h ∘ ι ∘ e) '' ball 0 1) ∪
      ((∅ : Finset (Surface.standard 1)) : Set (Surface.standard 1)))ᶜ = h '' (ι '' ball 0 1)ᶜ := by
    rw [Finset.coe_empty, union_empty, iUnion_const, image_compl_eq h.bijective, image_comp,
      image_comp, he]
  have htype : Surface.IsOfType ↥(ι '' ball 0 1)ᶜ 1 1 0 :=
    ⟨fun _ => h ∘ ι ∘ e, ∅, fun _ => hD, fun i j hij => absurd (Subsingleton.elim i j) hij,
      fun _ => by simp, Finset.card_empty,
      ⟨(h.image _).trans (Homeomorph.setCongr hset.symm)⟩⟩
  refine ⟨htype, fun x hx => ?_⟩
  obtain ⟨ω, hω, hωx⟩ := hx
  have hX : ∀ y : X, Surface.IsPlanarAt y := fun y =>
    (Surface.isPlanarAt_homeomorph_iff h).1 (Surface.StandardModel.exists_chart 1 (h y))
  let c : Circle → X := fun z => ι z
  have hcL : range c ⊆ (ι '' ball 0 1)ᶜ := by
    rintro _ ⟨z, rfl⟩ ⟨ω', hω', e'⟩
    rw [hι.injective e', mem_ball_zero_iff, Circle.norm_coe] at hω'
    exact lt_irrefl _ hω'
  have hrange : range c = ι '' sphere 0 1 := by
    ext y
    exact ⟨fun ⟨z, hz⟩ => ⟨z, z.2, hz⟩, fun ⟨w, hw, hy⟩ => ⟨⟨w, hw⟩, hy⟩⟩
  have hopen : IsOpen ((ι '' ball 0 1)ᶜ \ range c) := by
    rw [hrange, sdiff_eq_compl_inter, ← compl_union, ← image_union, union_comm, ball_union_sphere]
    exact (((isCompact_closedBall _ _).image hι.continuous).isClosed).isOpen_compl
  have key := htype.not_isPlanarAt_of_isOpen_diff hX (c := c)
    (hι.continuous.comp continuous_subtype_val) (fun _ _ e' => Subtype.ext (hι.injective e'))
    hcL hopen ⟨ω, hω⟩
  rwa [show x = ⟨c ⟨ω, hω⟩, hcL (mem_range_self _)⟩ from Subtype.ext hωx.symm]

/-- A chart point lies off the removed ball exactly when its parameter has norm at least one. -/
theorem mem_compl_chartBall_iff {ω : ℂ} : ι ω ∈ (ι '' ball 0 1)ᶜ ↔ 1 ≤ ‖ω‖ := by
  rw [mem_compl_iff, hι.injective.mem_set_image, mem_ball_zero_iff, not_lt]

end FarTopology.Rank.Base

end
