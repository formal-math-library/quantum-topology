/-
Images of open sets of Euclidean space under injective maps into manifolds with boundary.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.TopManifold.Basic

/-!
# Invariance of domain in manifolds with boundary

A map of `ℝⁿ` into an `n`-manifold with boundary that is continuous and injective on an open set
sends it onto an open set, all of whose points have charts in `ℝⁿ`: none is a boundary point.  A
continuous injective map between spaces locally homeomorphic to `ℝⁿ` is open.

## Main results

* `TopManifold.isOpen_image_and_exists_chart_of_injOn`.
* `TopManifold.isOpenMap_of_injective_of_euclidean_charts`.
-/

open Set Topology Filter Module

namespace TopManifold

variable {n : ℕ} {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]

/-- A continuous injective map between spaces locally homeomorphic to `ℝⁿ` is open. -/
theorem isOpenMap_of_injective_of_euclidean_charts
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ φ.source)
    (hM : ∀ y : M, ∃ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), y ∈ ψ.source)
    {g : X → M} (hg : Continuous g) (hinj : Function.Injective g) : IsOpenMap g :=
  Brouwer.isOpenMap_of_continuous_of_injective rfl continuous_id Function.injective_id hX hM
    hg hinj

/-- An injective continuous image of an open subset of `ℝⁿ` in an `n`-manifold with boundary is
open, and each of its points has a chart in `ℝⁿ`. -/
theorem isOpen_image_and_exists_chart_of_injOn (hM : IsTopologicalManifold n M)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → M}
    (hf : ContinuousOn f U) (hinj : InjOn f U) :
    IsOpen (f '' U) ∧ ∀ y ∈ f '' U,
      ∃ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), y ∈ ψ.source := by
  -- a point of the image has no chart sending it to the bounding hyperplane
  have hchart : ∀ y ∈ f '' U,
      ∃ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), y ∈ ψ.source := by
    rintro _ ⟨x, hx, rfl⟩
    refine (hM.2.2 (f x)).resolve_right ?_
    rintro ⟨hn, Φ, hΦ, hΦ0⟩
    have hW : IsOpen (U ∩ f ⁻¹' Φ.source) := hf.isOpen_inter_preimage hU Φ.open_source
    have hopen : IsOpen ((fun v => (Φ (f v)).1) '' (U ∩ f ⁻¹' Φ.source)) :=
      Brouwer.isOpen_image_of_injOn hW (continuous_subtype_val.comp_continuousOn
        (Φ.continuousOn.comp (hf.mono inter_subset_left) fun v hv => hv.2))
        fun a ha b hb h => hinj ha.1 hb.1 (Φ.injOn ha.2 hb.2 (Subtype.ext h))
    have hline : Continuous fun t : ℝ => (Φ (f x)).1 + t • EuclideanSpace.single (0 : Fin n) 1 := by
      fun_prop
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, (Φ (f x)).1 + t • EuclideanSpace.single (0 : Fin n) 1 ∈
        (fun v => (Φ (f v)).1) '' (U ∩ f ⁻¹' Φ.source) :=
      (hopen.preimage hline).mem_nhds ⟨x, ⟨hx, hΦ⟩, by simp⟩
    obtain ⟨t, ⟨v, -, hv⟩, ht⟩ :=
      ((hmem.filter_mono (nhdsWithin_le_nhds (s := Iio 0))).and
        self_mem_nhdsWithin).exists
    have h0 : 0 ≤ (Φ (f v)).1 0 := (Φ (f v)).2
    simp only at hv
    rw [hv] at h0
    have : t < 0 := ht
    simp [hΦ0] at h0
    linarith
  refine ⟨isOpen_iff_mem_nhds.2 fun y hy => ?_, hchart⟩
  obtain ⟨ψ, hψ⟩ := hchart y hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hW : IsOpen (U ∩ f ⁻¹' ψ.source) := hf.isOpen_inter_preimage hU ψ.open_source
  have hopen : IsOpen (ψ '' (f '' (U ∩ f ⁻¹' ψ.source))) := by
    rw [image_image]
    exact Brouwer.isOpen_image_of_injOn hW (ψ.continuousOn.comp (hf.mono inter_subset_left)
      fun v hv => hv.2) fun a ha b hb h => hinj ha.1 hb.1 (ψ.injOn ha.2 hb.2 h)
  refine mem_of_superset ((ψ.isOpen_inter_preimage hopen).mem_nhds
    ⟨hψ, mem_image_of_mem ψ (mem_image_of_mem f ⟨hx, hψ⟩)⟩) ?_
  rintro z ⟨hz, _, ⟨v, hv, rfl⟩, hvz⟩
  exact ⟨v, hv.1, ψ.injOn hv.2 hz hvz⟩

end TopManifold
