/-
Invariance of domain for maps of the plane `ℝ × ℝ` into a space with planar charts.
-/
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Open images of injective maps of the plane into a surface

A continuous injective map of an open set of `ℝ × ℝ` into a space has open image as soon as the
space has a chart with values in `ℂ` at each point of the image: read in such a chart the map
is an injective continuous map between two-dimensional real vector spaces, which is open by
invariance of domain in the plane (`isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two`).

## Main statements

* `MarkedSurface.isOpen_image_of_continuousOn_of_injOn_prod`
-/

open Set Topology

namespace MarkedSurface

/-- The image of an open set of the plane `ℝ × ℝ` under a continuous injective map into a space
is open, if the space has a chart with values in `ℂ` at each point of the image. -/
theorem isOpen_image_of_continuousOn_of_injOn_prod {X : Type*} [TopologicalSpace X]
    {σ : ℝ × ℝ → X} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hσ : ContinuousOn σ U) (hinj : InjOn σ U)
    (hch : ∀ q ∈ U, ∃ e : OpenPartialHomeomorph X ℂ, σ q ∈ e.source) : IsOpen (σ '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨e, he⟩ := hch q hq
  -- the part of `U` that `σ` maps into the domain of the chart
  have hV : IsOpen (U ∩ σ ⁻¹' e.source) := hσ.isOpen_inter_preimage hU e.open_source
  have hVU : U ∩ σ ⁻¹' e.source ⊆ U := inter_subset_left
  have hmaps : MapsTo σ (U ∩ σ ⁻¹' e.source) e.source := fun _ hp => hp.2
  -- read in the chart, `σ` is continuous and injective there, hence open
  have hcont : ContinuousOn (fun p => e (σ p)) (U ∩ σ ⁻¹' e.source) :=
    e.continuousOn.comp (hσ.mono hVU) hmaps
  have hinj' : InjOn (fun p => e (σ p)) (U ∩ σ ⁻¹' e.source) := fun p hp p' hp' h =>
    hinj hp.1 hp'.1 (e.injOn hp.2 hp'.2 h)
  have hopen : IsOpen ((fun p => e (σ p)) '' (U ∩ σ ⁻¹' e.source)) :=
    isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two (by simp)
      Complex.finrank_real_complex hV hcont hinj'
  have htarget : (fun p => e (σ p)) '' (U ∩ σ ⁻¹' e.source) ⊆ e.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact e.map_source hp.2
  -- back on the space, the image of that part of `U` is the image of an open set under `e.symm`
  have himage : e.symm '' ((fun p => e (σ p)) '' (U ∩ σ ⁻¹' e.source)) =
      σ '' (U ∩ σ ⁻¹' e.source) := by
    rw [image_image]
    exact image_congr fun p hp => e.left_inv hp.2
  have hopen' : IsOpen (σ '' (U ∩ σ ⁻¹' e.source)) := by
    rw [← himage]
    exact e.isOpen_image_symm_of_subset_target hopen htarget
  exact Filter.mem_of_superset (hopen'.mem_nhds ⟨q, ⟨hq, he⟩, rfl⟩) (image_mono hVU)

end MarkedSurface
