/-
A circle does not embed in an arc: boundary circles of embedded discs are not contained in sets
that a continuous real function separates.
-/
import Mathlib.Analysis.Complex.Circle
import Canon.Lemmas.Topology.CircleMaps

/-!
# No circle inside an arc

A subset of a topological space on which some continuous real function is injective (an arc, a
line, a ray, a finite union of such pieces cut out suitably) contains no topological circle.  The
tests on curve diagrams use this to show that lines and rays on a sphere bound no disc.

* `MarkedSurface.not_range_circle_subset_of_injOn`: no continuous injective image of the circle
  lies in a set on which a continuous real function is injective.
* `MarkedSurface.not_image_unit_circle_subset_of_injOn`: the same for the boundary circle of an
  embedded closed disc, in the form in which discs occur in the skein relations.
-/

namespace MarkedSurface

variable {X : Type*} [TopologicalSpace X]

/-- If a real function `φ` is continuous and injective on the subset `A` of `X`, then no
continuous injective map of the circle into `X` has its image inside `A`. -/
theorem not_range_circle_subset_of_injOn {γ : Circle → X} (hγ : Continuous γ)
    (hγi : Function.Injective γ) {φ : X → ℝ} {A : Set X} (hφ : ContinuousOn φ A)
    (hinj : Set.InjOn φ A) : ¬ Set.range γ ⊆ A := by
  intro hsub
  have hmem : ∀ z, γ z ∈ A := fun z => hsub ⟨z, rfl⟩
  have hcont : Continuous (φ ∘ γ) := hφ.comp_continuous hγ hmem
  refine Circle.not_injective_of_continuous hcont fun z w h => hγi ?_
  exact hinj (hmem z) (hmem w) h

/-- If a real function `φ` is continuous and injective on the subset `A` of `X`, then the image
of the unit circle under a continuous injective map of the closed unit disc of `ℂ` into `X` is
not contained in `A`. -/
theorem not_image_unit_circle_subset_of_injOn {f : Metric.closedBall (0 : ℂ) 1 → X}
    (hf : Continuous f) (hfi : Function.Injective f) {φ : X → ℝ} {A : Set X}
    (hφ : ContinuousOn φ A) (hinj : Set.InjOn φ A) :
    ¬ f '' {w | ‖(w : ℂ)‖ = 1} ⊆ A := by
  intro hsub
  let ι : Circle → Metric.closedBall (0 : ℂ) 1 := fun z =>
    ⟨(z : ℂ), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩
  have hι : Continuous ι := Continuous.subtype_mk continuous_subtype_val _
  have hιi : Function.Injective ι := fun z w h =>
    Circle.ext (congrArg (fun x : Metric.closedBall (0 : ℂ) 1 => (x : ℂ)) h)
  refine not_range_circle_subset_of_injOn (hf.comp hι) (hfi.comp hιi) hφ hinj ?_
  rintro _ ⟨z, rfl⟩
  exact hsub ⟨ι z, Circle.norm_coe z, rfl⟩

end MarkedSurface
