/-
Images of measures under injective maps.
-/
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Images of measures, computed near every point

The image of a measure under a map which is injective on a set is known when it is known near every
point of the set.
-/

open Set
open scoped Topology

namespace MeasureTheory

/-- The image of a measure under an injective map can be computed near every point. -/
theorem map_restrict_eq_of_forall {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (hf : Measurable f) {s : Set X} (hs : MeasurableSet s) (hfs : MeasurableSet (f '' s))
    (hi : InjOn f s) (h : ∀ x ∈ s, ∃ t ⊆ s, f '' t ∈ 𝓝[f '' s] f x ∧ MeasurableSet (f '' t) ∧
      (μ.restrict t).map f = ν.restrict (f '' t)) :
    (μ.restrict s).map f = ν.restrict (f '' s) := by
  have h1 : ∀ y ∈ f '' s, ∃ u ∈ 𝓝[f '' s] y,
      ((μ.restrict s).map f).restrict u = (ν.restrict (f '' s)).restrict u := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, hts, htx, htm, h⟩ := h x hx
    have h2 : f ⁻¹' (f '' t) ∩ s = t := by
      refine Subset.antisymm ?_ fun z hz => ⟨mem_image_of_mem f hz, hts hz⟩
      rintro z ⟨⟨w, hw, hwz⟩, hz⟩
      rwa [← hi (hts hw) hz hwz]
    exact ⟨_, htx, by rw [Measure.restrict_map hf htm, Measure.restrict_restrict (hf htm), h2, h,
      Measure.restrict_restrict htm, inter_eq_left.2 (image_mono hts)]⟩
  choose! u hu hue using h1
  obtain ⟨c, hcs, hcc, hc⟩ := TopologicalSpace.countable_cover_nhdsWithin hu
  have := hcc.to_subtype
  rw [biUnion_eq_iUnion] at hc
  have h2 := Measure.restrict_iUnion_congr.2 fun y : c => hue y (hcs y.2)
  rwa [Measure.restrict_eq_self_of_ae_mem ((ae_restrict_mem hfs).mono fun y hy => hc hy),
    Measure.restrict_eq_self_of_ae_mem (((ae_map_iff hf.aemeasurable hfs).2
      (ae_restrict_of_forall_mem hs fun x hx => mem_image_of_mem f hx)).mono fun y hy => hc hy)]
    at h2

end MeasureTheory
