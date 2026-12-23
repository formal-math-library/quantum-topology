import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Densities and measurable embeddings

A map that moves the image of a measure under a measurable embedding by a density moves the measure
itself by the restricted density.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Canon

/-- A measure moved by a density in a larger space is moved by the restricted density. -/
theorem map_eq_withDensity_of_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ι : α → β} (hι : MeasurableEmbedding ι) {m : Measure α} {T' : α → α} {T : β → β}
    (hT' : Measurable T') (hT : Measurable T) (h : ∀ a, T (ι a) = ι (T' a)) {d : β → ℝ≥0∞}
    (hd : Measurable d) {d' : α → ℝ≥0∞} (hd' : ∀ a, d (ι a) = d' a)
    (hm : (m.map ι).map T = (m.map ι).withDensity d) :
    m.map T' = m.withDensity d' := by
  obtain rfl : (fun a => d (ι a)) = d' := funext hd'
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  set G := Function.extend ι F 0 with hG
  have hGm : Measurable G := hι.measurable_extend hF measurable_const
  have hGι : ∀ a, G (ι a) = F a := fun a => hι.injective.extend_apply F 0 a
  have h1 := congrArg (fun μ => ∫⁻ b, G b ∂μ) hm
  simp only [lintegral_map hGm hT, hι.lintegral_map, h, hGι,
    lintegral_withDensity_eq_lintegral_mul _ hd hGm, Pi.mul_apply] at h1
  rw [lintegral_map hF hT', lintegral_withDensity_eq_lintegral_mul _
    (f := fun a => d (ι a)) (hd.comp hι.measurable) hF]
  exact h1

end Canon

end
