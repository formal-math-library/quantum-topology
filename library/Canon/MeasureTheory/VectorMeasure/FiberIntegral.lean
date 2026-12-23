import Mathlib.MeasureTheory.VectorMeasure.WithDensity

namespace MeasureTheory
variable {M N : Type*} [MeasurableSpace M] [MeasurableSpace N]

/-- Integration along the fibres of `f : M → N` of an integrable density `u · μ` on `M`
(`u ∈ L¹(μ)`): the signed measure `f_*(u · μ)` on `N`, whose pairing with a test function `φ` is
`⟨∫_f u, φ⟩ = ∫_M u · (φ ∘ f) dμ`. It is zero when `f` is not measurable (Mathlib's convention for
`VectorMeasure.map`).
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, (4.2.2)-(4.2.3).
Catalogue: rt-con-integration-along-fiber. -/
noncomputable def fiberIntegral (f : M → N) (μ : Measure M) (u : M →₁[μ] ℝ) : SignedMeasure N :=
  (μ.withDensityᵥ u).map f
end MeasureTheory
