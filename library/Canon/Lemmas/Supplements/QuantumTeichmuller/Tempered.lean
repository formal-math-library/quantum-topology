import Canon.Lemmas.Analysis.SchwartzTests
import Canon.Lemmas.Supplements.QuantumTeichmuller.SchwartzComplete
import Canon.Lemmas.QuantumTeichmuller.Damping
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Basic
import Canon.Lemmas.FurtherProofs.HTriangulationLimit.PinchedValue
import Mathlib.Analysis.Distribution.TemperedDistribution

/-!
# Convergent partition functions are tempered distributions

For every width of the damping the integral of a shaped triangulation against test functions is a
tempered distribution.  The Schwartz space is barrelled, so by the theorem of Banach and Steinhaus
the limits of these integrals form a tempered distribution too, whenever they exist.

## Main results

* `Supplements.exists_temperedDistribution_tendsto`: pointwise limits of tempered distributions.
* `QuantumTeichmuller.OrderedTriangulation.Shape.IsConvergent.exists_temperedDistribution`
-/

open Filter MeasureTheory Topology
open scoped SchwartzMap

namespace Supplements

/-- A pointwise limit of tempered distributions is a tempered distribution. -/
theorem exists_temperedDistribution_tendsto {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot] {T : ι → 𝓢(E, ℂ) → ℂ}
    (hT : ∀ᶠ i in l, ∃ Z : 𝓢(E, ℂ) →L[ℂ] ℂ, ∀ φ, Z φ = T i φ)
    (h : ∀ φ, ∃ z, Tendsto (fun i => T i φ) l (𝓝 z)) :
    ∃ Z : 𝓢'(E, ℂ), ∀ φ, Tendsto (fun i => T i φ) l (𝓝 (Z φ)) := by
  classical
  choose f hf using h
  have := barrelledSpace_schwartzMap (E := E) (F := ℂ) (𝕜 := ℂ)
  let g : ι → 𝓢(E, ℂ) →L[ℂ] ℂ := fun i =>
    if hi : ∃ Z : 𝓢(E, ℂ) →L[ℂ] ℂ, ∀ φ, Z φ = T i φ then hi.choose else 0
  have hg : Tendsto (fun i φ => g i φ) l (𝓝 f) := tendsto_pi_nhds.2 fun φ =>
    (hf φ).congr' (hT.mono fun i hi => by
      simp only [g, dif_pos hi]
      exact (hi.choose_spec φ).symm)
  exact ⟨ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ (continuousLinearMapOfTendsto g hg),
    hf⟩

end Supplements

namespace QuantumTeichmuller.OrderedTriangulation

variable {X : OrderedTriangulation}

/-- Where the partition function of a shaped triangulation converges, it is a tempered distribution
of the variables of the boundary faces. -/
theorem Shape.IsConvergent.exists_temperedDistribution {α : X.Shape} {b : ℂ}
    (h : α.IsConvergent b) : ∃ Z : 𝓢'(X.BoundaryFace → ℝ, ℂ),
      ∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ), Tendsto (fun ε : ℝ => ∫ x, α.integrand b x *
        φ (X.boundaryValues x) * gaussianDamping ε x ∂X.constraintMeasure) (𝓝[>] 0) (𝓝 (Z φ)) := by
  obtain ⟨hX, hlim, hb, him⟩ := h
  have hbQ : b + b⁻¹ = ((b + b⁻¹).re : ℂ) := Complex.ext rfl him
  have hQ : 0 < (b + b⁻¹).re := add_pos hb (AndersenKashaev.inv_re_pos hb)
  have hc := α.continuous_integrand hQ hbQ
  obtain ⟨M, hM⟩ := α.exists_norm_integrand_le hQ hbQ
  obtain ⟨ν, hν, hmap⟩ := exists_map_subtype_eq_constraintMeasure hX
  refine Supplements.exists_temperedDistribution_tendsto ?_ fun φ => (hlim φ).2
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hg : Continuous fun x : X.Face → ℝ => ((gaussianDamping ε x : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_gaussianDamping ε)
  obtain ⟨Z, hZ⟩ := exists_clm_eq_integral_mul_comp X.constraintMeasure
    (f := fun x => α.integrand b x * gaussianDamping ε x) (hc.mul hg).measurable
    continuous_boundaryValues.measurable fun φ => by
      have hφ : Continuous fun x => α.integrand b x * φ (X.boundaryValues x) :=
        hc.mul (φ.continuous.comp continuous_boundaryValues)
      simp only [mul_right_comm _ _ (φ _)]
      refine hmap ▸ (integrable_map_measure (hφ.mul hg).aestronglyMeasurable
        measurable_subtype_coe.aemeasurable).2 ?_
      exact FurtherProofs.HTriangulationLimit.integrable_mul_gaussianDamping ν
        (L := (LinearMap.ker X.faceForms).subtype) Subtype.val_injective
        (hφ.comp continuous_subtype_val) (fun x => (norm_mul_le _ _).trans (mul_le_mul (hM x)
          (φ.toBoundedContinuousFunction.norm_coe_le_norm _) (norm_nonneg _)
          ((norm_nonneg _).trans (hM x)))) hε
  exact ⟨Z, fun φ => by simp only [hZ, mul_right_comm]⟩

end QuantumTeichmuller.OrderedTriangulation
