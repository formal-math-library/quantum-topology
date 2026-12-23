import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Integrals over a compact space with a parameter

An integral over a compact space against a finite measure of a family whose derivative in the
parameter is jointly continuous is continuously differentiable, with the integral of the derivative
as derivative.

## Main results

* `Canon.hasFDerivAt_integral_of_compactSpace`
* `Canon.contDiffOn_integral_of_compactSpace`
-/

noncomputable section

open MeasureTheory Set Filter Topology

namespace Canon

variable {E G Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace Z] [CompactSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [OpensMeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
  {f : E → Z → G} {f' : E → Z → E →L[ℝ] G} {U : Set E}

/-- The derivative of an integral over a compact space is the integral of the derivative. -/
theorem hasFDerivAt_integral_of_compactSpace (hU : IsOpen U)
    (hf : ∀ x ∈ U, Continuous (f x)) (hf' : ContinuousOn f'.uncurry (U ×ˢ univ))
    (hd : ∀ x ∈ U, ∀ z, HasFDerivAt (f · z) (f' x z) x) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun x => ∫ z, f x z ∂μ) (∫ z, f' x z ∂μ) x := by
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x r).prod isCompact_univ).exists_bound_of_continuousOn
    (hf'.mono (prod_mono hrU Subset.rfl))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C)
    (Metric.closedBall_mem_nhds x hr)
    (eventually_of_mem (hU.mem_nhds hx) fun y hy =>
      (hf y hy).stronglyMeasurable.aestronglyMeasurable)
    ((hf x hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ?_ (Eventually.of_forall fun z y hy => hC (y, z) ⟨hy, trivial⟩) (integrable_const C)
    (Eventually.of_forall fun z y hy => hd y (hrU hy) z)
  exact (hf'.comp_continuous (Continuous.prodMk_right x) fun z =>
    ⟨hx, trivial⟩).stronglyMeasurable.aestronglyMeasurable

/-- An integral over a compact space is continuously differentiable in the parameter. -/
theorem contDiffOn_integral_of_compactSpace (hU : IsOpen U)
    (hf : ∀ x ∈ U, Continuous (f x)) (hf' : ContinuousOn f'.uncurry (U ×ˢ univ))
    (hd : ∀ x ∈ U, ∀ z, HasFDerivAt (f · z) (f' x z) x) :
    ContDiffOn ℝ 1 (fun x => ∫ z, f x z ∂μ) U := by
  intro x hx
  refine (contDiffAt_one_iff.2 ⟨fun x => ∫ z, f' x z ∂μ, U, hU.mem_nhds hx,
    continuousOn_integral_of_compact_support isCompact_univ hf' (by simp), fun y hy =>
    hasFDerivAt_integral_of_compactSpace hU hf hf' hd hy⟩).contDiffWithinAt

end Canon

end
