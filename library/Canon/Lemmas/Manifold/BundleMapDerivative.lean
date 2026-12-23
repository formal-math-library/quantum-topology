/-
Derivatives of maps into the total space of a vector bundle.
-/
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# Derivatives of maps into vector bundles

The derivative of a map into the total space of a vector bundle consists of the derivative of its
base point and the derivative of its fibre coordinate.

## Main results

* `Manifold.hasMFDerivAt_totalSpace`: the derivative.
-/

open Bundle Filter Set Topology
open scoped Manifold

namespace Manifold

variable {F EB EN : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup EB]
  [NormedSpace ℝ EB] [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HB HN : Type*}
  [TopologicalSpace HB] [TopologicalSpace HN] {IB : ModelWithCorners ℝ EB HB}
  {IN : ModelWithCorners ℝ EN HN} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {N : Type*}
  [TopologicalSpace N] [ChartedSpace HN N] {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, TopologicalSpace (V b)] [FiberBundle F V]

/-- The derivative of a map into a vector bundle, from those of its base point and of its fibre
coordinate. -/
theorem hasMFDerivAt_totalSpace {f : N → TotalSpace F V} {x₀ : N} {a : EN →L[ℝ] EB}
    {b : EN →L[ℝ] F} (ha : HasMFDerivAt IN IB (fun x => (f x).proj) x₀ a)
    (hb : HasMFDerivAt IN 𝓘(ℝ, F) (fun x => (trivializationAt F V (f x₀).proj (f x)).2) x₀ b) :
    HasMFDerivAt IN (IB.prod 𝓘(ℝ, F)) f x₀ (a.prod b) := by
  have hf : ContinuousAt f x₀ :=
    (FiberBundle.continuousAt_totalSpace F f).2 ⟨ha.continuousAt, hb.continuousAt⟩
  have h : ∀ x, (f x).proj ∈ (trivializationAt F V (f x₀).proj).baseSet →
      extChartAt (IB.prod 𝓘(ℝ, F)) (f x₀) (f x) =
        (extChartAt IB (f x₀).proj (f x).proj, (trivializationAt F V (f x₀).proj (f x)).2) := by
    intro x hx
    rw [FiberBundle.extChartAt]
    refine Prod.ext ?_ rfl
    exact congrArg (extChartAt IB (f x₀).proj) (Trivialization.coe_fst' _ hx)
  have hx : ∀ᶠ x in 𝓝 x₀, (f x).proj ∈ (trivializationAt F V (f x₀).proj).baseSet :=
    ha.continuousAt.preimage_mem_nhds ((Trivialization.open_baseSet _).mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' _))
  refine ⟨hf, HasFDerivWithinAt.congr_of_eventuallyEq (ha.2.prodMk hb.2) ?_ ?_⟩
  · have hx' : ∀ᶠ x in 𝓝 ((extChartAt IN x₀).symm (extChartAt IN x₀ x₀)),
        (f x).proj ∈ (trivializationAt F V (f x₀).proj).baseSet := by
      rwa [extChartAt_to_inv]
    filter_upwards [nhdsWithin_le_nhds ((continuousAt_extChartAt_symm x₀).eventually hx')] with z hz
    exact h _ hz
  · exact h _ (by rw [extChartAt_to_inv]; exact hx.self_of_nhds)

end Manifold
