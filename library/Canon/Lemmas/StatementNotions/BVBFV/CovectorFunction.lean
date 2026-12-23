/-
Functions with a given differential at a point of a manifold, which may have a boundary.
-/
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Functions with a given differential

## Main result

* `StatementNotions.BVBFV.exists_contMDiff_mfderiv_eq`: functions with a given differential.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

/-- **Every covector** at a point of a manifold, which may have a boundary, is the differential of
a smooth function that vanishes there. -/
theorem exists_contMDiff_mfderiv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] (x : M)
    (φ : E →L[ℝ] ℝ) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ f x = 0 ∧
      ∀ v : E, NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ) f x v) = φ v := by
  obtain ⟨b⟩ : Nonempty (SmoothBumpFunction I x) := inferInstance
  let g : M → ℝ := fun y => φ (extChartAt I x y - extChartAt I x x)
  have hφ : ContDiff ℝ ∞ fun v : E => φ (v - extChartAt I x x) :=
    φ.contDiff.comp (contDiff_id.sub contDiff_const)
  have hg : ContMDiffOn I 𝓘(ℝ) ∞ g (chartAt H x).source :=
    hφ.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt
  have heq : (fun y => b y • g y) =ᶠ[𝓝 x] g := by
    filter_upwards [b.eventuallyEq_one] with y hy
    rw [hy, Pi.one_apply, one_smul]
  have hd : HasMFDerivAt I 𝓘(ℝ) g x (φ.comp (mfderiv I 𝓘(ℝ, E) (extChartAt I x) x)) := by
    have h0 : HasFDerivAt (fun v : E => φ (v - extChartAt I x x)) φ (extChartAt I x x) := by
      have h0 : HasFDerivAt (fun v : E => v - extChartAt I x x) (ContinuousLinearMap.id ℝ E)
          (extChartAt I x x) := (hasFDerivAt_id _).sub_const _
      simpa only [ContinuousLinearMap.comp_id] using! φ.hasFDerivAt.comp (extChartAt I x x) h0
    exact h0.hasMFDerivAt.comp x (mdifferentiableAt_extChartAt (mem_chart_source H x)).hasMFDerivAt
  refine ⟨fun y => b y • g y, b.contMDiff_smul hg, by simp [g], fun v => ?_⟩
  rw [heq.mfderiv_eq, hd.mfderiv, mfderiv_extChartAt_self]
  rfl

end StatementNotions.BVBFV
