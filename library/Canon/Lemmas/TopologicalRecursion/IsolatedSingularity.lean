/-
The residue at an isolated singularity as the integral over a small circle.
-/
import Canon.Lemmas.TopologicalRecursion.Residue
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The residue at an isolated singularity

## Main result

* `TopologicalRecursion.hasResidue_iff_circleIntegral`
-/

namespace TopologicalRecursion

open Filter Metric Real

/-- `TopologicalRecursion.HasResidue` at an isolated singularity: if `f` is holomorphic in a disc
about `a`, except perhaps at `a`, its residue is `(2πi)⁻¹` times the integral over any circle about
`a` in this disc. -/
theorem hasResidue_iff_circleIntegral {f : ℂ → ℂ} {a v : ℂ} {r R : ℝ}
    (hf : DifferentiableOn ℂ f (ball a R \ {a})) (hr : 0 < r) (hR : r < R) :
    HasResidue f a v ↔ v = (2 * π * Complex.I)⁻¹ * ∮ z in C(a, r), f z := by
  have h : HasResidue f a ((2 * π * Complex.I)⁻¹ * ∮ z in C(a, r), f z) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hr] with s hs
    have hd (z) (hz : s ≤ dist z a) (hz' : dist z a ≤ r) : DifferentiableAt ℂ f z :=
      hf.differentiableAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds
        ⟨hz'.trans_lt hR, dist_pos.1 (hs.1.trans_le hz)⟩)
    exact congrArg _ (Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hs.1 hs.2
      Set.countable_empty (fun z hz => (hd z (not_lt.1 hz.2) hz.1).continuousAt.continuousWithinAt)
      fun z hz => hd z (not_le.1 hz.1.2).le hz.1.1.le)
  exact ⟨fun hv => hv.unique h, fun hv => hv ▸ h⟩

end TopologicalRecursion
