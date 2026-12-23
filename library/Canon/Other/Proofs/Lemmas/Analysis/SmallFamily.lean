import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Compactness.Compact

/-!
# Small members of a smooth family of maps

A smooth family of maps supported in one compact set, which is zero at the parameter `0`, has small
derivative at all points for parameters near `0`.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff NNReal

namespace Canon

variable {A E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Near the zero parameter a family with one compact support has small derivative everywhere. -/
theorem eventually_nnnorm_fderiv_le {X : A → E → F} (hX : ContDiff ℝ ∞ (uncurry X))
    (h0 : X 0 = 0) {K : Set E} (hK : IsCompact K) (hsupp : ∀ a, ∀ q ∉ K, X a q = 0)
    {ε : ℝ≥0} (hε : 0 < ε) : ∀ᶠ a in 𝓝 (0 : A), ∀ q, ‖fderiv ℝ (X a) q‖₊ ≤ ε := by
  have hD : Continuous fun q : A × E => fderiv ℝ (X q.1) q.2 :=
    Continuous.fderiv (n := ∞) (f := fun q : A × E => X q.1)
      (hX.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) continuous_snd (by simp)
  have hev : ∀ᶠ a in 𝓝 (0 : A), ∀ q ∈ K, ‖fderiv ℝ (X a) q‖ < ε :=
    IsCompact.eventually_forall_of_forall_eventually hK fun q _ =>
      hD.norm.continuousAt.eventually_lt continuousAt_const (by simp [h0, hε])
  refine hev.mono fun a ha q => ?_
  rw [← NNReal.coe_le_coe]
  by_cases hq : q ∈ K
  · exact (ha q hq).le
  · have : X a =ᶠ[𝓝 q] fun _ => 0 :=
      eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hq) fun r hr => hsupp a r hr
    rw [this.fderiv_eq]
    simp

end Canon
