import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Bounds for locally uniform limits

A sequence of continuous functions that converges locally uniformly is eventually bounded on every
compact set, by one constant.
-/

open Filter Topology Set

namespace KashaevVolumeConjecture.TwistKnots

/-- Locally uniform limits are bounded on compact sets. -/
theorem exists_norm_le_of_tendsto {X E : Type*} [TopologicalSpace X] [SeminormedAddCommGroup E]
    {f : ℕ → X → E} {g : X → E} {U K : Set X} (hf : ∀ᶠ N in atTop, ContinuousOn (f N) U)
    (hlim : TendstoLocallyUniformlyOn f g atTop U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ M : ℝ, ∀ᶠ N in atTop, ∀ u ∈ K, ‖f N u‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((hlim.continuousOn hf.frequently).mono hKU)
  refine ⟨M + 1, ?_⟩
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 (hlim.mono hKU)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos] with N hN u hu
  have h1 := hN u hu
  rw [dist_comm, dist_eq_norm] at h1
  linarith [norm_sub_norm_le (f N u) (g u), hM u hu]

end KashaevVolumeConjecture.TwistKnots
