/-
First lemmas: weighted Fredholm theory on the cylinder.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.WeightedFredholm.Basic

/-!
# Weighted Fredholm theory on the cylinder: first lemmas
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {ι S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i A : S →ₗ[ℝ] H}

section Weight

variable {B : ℝ → H →L[ℝ] H} {φ d : ℝ → ℝ} {f v : ℝ → H}

/-- A continuous path with limits at both ends is bounded. -/
theorem exists_norm_le_of_tendsto {E : Type*} [SeminormedAddCommGroup E] {g : ℝ → E} {p m : E}
    (hg : Continuous g) (hp : Tendsto g atTop (𝓝 p)) (hm : Tendsto g atBot (𝓝 m)) :
    ∃ C, ∀ t, ‖g t‖ ≤ C := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hp.norm.eventually_le_const (lt_add_one ‖p‖))
  obtain ⟨a', ha'⟩ := eventually_atBot.1 (hm.norm.eventually_le_const (lt_add_one ‖m‖))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a') (b := a)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C (max (‖p‖ + 1) (‖m‖ + 1)), fun t => ?_⟩
  rcases le_or_gt t a' with h | h
  · exact (ha' t h).trans (le_max_of_le_right (le_max_right _ _))
  rcases le_or_gt a t with h' | h'
  · exact (ha t h').trans (le_max_of_le_right (le_max_left _ _))
  · exact (hC t ⟨h.le, h'.le⟩).trans (le_max_left _ _)

end Weight

end FarTopology.InstantonClosed.Cylinder
