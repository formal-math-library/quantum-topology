import Canon.Other.Proofs.Manifold.PL.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The standard ball and sphere

The standard piecewise-linear ball is the closed unit ball of the sup norm, compact and convex,
and the standard sphere is a compact part of it.
-/

open Set

namespace Canon

/-- The standard ball is the closed unit ball of the sup norm. -/
theorem plBall_eq_closedBall (n : ℕ) : plBall n = Metric.closedBall (0 : Fin n → ℝ) 1 := by
  ext y
  simp [plBall, pi_norm_le_iff_of_nonneg zero_le_one]

/-- The standard ball is compact. -/
theorem isCompact_plBall (n : ℕ) : IsCompact (plBall n) :=
  plBall_eq_closedBall n ▸ isCompact_closedBall _ _

/-- The standard ball is convex. -/
theorem convex_plBall (n : ℕ) : Convex ℝ (plBall n) :=
  plBall_eq_closedBall n ▸ convex_closedBall _ _

/-- The standard sphere lies in the ball. -/
theorem plSphere_subset_plBall (n : ℕ) : plSphere n ⊆ plBall (n + 1) := fun _ hw ↦ hw.1

/-- The standard sphere is the unit sphere of the sup norm. -/
theorem plSphere_eq_sphere (n : ℕ) : plSphere n = Metric.sphere (0 : Fin (n + 1) → ℝ) 1 := by
  ext w
  simp only [plSphere, plBall, mem_ofPred_eq, mem_sphere_zero_iff_norm]
  refine ⟨fun ⟨hw, i, hi⟩ ↦ le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 hw)
    (hi.symm.le.trans (norm_le_pi_norm w i)), fun hw ↦ ⟨fun i ↦ hw ▸ norm_le_pi_norm w i, ?_⟩⟩
  by_contra! hne
  exact ((pi_norm_lt_iff one_pos).2 fun i ↦
    lt_of_le_of_ne (hw ▸ norm_le_pi_norm w i) (hne i)).ne hw

/-- The standard sphere is compact. -/
theorem isCompact_plSphere (n : ℕ) : IsCompact (plSphere n) := by
  refine (isCompact_plBall (n + 1)).of_isClosed_subset ?_ (plSphere_subset_plBall n)
  rw [show plSphere n = plBall (n + 1) ∩ ⋃ i, {x | |x i| = 1} by ext; simp [plSphere]]
  exact (isCompact_plBall (n + 1)).isClosed.inter (isClosed_iUnion_of_finite fun i ↦
    isClosed_eq (continuous_apply i).abs continuous_const)

end Canon
