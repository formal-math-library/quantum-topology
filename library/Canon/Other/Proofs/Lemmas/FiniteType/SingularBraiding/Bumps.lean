import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Periodic bumps with small support
-/

noncomputable section

open scoped ContDiff
open Set Function Real

namespace Canon

/-- A continuous function of period one is uniformly continuous. -/
theorem exists_forall_abs_sub_lt_of_periodic {g : ℝ → ℝ} (hg : Continuous g) (hp : Periodic g 1)
    {τ : ℝ} (hτ : 0 < τ) : ∃ δ > 0, ∀ x y, |x - y| < δ → |g x - g y| < τ := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-1 : ℝ) 2) hg.continuousOn) τ hτ
  refine ⟨min δ 1, lt_min hδ one_pos, fun x y hxy => ?_⟩
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (hxy.trans_le (min_le_right _ _))
  have hx := Int.fract_nonneg x
  have hx' := Int.fract_lt_one x
  rw [Int.fract] at hx hx'
  have := hu (x - ⌊x⌋) ⟨by linarith, by linarith⟩ (y - ⌊x⌋) ⟨by linarith, by linarith⟩
    (by rw [Real.dist_eq, sub_sub_sub_cancel_right]; exact hxy.trans_le (min_le_left _ _))
  have hs : ∀ t, g (t - ⌊x⌋) = g t := fun t => by
    simpa using hp.sub_int_mul_eq (x := t) ⌊x⌋
  rwa [Real.dist_eq, hs, hs] at this

/-- A smooth function of period one that is `1` at `b` and vanishes outside an open periodic
neighbourhood of `b`, with values in `[0, 1]`. -/
theorem exists_periodic_bump_subset {N : Set ℝ} (hN : IsOpen N)
    (hper : ∀ (t : ℝ) (k : ℤ), t ∈ N → t + k ∈ N) {b : ℝ} (hb : b ∈ N) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ Periodic β 1 ∧ β b = 1 ∧ (∀ r, β r ∈ Icc 0 1) ∧
      ∀ r, β r ≠ 0 → r ∈ N := by
  have hS : IsCompact (Icc b (b + 1) \ N) := isCompact_Icc.diff hN
  obtain ⟨m, hm, hle⟩ : ∃ m > 0, ∀ r ∈ Icc b (b + 1) \ N,
      m ≤ 1 - cos (2 * π * (r - b)) := by
    refine hS.exists_forall_le' (by fun_prop) fun r hr => sub_pos.2 ?_
    refine (cos_le_one _).lt_of_ne fun h => hr.2 ?_
    obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 h
    have : (k : ℝ) = r - b := mul_left_cancel₀ (show (2 * π : ℝ) ≠ 0 by positivity) (by linarith)
    have := hper b k hb
    rwa [show b + (k : ℝ) = r by linarith] at this
  refine ⟨fun r => smoothTransition ((cos (2 * π * (r - b)) - (1 - m)) / m),
    smoothTransition.contDiff.comp (by fun_prop), fun r => ?_, ?_,
    fun r => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, fun r hr => ?_⟩
  · simp only [show 2 * π * (r + 1 - b) = 2 * π * (r - b) + 2 * π by ring, cos_add_two_pi]
  · simp [div_self hm.ne', smoothTransition.one]
  by_contra hrN
  set k := ⌊r - b⌋
  have hmem : r - k ∈ Icc b (b + 1) \ N := ⟨⟨by linarith [Int.floor_le (r - b)],
    by linarith [Int.lt_floor_add_one (r - b)]⟩, fun h => hrN (by simpa using hper _ k h)⟩
  have hcos := hle _ hmem
  rw [show 2 * π * (r - k - b) = 2 * π * (r - b) - k * (2 * π) by ring, cos_sub_int_mul_two_pi]
    at hcos
  exact hr (smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le))

end Canon

end
