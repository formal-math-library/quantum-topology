import Canon.Lemmas.Supplements.CobordismAction.RegionCollapse
import Canon.Lemmas.Tangle.StrandLinking

/-!
# Heights that rest between the beads of a standard cell

The gaps of a standard cell in one direction have the centres `4 j`, and the intervals between them
the centres `4 j - 2`.  A smooth function climbs from each of these to the next in a small
neighbourhood of the centre of the gap and rests elsewhere.

## Main definitions

* `Supplements.beadHeight S`: the height function, which climbs at distance less than `1 / (3 S)`
  from the centres of the gaps.
-/

open scoped ContDiff Topology
open Filter

noncomputable section

namespace Supplements

variable {S x : ℝ} {j : ℤ}

/-- The offset from the centre of the nearest gap. -/
theorem gapOffset_eq (h : |x - 4 * j| < 2) : gapOffset x = x - 4 * j := by
  have : round (x / 4) = j := round_eq_iff.2 (by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 h
    constructor <;> linarith)
  rw [gapOffset, this]

/-- The height which climbs near the centres of the gaps and rests elsewhere. -/
def beadHeight (S x : ℝ) : ℝ :=
  x - gapOffset x - 2 + 4 * Real.smoothTransition ((1 + 3 * S * gapOffset x) / 2)

/-- The height near a gap. -/
theorem beadHeight_eq (h : |x - 4 * j| < 2) : beadHeight S x =
    4 * j - 2 + 4 * Real.smoothTransition ((1 + 3 * S * (x - 4 * j)) / 2) := by
  rw [beadHeight, gapOffset_eq h]
  ring

/-- Over an interval the height rests at its centre. -/
theorem beadHeight_of_slab (hS : 1 ≤ S) (h : |x - (4 * j - 2)| ≤ 1) :
    beadHeight S x = 4 * j - 2 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rcases lt_or_ge x (4 * j - 2) with hx | hx
  · have h' : |x - 4 * ((j - 1 : ℤ) : ℝ)| < 2 := by
      push_cast
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    rw [beadHeight_eq h', Real.smoothTransition.one_of_one_le (by push_cast; nlinarith)]
    push_cast
    ring
  · rcases hx.eq_or_lt with rfl | hx
    · have : round ((4 * (j : ℝ) - 2) / 4) = j := round_eq_iff.2 ⟨by linarith, by linarith⟩
      rw [beadHeight, gapOffset, this, Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
    · have h' : |x - 4 * j| < 2 := abs_lt.2 ⟨by linarith, by linarith⟩
      rw [beadHeight_eq h', Real.smoothTransition.zero_of_nonpos (by nlinarith)]
      ring

/-- Every point lies near a gap or in the middle of an interval. -/
theorem exists_abs_sub_lt_or_eq (x : ℝ) : ∃ j : ℤ, |x - 4 * j| < 2 ∨ x = 4 * j - 2 := by
  obtain ⟨h₁, h₂⟩ := round_eq_iff.1 (rfl : round (x / 4) = _)
  refine ⟨round (x / 4), ?_⟩
  rcases (show 4 * (round (x / 4) : ℝ) - 2 ≤ x by linarith).lt_or_eq with h | h
  · exact .inl (abs_lt.2 ⟨by linarith, by linarith⟩)
  · exact .inr h.symm

/-- The formula for the height near a gap holds near every point there. -/
theorem beadHeight_eventuallyEq (S : ℝ) (h : |x - 4 * j| < 2) : beadHeight S =ᶠ[𝓝 x] fun y =>
    4 * j - 2 + 4 * Real.smoothTransition ((1 + 3 * S * (y - 4 * j)) / 2) := by
  filter_upwards [(isOpen_lt (f := fun y : ℝ => |y - 4 * j|) (by fun_prop)
    continuous_const).mem_nhds h] with y hy
  exact beadHeight_eq hy

/-- In the middle of an interval the height is constant. -/
theorem beadHeight_eventuallyEq_const (hS : 1 ≤ S) (j : ℤ) :
    beadHeight S =ᶠ[𝓝 (4 * (j : ℝ) - 2)] fun _ => 4 * (j : ℝ) - 2 := by
  filter_upwards [Metric.closedBall_mem_nhds (4 * (j : ℝ) - 2) one_pos] with y hy
  exact beadHeight_of_slab hS (by rwa [Metric.mem_closedBall, Real.dist_eq] at hy)

/-- The height is smooth. -/
theorem contDiff_beadHeight (hS : 1 ≤ S) : ContDiff ℝ ∞ (beadHeight S) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  obtain ⟨j, h | rfl⟩ := exists_abs_sub_lt_or_eq x
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (beadHeight_eventuallyEq S h)
    exact (contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (by fun_prop)))).contDiffAt
  · exact contDiffAt_const.congr_of_eventuallyEq (beadHeight_eventuallyEq_const hS j)

/-- The derivative of the height near a gap. -/
theorem deriv_beadHeight (h : |x - 4 * j| < 2) : deriv (beadHeight S) x =
    6 * S * deriv Real.smoothTransition ((1 + 3 * S * (x - 4 * j)) / 2) := by
  have hi : HasDerivAt (fun y : ℝ => (1 + 3 * S * (y - 4 * j)) / 2) (3 * S / 2) x := by
    simpa using ((((hasDerivAt_id x).sub_const (4 * (j : ℝ))).const_mul (3 * S)).const_add
      1).div_const 2
  have ht : HasDerivAt Real.smoothTransition _ ((1 + 3 * S * (x - 4 * j)) / 2) :=
    (Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp) _).hasDerivAt
  exact (beadHeight_eventuallyEq S h).deriv_eq.trans
    ((((ht.comp x hi).const_mul 4).const_add (4 * (j : ℝ) - 2)).deriv.trans (by ring))

/-- The height does not fall. -/
theorem deriv_beadHeight_nonneg (hS : 1 ≤ S) (x : ℝ) : 0 ≤ deriv (beadHeight S) x := by
  obtain ⟨j, h | rfl⟩ := exists_abs_sub_lt_or_eq x
  · rw [deriv_beadHeight h]
    exact mul_nonneg (by linarith) Real.smoothTransition.monotone.deriv_nonneg
  · rw [(beadHeight_eventuallyEq_const hS j).deriv_eq, deriv_const]

/-- The height rests only at the centres of the intervals. -/
theorem exists_beadHeight_eq (hS : 1 ≤ S) (h : deriv (beadHeight S) x = 0) :
    ∃ j : ℤ, beadHeight S x = 4 * j - 2 := by
  obtain ⟨j, hj | rfl⟩ := exists_abs_sub_lt_or_eq x
  · rw [deriv_beadHeight hj, mul_eq_zero, or_iff_right (by linarith)] at h
    rw [beadHeight_eq hj]
    rcases le_or_gt ((1 + 3 * S * (x - 4 * j)) / 2) 0 with h0 | h0
    · exact ⟨j, by rw [Real.smoothTransition.zero_of_nonpos h0]; ring⟩
    · rcases le_or_gt 1 ((1 + 3 * S * (x - 4 * j)) / 2) with h1 | h1
      · exact ⟨j + 1, by rw [Real.smoothTransition.one_of_one_le h1]; push_cast; ring⟩
      · obtain ⟨d, hd, hd'⟩ := TangleB.Curve.exists_pos_hasDerivAt_smoothTransition h0 h1
        exact absurd (hd'.deriv.symm.trans h) hd.ne'
  · exact ⟨j, beadHeight_of_slab hS (by simp)⟩

/-- The height maps the range of the gaps to the part of it between the first and the last
centre. -/
theorem beadHeight_mem_Icc (hS : 1 ≤ S) {n : ℕ} (h₁ : -3 < x) (h₂ : x < 4 * n - 1) :
    beadHeight S x ∈ Set.Icc (-2 : ℝ) (4 * n - 2) := by
  have hm : Monotone (beadHeight S) := monotone_of_deriv_nonneg
    ((contDiff_beadHeight hS).differentiable (by simp)) (deriv_beadHeight_nonneg hS)
  have hc : ∀ j : ℕ, ∀ y : ℝ, |y - (4 * j - 2)| ≤ 1 → beadHeight S y = 4 * j - 2 := fun j y hy =>
    beadHeight_of_slab (j := j) hS hy
  constructor
  · have h := hc 0 (min x (-1)) (abs_le.2 ⟨by
      have := lt_min h₁ (show (-3 : ℝ) < -1 by norm_num)
      push_cast
      linarith, by
      have := min_le_right x (-1)
      push_cast
      linarith⟩)
    rw [Nat.cast_zero] at h
    exact le_trans (by linarith) (hm (min_le_left x (-1)))
  · have h := hc n (max x (4 * n - 3)) (abs_le.2 ⟨by linarith [le_max_right x (4 * n - 3 : ℝ)], by
      linarith [max_lt h₂ (show 4 * (n : ℝ) - 3 < 4 * n - 1 by linarith)]⟩)
    exact (hm (le_max_left x (4 * n - 3))).trans h.le

end Supplements
