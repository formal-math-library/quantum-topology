import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.SquareBounds

/-!
# The arithmetic of the weed W10.8

In the unit of the weight `a` of the first continuing vertex above the branch let `β` be the
weight of the second and `ν` that of the vertex `S₁` two depths further. The two one-by-one blocks
of the weed give `(1 + ν) (β + ν) = (X - 1) ν` and turn the inequality `d · wt Y₀ ≥ wt S₃` into a
quadratic one. With the bound on the chain this has no solution for `5 < X ≤ 21 / 4`.

## Main results

* `FarTopology.Subf.false_of_weedTenEight_weights`: the normalised system has no solution.
-/

namespace FarTopology.Subf

/-- The vertex two depths further is below three quarters of the first. -/
theorem weedTenEight_nu_le {X ν β W : ℝ} (h5 : 5 < X) (h21 : X ≤ 21 / 4) (hν : 0 < ν)
    (hq : (1 + ν) * (β + ν) = (X - 1) * ν)
    (hb : X * ν + 3 / 2 * (X - 1) * (1 + β) ≤ X * (X - 2)) (hW4 : 4 * W ≤ 1 + ν)
    (hV : 0 < W + (X - 2) * (β - 1)) : ν ≤ 742 / 1000 := by
  have hν1 : ν ≤ 11 / 10 := by
    by_contra h
    push Not at h
    have h3 : 3 * (1 - β) ≤ (1 + ν) / 4 := by
      rcases le_total β 1 with hb1 | hb1 <;> nlinarith
    nlinarith
  by_contra h
  push Not at h
  have hid : X * ν * (1 + ν) + 3 / 2 * (X - 1) * (1 + (X - 1) * ν - ν * ν) ≤
      X * (X - 2) * (1 + ν) := by
    have := mul_le_mul_of_nonneg_right hb (show (0 : ℝ) ≤ 1 + ν by linarith)
    linear_combination this - 3 / 2 * (X - 1) * hq
  nlinarith [mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 hν1),
    mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 h21), mul_pos (sub_pos.2 h5) (sub_pos.2 h)]

/-- The bounds on the second continuing vertex. -/
theorem weedTenEight_beta_bounds {X ν β W : ℝ} (h5 : 5 < X) (h21 : X ≤ 21 / 4) (hν : 0 < ν)
    (hq : (1 + ν) * (β + ν) = (X - 1) * ν) (hν2 : ν ≤ 742 / 1000) (hW4 : 4 * W ≤ 1 + ν)
    (hV : 0 < W + (X - 2) * (β - 1)) :
    β ≤ 7815 / 10000 + 3878 / 10000 * ν ∧ 17 / 20 ≤ β ∧ 2 / 5 ≤ ν := by
  refine ⟨?_, ?_⟩
  · refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 1 + ν by linarith)
    nlinarith [sq_nonneg (ν - 3 / 4),
      mul_le_mul_of_nonneg_right (show X - 1 ≤ 17 / 4 by linarith) hν.le]
  have h0 : 17 / 20 ≤ β := by
    by_contra h
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ X - 5 by linarith) (show 0 ≤ 1 - β by linarith)]
  refine ⟨h0, ?_⟩
  by_contra h
  nlinarith [mul_le_mul_of_nonneg_right (show X - 1 ≤ 17 / 4 by linarith) hν.le,
    mul_le_mul_of_nonneg_left h0 (show (0 : ℝ) ≤ 1 + ν by linarith)]

/-- The upper side: the difference is convex in `β` and negative at both ends. -/
theorem false_of_weedTenEight_upper {ν β : ℝ} (hν2 : ν ≤ 742 / 1000)
    (hb1 : 1 ≤ β) (hβ : β ≤ 7815 / 10000 + 3878 / 10000 * ν)
    (hF : β ^ 2 ≤ ((1 + ν) / 4 + 13 / 4 * (β - 1)) * (9 / 4 * β - ν)) : False := by
  obtain ⟨w, hw⟩ : ∃ w, w = 7815 / 10000 + 3878 / 10000 * ν - 1 := ⟨_, rfl⟩
  have h1 : (1 + ν) / 4 * (9 / 4 - ν) < 1 := by nlinarith only [sq_nonneg (ν - 5 / 8)]
  have hw0 : 0 ≤ w := by linarith
  have h2 : ((1 + ν) / 4 + 13 / 4 * w) * (9 / 4 * (1 + w) - ν) < (1 + w) ^ 2 := by
    subst w
    nlinarith only [sq_nonneg (ν - 742 / 1000), hν2]
  obtain ⟨u, rfl⟩ : ∃ u, β = 1 + u := ⟨β - 1, by ring⟩
  rcases eq_or_lt_of_le hw0 with hw1 | hw1
  · obtain rfl : u = 0 := by linarith
    linarith
  · have hu : 0 ≤ u := by linarith
    have huw : u ≤ w := by linarith
    rcases eq_or_lt_of_le huw with rfl | hlt
    · rw [add_sub_cancel_left] at hF
      exact absurd hF (not_le.2 h2)
    nlinarith only [mul_le_mul_of_nonneg_left hF hw1.le,
      mul_nonneg (mul_nonneg hu (sub_pos.2 hlt).le) hw1.le,
      mul_pos (sub_pos.2 hlt) (sub_pos.2 h1), mul_nonneg hu (sub_pos.2 h2).le]

/-- **The normalised system of W10.8 has no solution between index five and `21 / 4`.** -/
theorem false_of_weedTenEight_weights {X ν β W : ℝ} (h5 : 5 < X) (h21 : X ≤ 21 / 4) (hν : 0 < ν)
    (hq : (1 + ν) * (β + ν) = (X - 1) * ν)
    (hb : X * ν + 3 / 2 * (X - 1) * (1 + β) ≤ X * (X - 2)) (hW : (X - 1) * W = 1 + ν)
    (hV : 0 < W + (X - 2) * (β - 1))
    (hk : β ^ 2 ≤ (W + (X - 2) * (β - 1)) * ((X - 3) * β - ν)) : False := by
  have hW4 : 4 * W ≤ 1 + ν := by
    rcases le_or_gt W 0 with h | h
    · linarith
    · nlinarith [mul_pos (sub_pos.2 h5) h]
  have hν2 := weedTenEight_nu_le h5 h21 hν hq hb hW4 hV
  obtain ⟨hβ1, hβ0, hν0⟩ := weedTenEight_beta_bounds h5 h21 hν hq hν2 hW4 hV
  have hg0 : 0 ≤ 9 / 4 * β - ν := by linarith
  have hk1 : β ^ 2 ≤ (W + (X - 2) * (β - 1)) * (9 / 4 * β - ν) :=
    hk.trans (mul_le_mul_of_nonneg_left (by nlinarith) hV.le)
  rcases le_total β 1 with hb1 | hb1
  · have h := mul_le_mul_of_nonpos_right (show 3 ≤ X - 2 by linarith) (sub_nonpos.2 hb1)
    have hF := hk1.trans (mul_le_mul_of_nonneg_right
      (show W + (X - 2) * (β - 1) ≤ (1 + ν) / 4 + 3 * (β - 1) by linarith) hg0)
    nlinarith only [hF, hν0, hν2, hβ0, hb1,
      mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hν2),
      mul_nonneg (sub_nonneg.2 hν0) (sub_nonneg.2 hν2),
      mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hβ0)]
  · have h := mul_le_mul_of_nonneg_right (show X - 2 ≤ 13 / 4 by linarith) (sub_nonneg.2 hb1)
    exact false_of_weedTenEight_upper hν2 hb1 hβ1
      (hk1.trans (mul_le_mul_of_nonneg_right (by linarith) hg0))

end FarTopology.Subf
