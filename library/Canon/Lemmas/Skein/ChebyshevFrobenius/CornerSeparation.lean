import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerModel
import Canon.Lemmas.Skein.Kauffman.SlideStandard
import Canon.Lemmas.Skein.StripSurgery

/-!
# The corner model: the separations and the new crossing

The two dips of the corner model (`Canon.Lemmas.Skein.ChebyshevFrobenius.CornerModel`) do not
disturb each other, nor the rest of the standard `0`-smoothing:

* `Skein.KCF.zeroSmoothing_inter_cornerFingerChart`,
  `Skein.KCF.zeroSmoothing_inter_cornerSagChart`: each of the two charts meets the standard
  `0`-smoothing in its flat strip only;
* `Skein.KCF.disjoint_cornerFinger_cornerSagChart`: the finger misses the chart of the sag;
* `Skein.KCF.cornerTangle_inter_cornerCross`: in the ball of the new crossing the picture after
  the two dips is the standard crossing, the bottom of the sag over the bottom of the finger.

The proofs compare heights: the chart of the sag lies above the height `-1/40`, where the finger
has not yet moved south; and at the heights of the sag the layers of the chart of the finger are
centred on the western arm, and are pinched as soon as the sag starts to move west.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam

noncomputable section

namespace Skein.KCF

open KauffmanSphere

/-- The points of the slab `x < -5/2` of the standard `0`-smoothing are the points of the
western arm of the flat cross. -/
private theorem mem_zeroSmoothing_iff_west {p : EuclideanSpace ℝ (Fin 3)}
    (h : p 0 < -(5 / 2)) : p ∈ zeroSmoothing ↔ p 2 = 0 ∧ |p 1| ≤ 1 / 4 := by
  have hp : p ∉ crossBox := fun hp => by
    have := abs_le.1 (hp 0)
    linarith [this.1]
  rw [mem_zeroSmoothing_iff_of_notMem_crossBox hp]
  constructor
  · rintro ⟨h2, h1 | h1⟩
    · exact ⟨h2, h1⟩
    · have := abs_le.1 h1
      linarith [this.1]
  · rintro ⟨h2, h1⟩
    exact ⟨h2, Or.inl h1⟩

/-- The points of the slab `y < -5/2` of the standard `0`-smoothing are the points of the
southern arm of the flat cross. -/
private theorem mem_zeroSmoothing_iff_south {p : EuclideanSpace ℝ (Fin 3)}
    (h : p 1 < -(5 / 2)) : p ∈ zeroSmoothing ↔ p 2 = 0 ∧ |p 0| ≤ 1 / 4 := by
  have hp : p ∉ crossBox := fun hp => by
    have := abs_le.1 (hp 1)
    linarith [this.1]
  rw [mem_zeroSmoothing_iff_of_notMem_crossBox hp]
  constructor
  · rintro ⟨h2, h1 | h1⟩
    · have := abs_le.1 h1
      linarith [this.1]
    · exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩
    exact ⟨h2, Or.inr h1⟩

/-! ### The charts and the `0`-smoothing -/

/-- The chart of the finger meets the standard `0`-smoothing in its flat strip only. -/
theorem zeroSmoothing_inter_cornerFingerChart :
    zeroSmoothing ∩ cornerFingerChart '' standardBall =
      cornerFingerChart '' ((fun q : ℝ × ℝ => (!₂[q.1, q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3))) ''
        (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
  ext x
  constructor
  · rintro ⟨hx, q, hq, rfl⟩
    have hq0 := abs_le.1 (hq 0)
    have hlt : cornerFingerChart q 0 < -(5 / 2) := by
      rw [cornerFingerChart_apply_zero]
      linarith [hq0.2]
    obtain ⟨h2, h1⟩ := (mem_zeroSmoothing_iff_west hlt).1 hx
    rw [cornerFingerChart_apply_two] at h2
    have hq2 : q 2 = 0 := by linarith
    rw [cornerFingerChart_apply_one, hq2, step_of_ge (by norm_num) (by norm_num),
      step_of_ge (by norm_num) (by norm_num)] at h1
    have e : -(14 / 5) * (1 - 1) + (1 / 80 + 79 / 80 * 1) * q 1 = q 1 := by ring
    rw [e] at h1
    have h1' := abs_le.1 h1
    refine ⟨q, ⟨(q 0, 4 * q 1), ⟨⟨hq0.1, hq0.2⟩, ⟨by linarith [h1'.1], by linarith [h1'.2]⟩⟩,
      ?_⟩, rfl⟩
    ext i
    fin_cases i
    · simp
    · simp
    · simp [hq2]
  · rintro ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl⟩
    have hmem : (!₂[t, s / 4, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall :=
      StripSurgery.flat_mem_standardBall (abs_le.2 ht) (abs_le.2 hs)
    refine ⟨?_, _, hmem, rfl⟩
    have hlt : cornerFingerChart (!₂[t, s / 4, 0] : EuclideanSpace ℝ (Fin 3)) 0 < -(5 / 2) := by
      rw [cornerFingerChart_apply_zero]
      simp only [Matrix.cons_val_zero]
      linarith [ht.2]
    rw [mem_zeroSmoothing_iff_west hlt, cornerFingerChart_apply_two, cornerFingerChart_apply_one]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [step_of_ge (by norm_num) (by norm_num), step_of_ge (by norm_num) (by norm_num)]
    refine ⟨by norm_num, ?_⟩
    have e : -(14 / 5) * (1 - 1) + (1 / 80 + 79 / 80 * 1) * (s / 4) = s / 4 := by ring
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [abs_le.2 hs]

/-- The chart of the sag meets the standard `0`-smoothing in its flat strip only. -/
theorem zeroSmoothing_inter_cornerSagChart :
    zeroSmoothing ∩ cornerSagChart '' standardBall =
      cornerSagChart '' ((fun q : ℝ × ℝ => (!₂[q.1, q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3))) ''
        (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
  ext x
  constructor
  · rintro ⟨hx, q, hq, rfl⟩
    have hq0 := abs_le.1 (hq 0)
    have hlt : cornerSagChart q 1 < -(5 / 2) := by
      rw [cornerSagChart_apply_one]
      linarith [hq0.2]
    obtain ⟨h2, h1⟩ := (mem_zeroSmoothing_iff_south hlt).1 hx
    rw [cornerSagChart_apply_two] at h2
    have hq2 : q 2 = 0 := by linarith
    rw [cornerSagChart_apply_zero, hq2, step_of_ge (by norm_num) (by norm_num),
      step_of_ge (by norm_num) (by norm_num)] at h1
    have e : -(14 / 5 * (1 - 1) + (1 / 80 + 79 / 80 * 1) * q 1) = -q 1 := by ring
    rw [e, abs_neg] at h1
    have h1' := abs_le.1 h1
    refine ⟨q, ⟨(q 0, 4 * q 1), ⟨⟨hq0.1, hq0.2⟩, ⟨by linarith [h1'.1], by linarith [h1'.2]⟩⟩,
      ?_⟩, rfl⟩
    ext i
    fin_cases i
    · simp
    · simp
    · simp [hq2]
  · rintro ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl⟩
    have hmem : (!₂[t, s / 4, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall :=
      StripSurgery.flat_mem_standardBall (abs_le.2 ht) (abs_le.2 hs)
    refine ⟨?_, _, hmem, rfl⟩
    have hlt : cornerSagChart (!₂[t, s / 4, 0] : EuclideanSpace ℝ (Fin 3)) 1 < -(5 / 2) := by
      rw [cornerSagChart_apply_one]
      simp only [Matrix.cons_val_zero]
      linarith [ht.2]
    rw [mem_zeroSmoothing_iff_south hlt, cornerSagChart_apply_two, cornerSagChart_apply_zero]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [step_of_ge (by norm_num) (by norm_num), step_of_ge (by norm_num) (by norm_num)]
    refine ⟨by norm_num, ?_⟩
    have e : -(14 / 5 * (1 - 1) + (1 / 80 + 79 / 80 * 1) * (s / 4)) = -(s / 4) := by ring
    rw [e, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [abs_le.2 hs]

/-! ### The two dips miss each other -/

/-- The finger misses the chart of the sag: at the heights of the chart of the sag the finger
has not yet moved south. -/
theorem disjoint_cornerFinger_cornerSagChart :
    Disjoint (cornerFingerChart '' (cornerStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
      (cornerSagChart '' standardBall) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨⟨τ, σ⟩, ⟨-, hσ⟩, rfl⟩, rfl⟩ ⟨q, hq, hqx⟩
  have hq0 := abs_le.1 (hq 0)
  have hq2 := abs_le.1 (hq 2)
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hqx
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hqx
  simp only [cornerSagChart_apply_two, cornerFingerChart_apply_two, cornerStrip_apply_two,
    cornerSagChart_apply_one, cornerFingerChart_apply_one, cornerStrip_apply_one] at e1 e2
  -- the finger is above the depth `-5/4` there, so it has not moved south
  have hD : -(3 / 2) ≤ cornerDip τ := by linarith [hq2.1]
  rw [step_of_ge (by norm_num) hD] at e1
  have hs0 := step_nonneg (-(2 / 5)) (-(1 / 5)) (cornerDip τ)
  have hs1 := step_le_one (-(2 / 5)) (-(1 / 5)) (cornerDip τ)
  nlinarith [hσ.1, hσ.2, hq0.1, hq0.2]

/-! ### The new crossing -/

/-- **The crossing of the corner model.**  After the two dips the standard `0`-smoothing meets
the ball of the new crossing in the standard crossing: the upper band is a piece of the bottom
of the sag and the lower band a piece of the bottom of the finger. -/
theorem cornerTangle_inter_cornerCross :
    cornerTangle ∩ cornerCross '' standardBall =
      cornerCross '' (crossingTangle ∩ standardBall) := by
  ext x
  constructor
  · rintro ⟨hx, p, hp, rfl⟩
    have hp0 := abs_le.1 (hp 0)
    have hp1 := abs_le.1 (hp 1)
    rcases hx with ⟨hz, -⟩ | ⟨_, ⟨⟨τ, σ⟩, ⟨-, hσ⟩, rfl⟩, hF⟩ | ⟨_, ⟨⟨τ, σ⟩, ⟨-, hσ⟩, rfl⟩, hG⟩
    · -- no point of the `0`-smoothing lies over the corner
      have hlt : cornerCross p 0 < -(5 / 2) := by
        rw [cornerCross_apply_zero]
        linarith [hp1.1]
      have h1 := abs_le.1 ((mem_zeroSmoothing_iff_west hlt).1 hz).2
      rw [cornerCross_apply_one] at h1
      linarith [h1.1, hp0.2]
    · -- a point of the finger over the corner is a point of its bottom
      have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hF
      simp only [cornerFingerChart_apply_zero, cornerStrip_apply_zero, cornerCross_apply_zero]
        at e0
      have hτ : |τ| ≤ 3 / 2 := abs_le.2 ⟨by linarith [hp1.2], by linarith [hp1.1]⟩
      have hσ' : |σ| ≤ 1 := abs_le.2 hσ
      refine ⟨underStrip (-(4 * τ), σ), ⟨Or.inr ⟨?_, rfl⟩, fun k => ?_⟩, ?_⟩
      · show |σ / 4| ≤ 1 / 4
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      · fin_cases k
        · show |σ / 4| ≤ 3
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith
        · show |-(4 * τ)| ≤ 3
          rw [abs_le]
          constructor <;> linarith [hp1.1, hp1.2]
        · show |-hill (-(4 * τ))| ≤ 3
          rw [abs_neg, abs_of_nonneg (hill_nonneg _)]
          linarith [hill_le_one (-(4 * τ))]
      · rw [cornerCross_underStrip _ hσ', ← hF, cornerFingerChart_cornerStrip_of_abs_le hτ]
        ext i
        fin_cases i
        · simp
          ring
        · simp
        · simp
    · -- a point of the sag over the corner is a point of its bottom
      have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hG
      simp only [cornerSagChart_apply_one, cornerStrip_apply_zero, cornerCross_apply_one] at e1
      have hτ : |τ| ≤ 3 / 2 := abs_le.2 ⟨by linarith [hp0.1], by linarith [hp0.2]⟩
      have hσ' : |σ| ≤ 1 := abs_le.2 hσ
      refine ⟨overStrip (4 * τ, σ), ⟨Or.inl ⟨?_, rfl⟩, fun k => ?_⟩, ?_⟩
      · show |σ / 4| ≤ 1 / 4
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      · fin_cases k
        · show |4 * τ| ≤ 3
          rw [abs_le]
          constructor <;> linarith [hp0.1, hp0.2]
        · show |σ / 4| ≤ 3
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith
        · show |hill (4 * τ)| ≤ 3
          rw [abs_of_nonneg (hill_nonneg _)]
          linarith [hill_le_one (4 * τ)]
      · rw [cornerCross_overStrip _ hσ', ← hG, cornerSagChart_cornerStrip_of_abs_le hτ]
        ext i
        fin_cases i
        · simp
        · simp
          ring
        · simp
  · rintro ⟨p, ⟨hpT, hpB⟩, rfl⟩
    have hp0 := abs_le.1 (hpB 0)
    have hp1 := abs_le.1 (hpB 1)
    refine ⟨Or.inr ?_, p, hpB, rfl⟩
    rcases hpT with ⟨h1, h2⟩ | ⟨h0, h2⟩
    · -- the upper band is a piece of the bottom of the sag
      have h1' := abs_le.1 h1
      have hp : p = overStrip (p 0, 4 * p 1) := by
        ext i
        fin_cases i
        · simp [overStrip]
        · simp [overStrip]
        · simpa [overStrip] using h2
      have hs : |4 * p 1| ≤ 1 := abs_le.2 ⟨by linarith [h1'.1], by linarith [h1'.2]⟩
      have hτ : |p 0 / 4| ≤ 3 / 2 := abs_le.2 ⟨by linarith [hp0.1], by linarith [hp0.2]⟩
      refine Or.inr ⟨cornerStrip (p 0 / 4, 4 * p 1), ⟨(p 0 / 4, 4 * p 1),
        ⟨⟨by linarith [hp0.1], by linarith [hp0.2]⟩, abs_le.1 hs⟩, rfl⟩, ?_⟩
      rw [cornerSagChart_cornerStrip_of_abs_le hτ]
      conv_rhs => rw [hp]
      rw [cornerCross_overStrip _ hs]
      ext i
      fin_cases i
      · simp
      · simp
        ring
      · simp
    · -- the lower band is a piece of the bottom of the finger
      have h0' := abs_le.1 h0
      have hp : p = underStrip (p 1, 4 * p 0) := by
        ext i
        fin_cases i
        · simp [underStrip]
        · simp [underStrip]
        · simpa [underStrip] using h2
      have hs : |4 * p 0| ≤ 1 := abs_le.2 ⟨by linarith [h0'.1], by linarith [h0'.2]⟩
      have hτ : |-(p 1 / 4)| ≤ 3 / 2 := abs_le.2 ⟨by linarith [hp1.2], by linarith [hp1.1]⟩
      refine Or.inl ⟨cornerStrip (-(p 1 / 4), 4 * p 0), ⟨(-(p 1 / 4), 4 * p 0),
        ⟨⟨by linarith [hp1.2], by linarith [hp1.1]⟩, abs_le.1 hs⟩, rfl⟩, ?_⟩
      rw [cornerFingerChart_cornerStrip_of_abs_le hτ]
      conv_rhs => rw [hp]
      rw [cornerCross_underStrip _ hs]
      ext i
      fin_cases i
      · simp
        ring
      · simp
      · simp

end Skein.KCF
