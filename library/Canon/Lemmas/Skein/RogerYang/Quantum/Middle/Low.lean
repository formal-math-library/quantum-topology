/-
The move of the smoothing `A` onto the join of the lower two strands.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Middle.Chart
import Canon.Lemmas.Skein.RogerYang.Quantum.Middle.Moves

/-!
# The first smoothing joins the lower two strands

The smoothing `A` of the crossing is moved along the third and then along the second coordinate
onto the straight highest strand and the join of the lower two strands.

## Main statement

* `Skein.RogerYang.Quantum.Middle.moves_smoothedA`.
-/

open scoped ContDiff
open Set Function

noncomputable section

namespace Skein.RogerYang.Quantum.Middle

open PillarSlide (contDiff_plateau)

/-- The second coordinate of the highest strand of `smoothedA`. -/
def highSide (x : ℝ) : ℝ :=
  bump x * (turnOut (cornerTime x) / 128 - 1 / 8)

/-- The second coordinate of the lower join of `smoothedA`. -/
def lowSide (x : ℝ) : ℝ :=
  bump x * (turnIn (cornerTime x) / 128 - 1 / 8)

/-- The rise of the highest strand of `smoothedA`. -/
def highLift (x : ℝ) : ℝ :=
  2 - (2 * step x + hill (turnOut (cornerTime x)) - hill (turnIn (cornerTime x)) - 1)

/-- The rise of the lower join of `smoothedA`. -/
def lowLift (x : ℝ) : ℝ :=
  lowerHeight x - (hill (turnIn (cornerTime x)) - hill (turnOut (cornerTime x)) - 1)

/-- A function which is `1` on the highest strand of `smoothedA` and `0` on the lower join:
near the crossing it is read off the second coordinate, left of it off the height. -/
def highWeight (x y z : ℝ) : ℝ :=
  Real.smoothTransition (1 - 16 * x) *
    (Real.smoothTransition (16 * x + 4) * (128 * (y - lowSide x) / smoothAbs (cornerTime x)) +
      (1 - Real.smoothTransition (16 * x + 4)) * Real.smoothTransition (4 * z + 3))

theorem abs_side_le (x : ℝ) : |highSide x| ≤ 1 ∧ |lowSide x| ≤ 1 := by
  rcases le_or_gt (3 / 4) |x| with h | h
  · simp [highSide, lowSide, bump_of_le_abs h]
  · obtain ⟨h1, h2⟩ := abs_lt.1 h
    have ht : cornerTime x ∈ Icc (-81 : ℝ) 112 :=
      ⟨by simp only [cornerTime]; linarith, by simp only [cornerTime]; linarith⟩
    obtain ⟨hb0, hb1⟩ := bump_mem x
    obtain ⟨e1, e2⟩ := abs_turn_sub_le ht
    rw [highSide, lowSide, abs_mul, abs_mul, abs_of_nonneg hb0]
    exact ⟨mul_le_one₀ hb1 (abs_nonneg _) e2, mul_le_one₀ hb1 (abs_nonneg _) e1⟩

theorem lowSide_le {x : ℝ} (h : |x| ≤ 1 / 8) : lowSide x ≤ -(1 / 8) := by
  rw [lowSide, bump_of_abs_le (h.trans (by norm_num)), one_mul]
  linarith [turnIn_nonpos (cornerTime x)]

theorem turns_of_le {x : ℝ} (h : x ≤ -(3 / 16)) :
    turnIn (cornerTime x) = cornerTime x ∧ turnOut (cornerTime x) = 0 ∧
      hill (cornerTime x) = 0 := by
  have hc : cornerTime x ≤ -8 := by simp only [cornerTime]; linarith
  exact ⟨turnIn_of_le (by linarith), turnOut_of_le (by linarith),
    hill_of_one_le (le_abs.2 (Or.inr (by linarith)))⟩

theorem highLift_mem (x : ℝ) :
    2 - highLift x ∈ Icc (-2 : ℝ) 2 ∧ lowerHeight x - lowLift x ∈ Icc (-2 : ℝ) 0 := by
  have hi0 := hill_nonneg (turnIn (cornerTime x))
  have hi1 := hill_le_one (turnIn (cornerTime x))
  have ho0 := hill_nonneg (turnOut (cornerTime x))
  have ho1 := hill_le_one (turnOut (cornerTime x))
  obtain ⟨hs0, hs1⟩ := step_mem x
  refine ⟨?_, by simp only [lowLift]; constructor <;> linarith⟩
  simp only [highLift]
  rcases le_or_gt (-(1 / 2)) x with h | h
  · rw [step_of_ge h]
    constructor <;> linarith
  · obtain ⟨i, o, e⟩ := turns_of_le (show x ≤ -(3 / 16) by linarith)
    rw [i, o, e, hill_zero]
    constructor <;> linarith

theorem highWeight_high {x z : ℝ} (hx : x ≤ 0) (hz : x < -(3 / 16) → -(1 / 2) ≤ z) :
    highWeight x (highSide x) z = 1 := by
  rw [highWeight, Real.smoothTransition.one_of_one_le (x := 1 - 16 * x) (by linarith), one_mul]
  have e1 : Real.smoothTransition (16 * x + 4) *
      (128 * (highSide x - lowSide x) / smoothAbs (cornerTime x)) =
      Real.smoothTransition (16 * x + 4) := by
    rcases le_or_gt x (-(1 / 4)) with h | h
    · simp [Real.smoothTransition.zero_of_nonpos (show 16 * x + 4 ≤ 0 by linarith)]
    · rw [highSide, lowSide, bump_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩),
        show 128 * (1 * (turnOut (cornerTime x) / 128 - 1 / 8) -
          1 * (turnIn (cornerTime x) / 128 - 1 / 8)) = smoothAbs (cornerTime x) by
            rw [← turnOut_sub_turnIn]; ring,
        div_self (smoothAbs_pos _).ne', mul_one]
  rw [e1]
  rcases le_or_gt (-(3 / 16)) x with h | h
  · simp [Real.smoothTransition.one_of_one_le (show 1 ≤ 16 * x + 4 by linarith)]
  · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * z + 3 by linarith [hz h])]
    ring

theorem highWeight_low {x z : ℝ} (hz : x < -(3 / 16) → z ≤ -(3 / 4)) :
    highWeight x (lowSide x) z = 0 := by
  rw [highWeight, sub_self, mul_zero, zero_div, mul_zero, zero_add]
  rcases le_or_gt (1 / 16) x with h | h
  · simp [Real.smoothTransition.zero_of_nonpos (show 1 - 16 * x ≤ 0 by linarith)]
  · rcases le_or_gt (-(3 / 16)) x with h' | h'
    · simp [Real.smoothTransition.one_of_one_le (show 1 ≤ 16 * x + 4 by linarith)]
    · simp [Real.smoothTransition.zero_of_nonpos (show 4 * z + 3 ≤ 0 by linarith [hz h'])]

theorem lifts_of_one_le_abs {x : ℝ} (h : 1 ≤ |x|) :
    lowLift x = 0 ∧ (highLift x = 0 ∨ Real.smoothTransition (1 - 16 * x) = 0) := by
  rcases le_abs.1 h with h | h
  · have hc : 144 ≤ cornerTime x := by simp only [cornerTime]; linarith
    refine ⟨?_, Or.inr (Real.smoothTransition.zero_of_nonpos (by linarith))⟩
    rw [lowLift, lowerHeight_of_ge h, turnIn_of_ge (by linarith), turnOut_of_ge (by linarith),
      hill_zero, hill_of_one_le (x := cornerTime x) (le_abs.2 (Or.inl (by linarith)))]
    ring
  · obtain ⟨i, o, e⟩ := turns_of_le (show x ≤ -(3 / 16) by linarith)
    constructor
    · rw [lowLift, lowerHeight_of_le (by linarith), i, o, e, hill_zero]
      ring
    · left
      rw [highLift, step_of_le (by linarith), i, o, e, hill_zero]
      ring

/-- The cut-off of the highest strand. -/
def topPart (z : ℝ) : ℝ :=
  Real.smoothTransition (2 * z - 2) * Real.smoothTransition (2 * (3 - z))

/-- The cut-off of the two lower strands. -/
def bottomPart (z : ℝ) : ℝ :=
  Real.smoothTransition (2 - 2 * z) * Real.smoothTransition (2 * (3 + z))

theorem topPart_of_top {z : ℝ} (h : z ∈ Icc (7 / 4 : ℝ) (9 / 4)) :
    topPart z = 1 ∧ bottomPart z = 0 := by
  constructor
  · rw [topPart, Real.smoothTransition.one_of_one_le (by linarith [h.1]),
      Real.smoothTransition.one_of_one_le (by linarith [h.2]), mul_one]
  · rw [bottomPart, Real.smoothTransition.zero_of_nonpos (by linarith [h.1]), zero_mul]

theorem topPart_of_bottom {z : ℝ} (h : z ∈ Icc (-(9 / 4) : ℝ) (1 / 4)) :
    topPart z = 0 ∧ bottomPart z = 1 := by
  constructor
  · rw [topPart, Real.smoothTransition.zero_of_nonpos (by linarith [h.2]), zero_mul]
  · rw [bottomPart, Real.smoothTransition.one_of_one_le (by linarith [h.2]),
      Real.smoothTransition.one_of_one_le (by linarith [h.1]), mul_one]

theorem topPart_of_le_abs {z : ℝ} (h : 3 ≤ |z|) : topPart z = 0 ∧ bottomPart z = 0 := by
  rcases le_abs.1 h with h | h
  · rw [topPart, bottomPart,
      Real.smoothTransition.zero_of_nonpos (x := 2 * (3 - z)) (by linarith),
      Real.smoothTransition.zero_of_nonpos (x := 2 - 2 * z) (by linarith)]
    simp
  · rw [topPart, bottomPart, Real.smoothTransition.zero_of_nonpos (x := 2 * z - 2) (by linarith),
      Real.smoothTransition.zero_of_nonpos (x := 2 * (3 + z)) (by linarith)]
    simp

/-- **The smoothing `A` moves onto the join of the lower two strands.** -/
theorem moves_smoothedA : Moves smoothedA joinedLow := by
  have hk := contDiff_coord
  have hst : ∀ {f : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun p => Real.smoothTransition (f p) := fun hf =>
    Real.smoothTransition.contDiff.comp hf
  have hct := contDiff_cornerTime.comp (hk 0)
  have hin := contDiff_turnIn.comp hct
  have hout := contDiff_turnOut.comp hct
  have hbump := contDiff_bump.comp (hk 0)
  have hplat := contDiff_plateau.comp (hk 1)
  have hlowSide : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => lowSide (p 0) :=
    hbump.mul ((hin.div_const 128).sub contDiff_const)
  have hhighSide : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => highSide (p 0) :=
    hbump.mul ((hout.div_const 128).sub contDiff_const)
  have hhighLift : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => highLift (p 0) :=
    contDiff_const.sub ((((contDiff_const.mul (contDiff_step.comp (hk 0))).add
      (contDiff_hill.comp hout)).sub (contDiff_hill.comp hin)).sub contDiff_const)
  have hlowLift : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => lowLift (p 0) :=
    (contDiff_lowerHeight.comp (hk 0)).sub
      (((contDiff_hill.comp hin).sub (contDiff_hill.comp hout)).sub contDiff_const)
  have hζ : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
      Real.smoothTransition (16 * p 0 + 4) :=
    hst ((contDiff_const.mul (hk 0)).add contDiff_const)
  have hweight : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
      highWeight (p 0) (p 1) (p 2) :=
    (hst (contDiff_const.sub (contDiff_const.mul (hk 0)))).mul
      ((hζ.mul ((contDiff_const.mul ((hk 1).sub hlowSide)).div (contDiff_smoothAbs.comp hct)
        fun p => (smoothAbs_pos _).ne')).add
        ((contDiff_const.sub hζ).mul (hst ((contDiff_const.mul (hk 2)).add contDiff_const))))
  -- the move along the third coordinate
  obtain ⟨D₁, hD₁, -, -, hmove₁⟩ := exists_isBallMotion_shift
    (b := fun p => plateau (p 1) * levelCut (p 2) * (lowLift (p 0) +
      (highLift (p 0) - lowLift (p 0)) * highWeight (p 0) (p 1) (p 2)))
    ((hplat.mul (contDiff_levelCut.comp (hk 2))).mul
      (hlowLift.add ((hhighLift.sub hlowLift).mul hweight)))
    (by
      rintro p ⟨i, hi⟩
      fin_cases i
      · obtain ⟨e1, e2 | e2⟩ := lifts_of_one_le_abs (show 1 ≤ |p 0| by simp at hi; linarith)
        · simp [e1, e2]
        · simp [e1, highWeight, e2]
      · simp [plateau_of_three_le (show 3 ≤ |p 1| by simpa using hi)]
      · simp [levelCut_of_le_abs (show 3 ≤ |p 2| by simpa using hi)])
    2 (fun h => absurd rfl h)
  -- the move along the second coordinate
  have hup : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => topPart (p 2) :=
    (hst ((contDiff_const.mul (hk 2)).sub contDiff_const)).mul
      (hst (contDiff_const.mul (contDiff_const.sub (hk 2))))
  have hdown : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => bottomPart (p 2) :=
    (hst (contDiff_const.sub (contDiff_const.mul (hk 2)))).mul
      (hst (contDiff_const.mul (contDiff_const.add (hk 2))))
  obtain ⟨D₂, hD₂, -, -, hmove₂⟩ := exists_isBallMotion_shift
    (b := fun p => plateau (p 1) * (topPart (p 2) * -highSide (p 0) +
      bottomPart (p 2) * ((-hill (p 0) - lowSide (p 0)) * beside (p 0) (p 1))))
    (hplat.mul ((hup.mul hhighSide.neg).add
      (hdown.mul ((((contDiff_hill.comp (hk 0)).neg).sub hlowSide).mul contDiff_beside))))
    (by
      rintro p ⟨i, hi⟩
      fin_cases i
      · simp at hi
        simp [highSide, lowSide, bump_of_le_abs (show 3 / 4 ≤ |p 0| by linarith),
          hill_of_one_le (show 1 ≤ |p 0| by linarith)]
      · simp [plateau_of_three_le (show 3 ≤ |p 1| by simpa using hi)]
      · obtain ⟨e1, e2⟩ := topPart_of_le_abs (show 3 ≤ |p 2| by simpa using hi)
        simp [e1, e2])
    1 (fun _ p h0 h1 => by
      have hn : turnOut (cornerTime 0) = 16 := by
        rw [cornerTime, mul_zero, zero_add, turnOut_of_ge (by norm_num)]
      simp [h0, h1, highSide, hn]
      norm_num)
  refine ⟨_, hD₂.comp hD₁, ?_⟩
  rw [smoothedA, joinedLow, image_union]
  congr 1
  · refine image_band (x := id) (x' := id) fun x hx σ hσ => ?_
    obtain ⟨⟨hl0, hl1⟩, -⟩ := highLift_mem x
    obtain ⟨hs, -⟩ := abs_side_le x
    have hlift : 2 - highLift x = 2 * step x + hill (turnOut (cornerTime x)) -
        hill (turnIn (cornerTime x)) - 1 := by rw [highLift]; ring
    have e1 : D₁ 1 !₂[x, highSide x, 2 - highLift x + σ] = !₂[x, highSide x, 2 + σ] := by
      refine hmove₁ _ _ (fun i hi => by fin_cases i <;> simp at hi ⊢) fun r hr hrk => ?_
      have r0 : r 0 = x := by simpa using hr 0 (by decide)
      have r1 : r 1 = highSide x := by simpa using hr 1 (by decide)
      simp at hrk
      have hz : r 2 ∈ Icc (-(9 / 4) : ℝ) (9 / 4) := by
        rcases mem_uIcc.1 hrk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          constructor <;> linarith [hσ.1, hσ.2]
      have hw : highWeight x (highSide x) (r 2) = 1 := by
        refine highWeight_high hx.2 fun h => ?_
        obtain ⟨i, o, e⟩ := turns_of_le h.le
        rw [hlift, i, o, e, hill_zero] at hrk
        obtain ⟨hs0, hs1⟩ := step_mem x
        rcases mem_uIcc.1 hrk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [hσ.1, hσ.2]
      simp [r0, r1, hw, plateau_of_mem_uIcc hs hs left_mem_uIcc,
        levelCut_of_mem (z := r 2) ⟨by linarith [hz.1], by linarith [hz.2]⟩]
    change D₂ 1 (D₁ 1 !₂[x, highSide x, _ + σ]) = !₂[x, 0, 2 + σ]
    rw [← hlift, e1]
    refine hmove₂ _ _ (fun i hi => by fin_cases i <;> simp at hi ⊢) fun r hr hrk => ?_
    have r0 : r 0 = x := by simpa using hr 0 (by decide)
    have r2 : r 2 = 2 + σ := by simpa using hr 2 (by decide)
    simp at hrk
    obtain ⟨t1, t2⟩ := topPart_of_top (z := 2 + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    simp [r0, r2, t1, t2, plateau_of_mem_uIcc hs (by norm_num : |(0 : ℝ)| ≤ 1) hrk]
  · refine image_band (x := id) (x' := id) fun x hx σ hσ => ?_
    obtain ⟨-, hl0, hl1⟩ := highLift_mem x
    obtain ⟨-, hs⟩ := abs_side_le x
    obtain ⟨hL0, hL1⟩ := lowerHeight_mem x
    have hlift : lowerHeight x - lowLift x = hill (turnIn (cornerTime x)) -
        hill (turnOut (cornerTime x)) - 1 := by rw [lowLift]; ring
    have e1 : D₁ 1 !₂[x, lowSide x, lowerHeight x - lowLift x + σ] =
        !₂[x, lowSide x, lowerHeight x + σ] := by
      refine hmove₁ _ _ (fun i hi => by fin_cases i <;> simp at hi ⊢) fun r hr hrk => ?_
      have r0 : r 0 = x := by simpa using hr 0 (by decide)
      have r1 : r 1 = lowSide x := by simpa using hr 1 (by decide)
      simp at hrk
      have hz : r 2 ∈ Icc (-(9 / 4) : ℝ) (1 / 4) := by
        rcases mem_uIcc.1 hrk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          constructor <;> linarith [hσ.1, hσ.2]
      have hw : highWeight x (lowSide x) (r 2) = 0 := by
        refine highWeight_low fun h => ?_
        obtain ⟨i, o, e⟩ := turns_of_le h.le
        rw [hlift, i, o, e, hill_zero] at hrk
        have hlow : lowerHeight x ≤ -1 := by
          have := half_le_smoothTransition (show 1 / 2 ≤ (1 - x) / 2 by linarith)
          rw [lowerHeight]
          linarith
        rcases mem_uIcc.1 hrk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [hσ.1, hσ.2]
      simp [r0, r1, hw, plateau_of_mem_uIcc hs hs left_mem_uIcc,
        levelCut_of_mem (z := r 2) ⟨by linarith [hz.1], by linarith [hz.2]⟩]
    change D₂ 1 (D₁ 1 !₂[x, lowSide x, _ + σ]) = !₂[x, -hill x, lowerHeight x + σ]
    rw [← hlift, e1]
    refine hmove₂ _ _ (fun i hi => by fin_cases i <;> simp at hi ⊢) fun r hr hrk => ?_
    have r0 : r 0 = x := by simpa using hr 0 (by decide)
    have r2 : r 2 = lowerHeight x + σ := by simpa using hr 2 (by decide)
    simp at hrk
    obtain ⟨t1, t2⟩ := topPart_of_bottom (z := lowerHeight x + σ)
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hbes : beside x (r 1) = 1 := beside_of_le fun h => by
      have hh := half_le_hill (h.trans (by norm_num))
      rcases mem_uIcc.1 hrk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [lowSide_le h]
    simp [r0, r2, t1, t2, hbes, plateau_of_mem_uIcc hs (abs_neg_hill_le x) hrk]

end Skein.RogerYang.Quantum.Middle
