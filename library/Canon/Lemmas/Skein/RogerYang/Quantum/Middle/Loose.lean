/-
The move of the upper join and the lowest strand into the position of the crossing.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Middle.Chart
import Canon.Lemmas.Skein.RogerYang.Quantum.Middle.Moves

/-!
# Into the position of the crossing

The join of the upper two strands is moved sideways to the line `y = -1 / 8` and down to the height
`0`, and the lowest strand onto the line `y = x`, near the place of the crossing.

## Main statement

* `Skein.RogerYang.Quantum.Middle.exists_loose_move`: the move, with its values on the strands.
-/

open scoped ContDiff
open Set Function

noncomputable section

namespace Skein.RogerYang.Quantum.Middle

open PillarSlide (contDiff_plateau)

/-- The cut-off of the part above the lowest strand. -/
def highPart (z : ℝ) : ℝ :=
  Real.smoothTransition (z + 3 / 2) * Real.smoothTransition (2 * (3 - z))

/-- The cut-off of the lowest strand. -/
def lowPart (z : ℝ) : ℝ :=
  Real.smoothTransition (-z - 1 / 2) * Real.smoothTransition (2 * (3 + z))

theorem highPart_of_high {z : ℝ} (h : z ∈ Icc (-(1 / 4) : ℝ) (9 / 4)) :
    highPart z = 1 ∧ lowPart z = 0 := by
  constructor
  · rw [highPart, Real.smoothTransition.one_of_one_le (by linarith [h.1]),
      Real.smoothTransition.one_of_one_le (by linarith [h.2]), mul_one]
  · rw [lowPart, Real.smoothTransition.zero_of_nonpos (by linarith [h.1]), zero_mul]

theorem highPart_of_low {z : ℝ} (h : z ∈ Icc (-(9 / 4) : ℝ) (-(7 / 4))) :
    highPart z = 0 ∧ lowPart z = 1 := by
  constructor
  · rw [highPart, Real.smoothTransition.zero_of_nonpos (by linarith [h.2]), zero_mul]
  · rw [lowPart, Real.smoothTransition.one_of_one_le (by linarith [h.2]),
      Real.smoothTransition.one_of_one_le (by linarith [h.1]), mul_one]

theorem highPart_of_le_abs {z : ℝ} (h : 3 ≤ |z|) : highPart z = 0 ∧ lowPart z = 0 := by
  rcases le_abs.1 h with h | h
  · rw [highPart, lowPart, Real.smoothTransition.zero_of_nonpos (x := 2 * (3 - z)) (by linarith),
      Real.smoothTransition.zero_of_nonpos (x := -z - 1 / 2) (by linarith)]
    simp
  · rw [highPart, lowPart, Real.smoothTransition.zero_of_nonpos (x := z + 3 / 2) (by linarith),
      Real.smoothTransition.zero_of_nonpos (x := 2 * (3 + z)) (by linarith)]
    simp

theorem abs_mul_bump_le (x : ℝ) : |x * bump x| ≤ 3 / 4 := by
  rcases le_or_gt (3 / 4) |x| with h | h
  · rw [bump_of_le_abs h]
    norm_num
  · obtain ⟨h0, h1⟩ := bump_mem x
    rw [abs_mul, abs_of_nonneg h0]
    nlinarith [abs_nonneg x]

theorem abs_bump_div_le (x : ℝ) : |-(bump x / 8)| ≤ 1 := by
  obtain ⟨h0, h1⟩ := bump_mem x
  rw [abs_le]
  constructor <;> linarith

/-- **The move into the position of the crossing.** -/
theorem exists_loose_move : ∃ D, IsBallMotion D ∧ D 1 '' loose = crossed ∧
    (∀ x : ℝ, ∀ σ ∈ Icc (-(1 / 4) : ℝ) (1 / 4),
      D 1 !₂[x, -hill x, upperHeight x + σ] = !₂[x, -(bump x / 8), 2 * step x + σ]) ∧
    ∀ x : ℝ, ∀ σ ∈ Icc (-(1 / 4) : ℝ) (1 / 4),
      D 1 !₂[x, 0, -2 + σ] = !₂[x, x * bump x, -2 + σ] := by
  have hk := contDiff_coord
  have hst := fun (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiff ℝ ∞ f) =>
    Real.smoothTransition.contDiff.comp hf
  have hhigh : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => highPart (p 2) :=
    (hst _ ((hk 2).add contDiff_const)).mul
      (hst _ (contDiff_const.mul (contDiff_const.sub (hk 2))))
  have hlow : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => lowPart (p 2) :=
    (hst _ ((hk 2).neg.sub contDiff_const)).mul
      (hst _ (contDiff_const.mul (contDiff_const.add (hk 2))))
  have hplat : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => plateau (p 1) :=
    contDiff_plateau.comp (hk 1)
  have hbump := contDiff_bump.comp (hk 0)
  -- the move along the second coordinate
  obtain ⟨D₁, hD₁, -, -, hmove₁⟩ := exists_isBallMotion_shift
    (b := fun p => plateau (p 1) * (highPart (p 2) * ((hill (p 0) - bump (p 0) / 8) *
      beside (p 0) (p 1)) + lowPart (p 2) * (p 0 * bump (p 0))))
    (hplat.mul ((hhigh.mul (((contDiff_hill.comp (hk 0)).sub (hbump.div_const 8)).mul
      contDiff_beside)).add (hlow.mul ((hk 0).mul hbump))))
    (by
      rintro p ⟨i, hi⟩
      fin_cases i
      · simp [bump_of_le_abs (show 3 / 4 ≤ |p 0| by simp at hi; linarith),
          hill_of_one_le (show 1 ≤ |p 0| by simp at hi; linarith)]
      · simp [plateau_of_three_le (show 3 ≤ |p 1| by simpa using hi)]
      · obtain ⟨e1, e2⟩ := highPart_of_le_abs (show 3 ≤ |p 2| by simpa using hi)
        simp [e1, e2])
    1 (fun _ p h0 h1 => by simp [h0, h1])
  -- the move along the third coordinate
  obtain ⟨D₂, hD₂, -, hfix₂, hmove₂⟩ := exists_isBallMotion_shift
    (b := fun p => plateau (p 1) * highPart (p 2) * (2 * step (p 0) - upperHeight (p 0)))
    ((hplat.mul hhigh).mul ((contDiff_const.mul (contDiff_step.comp (hk 0))).sub
      (contDiff_upperHeight.comp (hk 0))))
    (by
      rintro p ⟨i, hi⟩
      fin_cases i
      · simp at hi
        rcases le_abs.1 hi with h | h
        · simp [step_of_ge (show -(1 / 2) ≤ p 0 by linarith),
            upperHeight_of_ge (show 1 ≤ p 0 by linarith)]
        · simp [step_of_le (show p 0 ≤ -(3 / 4) by linarith),
            upperHeight_of_le (show p 0 ≤ -1 by linarith)]
      · simp [plateau_of_three_le (show 3 ≤ |p 1| by simpa using hi)]
      · simp [(highPart_of_le_abs (show 3 ≤ |p 2| by simpa using hi)).1])
    2 (fun h => absurd rfl h)
  have hupper : ∀ x : ℝ, ∀ σ ∈ Icc (-(1 / 4) : ℝ) (1 / 4),
      D₂ 1 (D₁ 1 !₂[x, -hill x, upperHeight x + σ]) =
        !₂[x, -(bump x / 8), 2 * step x + σ] := by
    intro x σ hσ
    obtain ⟨hu0, hu2⟩ := upperHeight_mem x
    obtain ⟨hs0, hs1⟩ := step_mem x
    have hz : upperHeight x + σ ∈ Icc (-(1 / 4) : ℝ) (9 / 4) :=
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have e1 : D₁ 1 !₂[x, -hill x, upperHeight x + σ] =
        !₂[x, -(bump x / 8), upperHeight x + σ] := by
      refine hmove₁ _ _ (fun i hi => by fin_cases i <;> simp at hi ⊢) fun r hr hrk => ?_
      have r0 : r 0 = x := by simpa using hr 0 (by decide)
      have r2 : r 2 = upperHeight x + σ := by simpa using hr 2 (by decide)
      simp at hrk
      have hbes : beside x (r 1) = 1 := beside_of_le fun hx => by
        have hb : bump x = 1 := bump_of_abs_le (hx.trans (by norm_num))
        have hh := half_le_hill (hx.trans (by norm_num))
        rw [hb] at hrk
        rcases mem_uIcc.1 hrk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      obtain ⟨g1, g2⟩ := highPart_of_high hz
      simp [r0, r2, hbes, g1, g2, plateau_of_mem_uIcc (abs_neg_hill_le x) (abs_bump_div_le x) hrk]
      ring
    rw [e1]
    refine hmove₂ _ _ (fun i hi => by fin_cases i <;> simp at hi ⊢) fun r hr hrk => ?_
    have r0 : r 0 = x := by simpa using hr 0 (by decide)
    have r1 : r 1 = -(bump x / 8) := by simpa using hr 1 (by decide)
    simp at hrk
    have hz' : r 2 ∈ Icc (-(1 / 4) : ℝ) (9 / 4) := by
      rcases mem_uIcc.1 hrk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        constructor <;> linarith [hσ.1, hσ.2, hz.1, hz.2]
    simp [r0, r1, (highPart_of_high hz').1,
      plateau_of_mem_uIcc (abs_bump_div_le x) (abs_bump_div_le x) left_mem_uIcc]
  have hlower : ∀ x : ℝ, ∀ σ ∈ Icc (-(1 / 4) : ℝ) (1 / 4),
      D₂ 1 (D₁ 1 !₂[x, 0, -2 + σ]) = !₂[x, x * bump x, -2 + σ] := by
    intro x σ hσ
    have hz : -2 + σ ∈ Icc (-(9 / 4) : ℝ) (-(7 / 4)) :=
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    obtain ⟨g1, g2⟩ := highPart_of_low hz
    have e1 : D₁ 1 !₂[x, 0, -2 + σ] = !₂[x, x * bump x, -2 + σ] := by
      refine hmove₁ _ _ (fun i hi => by fin_cases i <;> simp at hi ⊢) fun r hr hrk => ?_
      have r0 : r 0 = x := by simpa using hr 0 (by decide)
      have r2 : r 2 = -2 + σ := by simpa using hr 2 (by decide)
      simp at hrk
      simp [r0, r2, g1, g2, plateau_of_mem_uIcc (by norm_num : |(0 : ℝ)| ≤ 1)
        ((abs_mul_bump_le x).trans (by norm_num)) hrk]
    rw [e1]
    exact hfix₂ 1 _ (by simp [g1])
  refine ⟨_, hD₂.comp hD₁, ?_, hupper, hlower⟩
  rw [loose, crossed, image_union,
    image_band (x := id) (x' := id) (D := D₂ 1 ∘ D₁ 1) fun t _ => hupper t,
    image_band (x := id) (x' := id) (D := D₂ 1 ∘ D₁ 1) fun t _ => hlower t]

end Skein.RogerYang.Quantum.Middle
