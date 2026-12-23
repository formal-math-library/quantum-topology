import Canon.Lemmas.Supplements.CobordismAction.AxisStrands
import Canon.Lemmas.Supplements.CobordismAction.BallPaths

/-!
# A ball and a disc times an interval with a bead

For the first parameter `0` and the second parameter `1` the cubic function is a square, and the
bordisms of revolution are parts of a ball.  A bead is on the axis of the ball, between the middle
and the end of the axis.  The ball and the half of the shell around its middle which contains the
bead, a disc times an interval, are the two boxes with a bead.

## Main definitions

* `Supplements.beadBall`: a ball with a bead.
* `Supplements.beadDisc`: a disc times an interval with a bead.
-/

open HigherBord HigherFusion

noncomputable section

namespace Supplements

open AxisStrand (beadInterval beaded)

/-- Cuts before, through the middle of and behind a ball with a bead are good. -/
theorem hasGoodCuts_ball {k : Fin 3 → ℕ} {c : ∀ i : Fin 3, Fin (k i + 1) → ℝ}
    (h₀ : ∀ j, 15 ≤ |c 0 j|)
    (h₁ : ∀ j, |c 1 j| = 2 ∨ c 1 j = 0 ∧ ((∀ y, c 2 y = -(7 / 2)) ∨ ∀ y, 0 ≤ c 2 y))
    (h₂ : ∀ j, c 2 j = -(7 / 2) ∨ c 2 j = 0 ∨ c 2 j = 7 / 2) :
    HasGoodCuts c 0 1 beadInterval := by
  have e : ∀ h, cubicValue 0 1 h = 3 * h ^ 2 - 2 := fun h => by
    rw [cubicValue]
    ring
  have hle : ∀ j, c 2 j ≤ 7 / 2 := fun j => by rcases h₂ j with h | h | h <;> rw [h] <;> norm_num
  refine ⟨by norm_num, by norm_num, h₀, fun j => ?_, hle, fun j h hh => ?_,
    fun j h t ht₀ ht₁ _ _ hh => ?_⟩
  · rcases h₁ j with h | ⟨h, -⟩
    · rw [h]
      norm_num
    · rw [h]
      norm_num
  · rw [e]
    rcases h₁ j with h' | ⟨h', h''⟩
    · refine .inl ?_
      have h₃ : 7 / 4 ≤ |h| := by
        have := abs_sub_abs_le_abs_sub (c 1 j) (-h)
        rw [abs_neg, abs_sub_comm, h'] at this
        linarith
      have h₄ : (7 / 4) ^ 2 ≤ h ^ 2 := by
        rw [← sq_abs h]
        gcongr
      linarith [hle (Fin.last _)]
    · rw [h', sub_zero, abs_neg] at hh
      have h₄ : h ^ 2 ≤ (1 / 4) ^ 2 := by
        rw [← sq_abs h]
        gcongr
      refine h''.imp (fun h₅ => ?_) fun h₅ => ?_
      · rw [h₅]
        nlinarith [sq_nonneg h]
      · linarith [h₅ 0]
  · rw [e] at hh
    obtain ⟨h₃, h₄⟩ := abs_le.1 hh
    have h₅ : 1 < 3 * h ^ 2 := by
      rcases h₂ j with h | h | h <;> rw [h] at h₃ h₄ <;> nlinarith
    refine ⟨fun h₆ => ?_, fun ⟨h₆, h₇⟩ => ?_⟩
    · rw [cubicSlope] at h₆
      have h₇ : h = 0 := by linarith
      rw [h₇] at h₅
      norm_num at h₅
    · have h₈ : 121 / 100 < h ^ 2 := by nlinarith
      have h₉ : h ^ 2 < 25 / 16 := by nlinarith
      rcases h₂ j with h | h | h <;> rw [h] at h₃ h₄ <;> linarith

/-- The cuts around a ball. -/
def ballCuts : BallCuts (fun _ => 1) 0 :=
  .point ![![-15, 15], ![-2, 2], ![-(7 / 2), 7 / 2]] (fun i => Fin.monotone_iff_le_succ.2 (by
    fin_cases i <;> norm_num [Fin.forall_fin_one])) 0 1

/-- The cuts around the half of the shell which contains the bead. -/
def discCuts : BallCuts (fun _ => 1) 0 :=
  .point ![![-15, 15], ![-2, 0], ![0, 7 / 2]] (fun i => Fin.monotone_iff_le_succ.2 (by
    fin_cases i <;> norm_num [Fin.forall_fin_one])) 0 1

/-- The cuts around a ball are good. -/
theorem isGood_ballCuts : ballCuts.IsGood beadInterval := fun _ => by
  refine hasGoodCuts_ball (fun j => (?_ : 15 ≤ |(![-15, 15] : Fin 2 → ℝ) j|))
    (fun j => .inl (?_ : |(![-2, 2] : Fin 2 → ℝ) j| = 2)) fun j => (?_ :
      (![-(7 / 2), 7 / 2] : Fin 2 → ℝ) j = _ ∨ (![-(7 / 2), 7 / 2] : Fin 2 → ℝ) j = _ ∨
        (![-(7 / 2), 7 / 2] : Fin 2 → ℝ) j = _) <;>
  fin_cases j <;> norm_num

/-- The cuts around the half of the shell are good. -/
theorem isGood_discCuts : discCuts.IsGood beadInterval := fun _ => by
  have h₀ : ∀ y, 0 ≤ (![0, 7 / 2] : Fin 2 → ℝ) y := fun y => by fin_cases y <;> norm_num
  refine hasGoodCuts_ball (fun j => (?_ : 15 ≤ |(![-15, 15] : Fin 2 → ℝ) j|))
    (fun j => (?_ : |(![-2, 0] : Fin 2 → ℝ) j| = 2 ∨ (![-2, 0] : Fin 2 → ℝ) j = 0).imp_right
      fun h => ⟨h, .inr h₀⟩) fun j => .inr (?_ :
        (![0, 7 / 2] : Fin 2 → ℝ) j = 0 ∨ (![0, 7 / 2] : Fin 2 → ℝ) j = 7 / 2) <;>
  fin_cases j <;> norm_num

variable {len : Fin 3 → ℕ}

/-- A ball with the bead `e`. -/
def beadBall (e : GapBead len) : PictureTuple (Cell.standard len) 1 (fun _ => 1) 0 :=
  (ballCuts.toFlat (beaded e) 1 fun _ => isGood_ballCuts).toTuple

/-- A disc times an interval with the bead `e`. -/
def beadDisc (e : GapBead len) : PictureTuple (Cell.standard len) 1 (fun _ => 1) 0 :=
  (discCuts.toFlat (beaded e) 1 fun _ => isGood_discCuts).toTuple

end Supplements
