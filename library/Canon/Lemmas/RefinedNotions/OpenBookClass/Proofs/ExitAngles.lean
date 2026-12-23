/-
A graph between two graphs over a tunnel that cross once.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinAngles

/-!
# The angles of the exits

Over a tunnel a lower circle and a thin arc are graphs that cross once.  The graph in the middle
leads out of the crossing between them.  Off the crossing its angles are constant.

## Main definitions

* `RefinedNotions.OpenBookClass.exitAngle`: the graph in the middle.

## Main results

* `RefinedNotions.OpenBookClass.exitAngle_sub_pos`: it is between the two graphs.
* `RefinedNotions.OpenBookClass.exitAngle_mem`: its angles off the crossing.
-/

open Set Function Topology
open FurtherProofs.ContactClass
open scoped Real

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- The graph in the middle between `f` and the thin angle. -/
def exitAngle (f : ℝ → ℝ) (κ R : ℝ) (A : Bool → ℝ) (t : ℝ) : ℝ :=
  (f (R / 2 * unitClamp (4 * t)) + thinAngle f κ R A t) / 2

variable {f : ℝ → ℝ} {κ R t : ℝ} {A : Bool → ℝ}

/-- The graph is continuous. -/
theorem continuous_exitAngle (hR : 0 ≤ R) (hf : ContinuousOn f (Icc 0 (R / 2))) :
    Continuous (exitAngle f κ R A) := by
  have h1 := continuous_unitClamp
  have h2 : Continuous fun t => f (R / 2 * unitClamp (4 * t)) :=
    hf.comp_continuous (by fun_prop) fun t => by
      have h := unitClamp_mem (4 * t)
      exact ⟨mul_nonneg (by linarith) h.1, mul_le_of_le_one_right (by linarith) h.2⟩
  exact (h2.add (continuous_thinAngle hR hf)).div_const 2

/-- Near the crossing. -/
theorem exitAngle_of_mem (ht : t ∈ Icc (1 / 16 : ℝ) (3 / 16)) :
    exitAngle f κ R A t = f (2 * R * t) + κ * (2 * R * t - R / 4) / 2 := by
  rw [exitAngle, thinAngle_of_mem ht, unitClamp_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  ring_nf

/-- The graph off the crossing. -/
theorem exitAngle_endHeight_mul (k : Bool) {y : ℝ} (hy : cond k (1 / 4) 0 ≤ y) :
    exitAngle f κ R A (endHeight k * y) =
      (f (R / 2 * cond k 1 0) + κ * endHeight k * A k) / 2 := by
  cases k
  · have h1 : endHeight false * y ≤ 0 := by
      simpa [endHeight] using hy
    rw [exitAngle, thinAngle_of_nonpos h1, unitClamp_of_nonpos (by linarith)]
    simp [endHeight]
  · have h1 : 1 / 4 ≤ endHeight true * y := by simpa [endHeight] using hy
    rw [exitAngle, thinAngle_of_le h1, unitClamp_of_one_le (by linarith)]
    simp [endHeight]

section Bounds

variable (hκ : κ ^ 2 = 1) (hR : 0 < R) (hf : ∀ z ∈ Icc 0 (R / 2), |f z| ≤ 1 / 8)
  (hA : ∀ k, A k ∈ Icc (1 : ℝ) (11 / 8))
include hκ hR hf hA

/-- The graph is on one side of the first one. -/
theorem exitAngle_sub_pos (ht : t ≠ 1 / 8) :
    0 < κ * (exitAngle f κ R A t - f (R / 2 * unitClamp (4 * t))) * (t - 1 / 8) ∧
      0 < κ * (thinAngle f κ R A t - exitAngle f κ R A t) * (t - 1 / 8) := by
  have h1 := thinAngle_sub_pos hκ hR (fun z hz => (hf z hz).trans_lt (by norm_num))
    (fun k => (by norm_num : (1 / 2 : ℝ) ≤ 1).trans (hA k).1) ht
  rw [exitAngle]
  constructor <;> linarith

/-- The graph stays over the page. -/
theorem abs_exitAngle_lt (hR1 : R ≤ 1) : |exitAngle f κ R A t| < π / 2 := by
  have hp := Real.pi_gt_three
  have hu := unitClamp_mem (4 * t)
  have h1 := hf (R / 2 * unitClamp (4 * t)) ⟨mul_nonneg (by linarith) hu.1,
    mul_le_of_le_one_right (by linarith) hu.2⟩
  have h2 := abs_thinAngle_lt (t := t) hκ hR (fun z hz => (hf z hz).trans_lt (by norm_num))
    (fun k => (by norm_num : (1 / 2 : ℝ) ≤ 1).trans (hA k).1) hR1 fun k =>
      (hA k).2.trans_lt (by linarith)
  rw [exitAngle, abs_lt]
  rw [abs_le] at h1
  rw [abs_lt] at h2
  constructor <;> linarith

/-- **The angles off the crossing** are between those of the two graphs. -/
theorem exitAngle_mem (k : Bool) {y : ℝ} (hy : cond k (1 / 4) 0 ≤ y) :
    κ * endHeight k * exitAngle f κ R A (endHeight k * y) ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have h1 := hf (R / 2 * cond k 1 0) (by cases k <;> simp <;> positivity)
  have h2 : (κ * endHeight k) ^ 2 = 1 := by
    rw [mul_pow, hκ]
    cases k <;> simp [endHeight]
  have h3 := hA k
  rw [exitAngle_endHeight_mul k hy]
  generalize κ * endHeight k = τ at h2 ⊢
  rw [abs_le] at h1
  rcases mul_self_eq_one_iff.1 (sq τ ▸ h2) with rfl | rfl <;> constructor <;> linarith [h3.1, h3.2]

/-- The graph meets the first one in the crossing only. -/
theorem exitAngle_ne (ht : t ≠ 1 / 8) (hft : |f (2 * R * t)| ≤ 1 / 8) :
    exitAngle f κ R A t ≠ f (2 * R * t) := fun e => by
  have key : ∀ k y, cond k (1 / 4) 0 ≤ y → t ≠ endHeight k * y := by
    rintro k y hy rfl
    have h1 := (exitAngle_mem hκ hR hf hA k hy).1
    have h2 : |κ * endHeight k| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, mul_pow, hκ]
      cases k <;> simp [endHeight]
    have h3 := h1.trans (le_abs_self _)
    rw [abs_mul, h2, one_mul, e] at h3
    linarith
  rcases lt_or_ge t (1 / 4) with h1 | h1
  · rcases le_or_gt t 0 with h0 | h0
    · exact key false (-t) (neg_nonneg.2 h0) (by simp [endHeight])
    · have h2 := (exitAngle_sub_pos hκ hR hf hA ht).1
      rw [unitClamp_of_mem ⟨by linarith, by linarith⟩, e] at h2
      ring_nf at h2
      exact lt_irrefl 0 h2
  · exact key true t h1 (by simp [endHeight])

/-- The exit passes below its own leg. -/
theorem mul_sin_exitAngle_lt (k : Bool) {y : ℝ} (hy : cond k (1 / 4) 0 ≤ y)
    (h : y * Real.cos (exitAngle f κ R A (endHeight k * y)) = Real.cos (A k)) :
    κ * endHeight k * (y * Real.sin (exitAngle f κ R A (endHeight k * y))) < Real.sin (A k) := by
  have hp := Real.pi_gt_three
  have h1 := exitAngle_mem hκ hR hf hA k hy
  have h2 : (κ * endHeight k) ^ 2 = 1 := by
    rw [mul_pow, hκ]
    cases k <;> simp [endHeight]
  have h3 := hA k
  generalize exitAngle f κ R A (endHeight k * y) = m at h h1 ⊢
  generalize κ * endHeight k = τ at h1 h2 ⊢
  have h4 : Real.cos (τ * m) = Real.cos m ∧ Real.sin (τ * m) = τ * Real.sin m := by
    rcases mul_self_eq_one_iff.1 (sq τ ▸ h2) with rfl | rfl <;> simp
  have h5 := Real.sin_pos_of_mem_Ioo (x := A k - τ * m)
    ⟨by linarith [h1.2, h3.1], by linarith [h1.1, h3.2]⟩
  have h6 := Real.cos_pos_of_mem_Ioo (x := τ * m) ⟨by linarith [h1.1], by linarith [h1.2]⟩
  rw [Real.sin_sub, h4.1, h4.2, ← h] at h5
  rw [h4.1] at h6
  nlinarith

/-- An exit reaches every distance from the edges of the tunnel once. -/
theorem subsingleton_exit (hR1 : R ≤ 1) (k : Bool) (c : ℝ) :
    {t | 1 / 4 < endHeight k * t ∧
      endHeight k * t * Real.cos (exitAngle f κ R A t) = c}.Subsingleton := fun t ht t' ht' => by
  have hk : endHeight k * endHeight k = 1 := by cases k <;> simp [endHeight]
  have h1 : ∀ {t}, 1 / 4 < endHeight k * t → exitAngle f κ R A t =
      (f (R / 2 * cond k 1 0) + κ * endHeight k * A k) / 2 := fun {t} h => by
    rw [← exitAngle_endHeight_mul k (y := endHeight k * t)
      (by cases k <;> simp only [cond_true, cond_false] <;> linarith), ← mul_assoc, hk, one_mul]
  have h2 := ht.2.trans ht'.2.symm
  rw [h1 ht.1, ← h1 ht'.1] at h2
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hk) (mul_right_cancel₀ (Real.cos_pos_of_mem_Ioo
    (abs_lt.1 (abs_exitAngle_lt hκ hR hf hA hR1))).ne' h2)

end Bounds

end RefinedNotions.OpenBookClass

end
