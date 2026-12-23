/-
A graph over a tunnel that crosses a given one once and ends at given angles.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinLegs

/-!
# The angles of a thin arc

Over a tunnel a lower circle is a graph near the middle.  A second graph crosses it once, near the
middle, and ends at given angles on both sides.

## Main definitions

* `RefinedNotions.OpenBookClass.thinAngle`: the second graph.

## Main results

* `RefinedNotions.OpenBookClass.thinAngle_sub_pos`: it is on one side of the first graph after the
  crossing, and on the other before.
-/

open Set Function Topology
open FurtherProofs.ContactClass
open scoped Real

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- The graph that crosses `f` at the height `R / 4` with the slope `κ` and ends at the angles
`κ * A true` and `-κ * A false`.  Heights are `2 * R * t`. -/
def thinAngle (f : ℝ → ℝ) (κ R : ℝ) (A : Bool → ℝ) (t : ℝ) : ℝ :=
  (1 - unitClamp (16 * t - 3) - unitClamp (1 - 16 * t)) *
      (f (R / 2 * unitClamp (4 * t)) + κ * (R / 2 * unitClamp (4 * t) - R / 4)) +
    κ * (unitClamp (16 * t - 3) * A true - unitClamp (1 - 16 * t) * A false)

variable {f : ℝ → ℝ} {κ R t : ℝ} {A : Bool → ℝ}

/-- The clamp has values in the unit interval. -/
theorem unitClamp_mem (y : ℝ) : unitClamp y ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The clamp is continuous. -/
theorem continuous_unitClamp : Continuous unitClamp := by
  unfold unitClamp
  fun_prop

/-- After the crossing. -/
theorem thinAngle_of_le (ht : 1 / 4 ≤ t) : thinAngle f κ R A t = κ * A true := by
  rw [thinAngle, unitClamp_of_one_le (by linarith), unitClamp_of_nonpos (by linarith)]
  ring

/-- Before the crossing. -/
theorem thinAngle_of_nonpos (ht : t ≤ 0) : thinAngle f κ R A t = -κ * A false := by
  rw [thinAngle, unitClamp_of_nonpos (y := 16 * t - 3) (by linarith),
    unitClamp_of_one_le (by linarith)]
  ring

/-- Near the crossing. -/
theorem thinAngle_of_mem (ht : t ∈ Icc (1 / 16 : ℝ) (3 / 16)) :
    thinAngle f κ R A t = f (2 * R * t) + κ * (2 * R * t - R / 4) := by
  rw [thinAngle, unitClamp_of_nonpos (y := 16 * t - 3) (by linarith [ht.2]),
    unitClamp_of_nonpos (y := 1 - 16 * t) (by linarith [ht.1]),
    unitClamp_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  ring_nf

/-- The graph is continuous. -/
theorem continuous_thinAngle (hR : 0 ≤ R) (hf : ContinuousOn f (Icc 0 (R / 2))) :
    Continuous (thinAngle f κ R A) := by
  have h1 := continuous_unitClamp
  have h2 : Continuous fun t => f (R / 2 * unitClamp (4 * t)) :=
    hf.comp_continuous (by fun_prop) fun t => by
      have h := unitClamp_mem (4 * t)
      exact ⟨mul_nonneg (by linarith) h.1, mul_le_of_le_one_right (by linarith) h.2⟩
  exact ((by fun_prop : Continuous fun t => 1 - unitClamp (16 * t - 3) - unitClamp (1 - 16 * t)).mul
    (h2.add (by fun_prop))).add (by fun_prop)

section Bounds

variable (hκ : κ ^ 2 = 1) (hR : 0 < R) (hf : ∀ z ∈ Icc 0 (R / 2), |f z| < 1 / 2)
  (hA : ∀ k, 1 / 2 ≤ A k)
include hκ hR hf hA

/-- **The graph crosses the other once**, with the slope `κ`. -/
theorem thinAngle_sub_pos (ht : t ≠ 1 / 8) :
    0 < κ * (thinAngle f κ R A t - f (R / 2 * unitClamp (4 * t))) * (t - 1 / 8) := by
  have hu := unitClamp_mem (4 * t)
  obtain ⟨c, hc⟩ : ∃ c, c = unitClamp (4 * t) := ⟨_, rfl⟩
  have hfc := hf (R / 2 * c) (hc ▸ ⟨mul_nonneg (by linarith) hu.1,
    mul_le_of_le_one_right (by linarith) hu.2⟩)
  have hκa : |κ| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hκ, one_pow]
  have hκf : |κ * f (R / 2 * c)| < 1 / 2 := by rwa [abs_mul, hκa, one_mul]
  rw [abs_lt] at hκf
  have h1 := unitClamp_mem (16 * t - 3)
  have h2 := unitClamp_mem (1 - 16 * t)
  have e : κ * (thinAngle f κ R A t - f (R / 2 * c)) =
      (1 - unitClamp (16 * t - 3) - unitClamp (1 - 16 * t)) * (R / 2 * (c - 1 / 2)) +
        unitClamp (16 * t - 3) * (A true - κ * f (R / 2 * c)) -
          unitClamp (1 - 16 * t) * (A false + κ * f (R / 2 * c)) := by
    rw [thinAngle, ← hc]
    linear_combination ((1 - unitClamp (16 * t - 3) - unitClamp (1 - 16 * t)) *
      (R / 2 * c - R / 4) + unitClamp (16 * t - 3) * A true - unitClamp (1 - 16 * t) * A false) * hκ
  rw [← hc, e]
  rcases lt_or_gt_of_ne ht with ht | ht
  · refine mul_pos_of_neg_of_neg ?_ (sub_neg.2 ht)
    have h3 : c < 1 / 2 := by
      rw [hc, unitClamp]
      exact max_lt (by norm_num) (min_lt_iff.2 (Or.inr (by linarith)))
    rw [unitClamp_of_nonpos (y := 16 * t - 3) (by linarith)]
    have h4 := hA false
    have h5 : R / 2 * (c - 1 / 2) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have h6 : 0 < A false + κ * f (R / 2 * c) := by linarith
    rcases h2.2.lt_or_eq with h7 | h7
    · nlinarith [h2.1]
    · rw [h7]
      linarith
  · refine mul_pos ?_ (sub_pos.2 ht)
    have h3 : 1 / 2 < c := by
      rw [hc, unitClamp]
      exact lt_max_of_lt_right (lt_min (by norm_num) (by linarith))
    rw [unitClamp_of_nonpos (y := 1 - 16 * t) (by linarith)]
    have h4 := hA true
    have h5 : 0 < R / 2 * (c - 1 / 2) := mul_pos (by linarith) (by linarith)
    have h6 : 0 < A true - κ * f (R / 2 * c) := by linarith
    rcases h1.2.lt_or_eq with h7 | h7
    · nlinarith [h1.1]
    · rw [h7]
      linarith

/-- The graph stays over the page. -/
theorem abs_thinAngle_lt (hR1 : R ≤ 1) (hA' : ∀ k, A k < π / 2) :
    |thinAngle f κ R A t| < π / 2 := by
  have hu := unitClamp_mem (4 * t)
  obtain ⟨c, hc⟩ : ∃ c, c = unitClamp (4 * t) := ⟨_, rfl⟩
  have hfc := hf (R / 2 * c) (hc ▸ ⟨mul_nonneg (by linarith) hu.1,
    mul_le_of_le_one_right (by linarith) hu.2⟩)
  have hκa : |κ| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hκ, one_pow]
  have h0 : |f (R / 2 * c) + κ * (R / 2 * c - R / 4)| < π / 2 := by
    refine (abs_add_le _ _).trans_lt ?_
    have h1 : |R / 2 * c - R / 4| ≤ R / 4 := abs_le.2 ⟨by nlinarith [hu.1, hc], by
      nlinarith [hu.2, hc]⟩
    rw [abs_mul, hκa, one_mul]
    linarith [Real.pi_gt_three]
  have hA2 := fun k => (show |κ * A k| < π / 2 by
    rw [abs_mul, hκa, one_mul, abs_of_nonneg (by linarith [hA k])]
    exact hA' k)
  have key : ∀ {u y z : ℝ}, u ∈ Icc (0 : ℝ) 1 → |y| < π / 2 → |z| < π / 2 →
      |(1 - u) * y + u * z| < π / 2 := fun hu hy hz =>
    abs_lt.2 (convex_Ioo (-(π / 2)) (π / 2) (abs_lt.1 hy) (abs_lt.1 hz) (sub_nonneg.2 hu.2) hu.1
      (sub_add_cancel _ _))
  rw [thinAngle, ← hc]
  rcases le_total t (1 / 8) with ht | ht
  · rw [unitClamp_of_nonpos (y := 16 * t - 3) (by linarith)]
    convert key (unitClamp_mem (1 - 16 * t)) h0 (z := -(κ * A false)) (by
      rw [abs_neg]
      exact hA2 false) using 2
    ring
  · rw [unitClamp_of_nonpos (y := 1 - 16 * t) (by linarith)]
    convert key (unitClamp_mem (16 * t - 3)) h0 (hA2 true) using 2
    ring

end Bounds

/-- The angles at the ends. -/
theorem cos_thinAngle_of_le (hκ : κ ^ 2 = 1) (k : Bool) {y : ℝ} (hy : y ∈ Icc (1 / 4 : ℝ) 1) :
    Real.cos (thinAngle f κ R A (endHeight k * y)) = Real.cos (A k) := by
  have h1 : ∀ x, Real.cos (κ * x) = Real.cos x := fun x => by
    rcases mul_self_eq_one_iff.1 (sq κ ▸ hκ) with rfl | rfl <;> simp
  cases k
  · rw [thinAngle_of_nonpos (by simp only [endHeight]; norm_num; linarith [hy.1]), neg_mul,
      Real.cos_neg, h1]
  · rw [thinAngle_of_le (by simp only [endHeight]; norm_num; linarith [hy.1]), h1]

/-- **The graphs give thin legs.** -/
theorem isLegData_thinAngle {d : ℕ} {b δ : ℝ} {a : Fin d × Bool → ℝ → ℝ} {f : Fin d → ℝ → ℝ}
    {κ : Fin d → ℝ} {A : Fin d × Bool → ℝ} (hδ : 0 < δ) (hR : R ∈ Ioc (0 : ℝ) 1)
    (hac : ∀ k, Continuous (a k)) (hai : ∀ k, Injective (a k))
    (ham : ∀ k, ∀ x ∈ Icc (-1 : ℝ) 1, a k x ∈ Ioo (b + 2 * δ) (b + 2 * π - 2 * δ))
    (hane : ∀ k k', k ≠ k' → a k 0 ≠ a k' 0)
    (halt : ∀ k k', a k 0 < a k' 0 → ∀ x x', a k x < a k' x') (hκ : ∀ j, κ j ^ 2 = 1)
    (hfc : ∀ j, ContinuousOn (f j) (Icc 0 (R / 2)))
    (hf : ∀ j, ∀ z ∈ Icc 0 (R / 2), |f j z| < 1 / 2) (hA : ∀ k, A k ∈ Ico (1 / 2) (π / 2))
    (hA4 : ∀ k, 1 / 4 < Real.cos (A k))
    (hAlt : ∀ k k', a k 0 < a k' 0 → Real.cos (A k) < Real.cos (A k')) :
    IsLegData b δ R a fun j => thinAngle (f j) (κ j) R fun s => A (j, s) where
  pos := hδ
  radius_mem := hR
  continuous_position := hac
  injective := hai
  mem := ham
  position_ne := hane
  position_lt := halt
  continuous_angle j := continuous_thinAngle hR.1.le (hfc j)
  abs_lt j t _ := abs_thinAngle_lt (hκ j) hR.1 (hf j) (fun k => (hA (j, k)).1) hR.2
    fun k => (hA (j, k)).2
  mul_cos_lt k y hy := by
    have h1 := fun {y} => cos_thinAngle_of_le (f := f k.1) (R := R) (A := fun s => A (k.1, s))
      (hκ k.1) k.2 (y := y)
    have h2 := h1 (y := 1) (by norm_num)
    rw [mul_one] at h2
    rw [h2]
    rcases le_or_gt (1 / 4) y with h | h
    · rw [h1 ⟨h, hy.2.le⟩]
      exact mul_lt_of_lt_one_left (lt_trans (by norm_num) (hA4 k)) hy.2
    · exact (mul_le_of_le_one_right hy.1 (Real.cos_le_one _)).trans_lt (h.trans (hA4 k))
  cos_lt k k' h := by
    have h1 := fun k : Fin d × Bool =>
      cos_thinAngle_of_le (f := f k.1) (R := R) (A := fun s => A (k.1, s)) (hκ k.1) k.2 (y := 1)
        (by norm_num)
    simp only [mul_one] at h1
    rw [h1, h1]
    exact hAlt k k' h

end RefinedNotions.OpenBookClass

end
