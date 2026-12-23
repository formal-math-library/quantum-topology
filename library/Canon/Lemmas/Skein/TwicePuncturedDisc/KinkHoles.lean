/-
The small loop of the kinked loop lies inside its big loop, and the rays from the centre of the
small loop miss the holes.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.KinkLoop
import Canon.Lemmas.Skein.TwicePuncturedDisc.KinkPieces
import Canon.Lemmas.Skein.TwicePuncturedDisc.PolarLoop

/-!
# The two loops of the kinked loop and the holes

The kinked loop `Skein.TwicePuncturedDisc.Plumbing.kinkCurve`, the image under the plane map of
the plumbing of the curve of slope `(1, 2)` of the punctured torus, passes through its double
point, the origin, at the parameters `t = 0` and `t = 1/2`.  This file proves that the points of
the small loop, of parameters `t ∈ [0, 1/2]`, are inner points and that the points of the big
loop, of parameters `t ∈ [1/2, 1]`, are outer points, and derives the three facts about the rays
from `X₀ = (0, 1/4)` which the transport of the kinked loop to the curl uses.

## Main results

* `Skein.TwicePuncturedDisc.Plumbing.inner_kinkCurve`,
  `Skein.TwicePuncturedDisc.Plumbing.outer_kinkCurve`: the points of the small loop are inner
  points, the points of the big loop are outer points.
* `Skein.TwicePuncturedDisc.Plumbing.one_lt_of_kinkCurve_eq`: on each ray from `X₀` the point of
  the big loop is farther than the point of the small loop.
* `Skein.TwicePuncturedDisc.Plumbing.one_lt_kinkCurve_of_le`,
  `Skein.TwicePuncturedDisc.Plumbing.one_lt_kinkCurve_of_ge`: the segments from `X₀` to the
  points of the small loop, and the rays from `X₀` beyond the points of the big loop, stay at
  distance greater than `1` from the centres of the two holes.
* `Skein.TwicePuncturedDisc.Plumbing.kinkCurve_sq_lt`: the kinked loop stays at distance less
  than `4` from the centre of the disc.
-/

open Real

namespace Skein.TwicePuncturedDisc.Plumbing

/-! ### The sign of the second coordinate of the fold -/

/-- A point of the fold with `μ cos ϑ > 0` lies above the axis. -/
theorem foldY_pos {μ ϑ : ℝ} (h : 0 < μ * cos ϑ) : 0 < foldY μ ϑ := by
  have h1 := nrm_pos μ
  have h2 := nrm_pos (sin ϑ)
  rw [foldY, show 10 / 3 * nrm μ * μ * cos ϑ = 10 / 3 * nrm μ * (μ * cos ϑ) by ring]
  positivity

/-! ### The small loop -/

/-- **The points of the small loop of the kinked loop are inner points.** -/
theorem inner_kinkCurve {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    Inner (kinkCurve t 0) (kinkCurve t 1) := by
  have hπ := pi_gt_three
  rcases lt_or_ge t (1 / 8) with h | h
  · rw [kinkCurve_of_abs_lt (abs_lt.2 ⟨by linarith, h⟩)]
    have h2 := sin_pi_rise_nonneg (x := 2 * t) (by linarith) (by linarith)
    exact inner_of_forward (two_pi_le_kinkSweep (by linarith))
      (by linarith [(kinkSweep_mem (2 * t)).2]) (by linarith)
      (by linarith [sin_le_one (π * rise (2 * t))])
  · rcases lt_or_ge (3 / 8) t with h' | h'
    · rw [kinkCurve_of_abs_sub_lt (abs_lt.2 ⟨by linarith, by linarith⟩)]
      have h2 := sin_pi_rise_nonpos (x := 2 * t - 1) (by linarith) (by linarith)
      exact inner_of_backward (three_pi_le_kinkSweepBack (by linarith))
        (by linarith [(kinkSweepBack_mem (2 * t - 1)).2]) (by linarith)
        (by linarith [neg_one_le_sin (π * rise (2 * t - 1))])
    · rw [kinkCurve_of_mem_Ioo_left (by linarith) (by linarith)]
      refine inner_of_vertical (by norm_num) (by norm_num) (abs_turn_le_one _) ?_ (cos_le_one _)
      exact cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)

/-- The open small loop of the kinked loop lies above the axis. -/
theorem kinkCurve_one_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 2) : 0 < kinkCurve t 1 := by
  have hπ := pi_gt_three
  rcases lt_or_ge t (1 / 8) with h | h
  · rw [kinkCurve_of_abs_lt (abs_lt.2 ⟨by linarith, h⟩)]
    have h2 : 2 * π < kinkSweep (2 * t) := two_pi_lt_kinkSweep_iff.2 (by linarith)
    have h3 := (kinkSweep_mem (2 * t)).2
    have h4 := sin_pi_rise_nonneg (x := 2 * t) (by linarith) (by linarith)
    have h5 : 0 < sin (kinkSweep (2 * t)) := by
      rw [← sin_sub_two_pi]
      exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h6 : 0 < cos (kinkSweep (2 * t)) := by
      rw [← cos_sub_two_pi]
      exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    exact foldY_pos (mul_pos (by linarith) h6)
  · rcases lt_or_ge (3 / 8) t with h' | h'
    · rw [kinkCurve_of_abs_sub_lt (abs_lt.2 ⟨by linarith, by linarith⟩)]
      have h2 : 2 * π < kinkSweep (-(2 * t - 1)) := two_pi_lt_kinkSweep_iff.2 (by linarith)
      have h3 := (kinkSweep_mem (-(2 * t - 1))).2
      have h4 := sin_pi_rise_nonpos (x := 2 * t - 1) (by linarith) (by linarith)
      have h5 : sin (kinkSweepBack (2 * t - 1)) < 0 := by
        rw [kinkSweepBack, add_comm, sin_add_pi, neg_lt_zero, ← sin_sub_two_pi]
        exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have h6 : cos (kinkSweepBack (2 * t - 1)) < 0 := by
        rw [kinkSweepBack, add_comm, cos_add_pi, neg_lt_zero, ← cos_sub_two_pi]
        exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      exact foldY_pos (mul_pos_of_neg_of_neg (by linarith) h6)
    · rw [kinkCurve_of_mem_Ioo_left (by linarith) (by linarith)]
      have h2 : |-(13 / 40 * turn (sin (π * (2 * t - 1 / 2))))| ≤ 13 / 40 := by
        rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 40)]
        exact mul_le_of_le_one_right (by norm_num) (abs_turn_le_one _)
      have h3 : 0 < sin (13 / 40) := sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
      have h4 : 0 ≤ cos (π * (2 * t - 1 / 2)) :=
        cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
      refine foldY_pos (mul_pos (by linarith) (cos_pos_of_mem_Ioo ⟨?_, ?_⟩))
      · linarith [(abs_le.1 h2).1]
      · linarith [(abs_le.1 h2).2]

/-! ### The big loop -/

/-- **The points of the big loop of the kinked loop are outer points.** -/
theorem outer_kinkCurve {t : ℝ} (h0 : 1 / 2 ≤ t) (h1 : t ≤ 1) :
    Outer (kinkCurve t 0) (kinkCurve t 1) := by
  have hπ := pi_gt_three
  rcases lt_or_ge t (5 / 8) with h | h
  · rw [kinkCurve_of_abs_sub_lt (abs_lt.2 ⟨by linarith, by linarith⟩)]
    have h2 := sin_pi_rise_nonneg (x := 2 * t - 1) (by linarith) (by linarith)
    refine outer_of_backward (by linarith [(kinkSweepBack_mem (2 * t - 1)).1])
      (kinkSweepBack_le_three_pi (by linarith)) (by linarith) ?_
    by_cases h3 : rise (2 * t - 1) = 0
    · left
      rw [h3, mul_zero, sin_zero, mul_zero]
    · exact Or.inr (kinkSweepBack_le_of_rise_ne_zero (by linarith) h3)
  · rcases lt_or_ge (7 / 8) t with h' | h'
    · have h2 : kinkCurve t = kinkCurve (t - 1) := by
        rw [← kinkCurve_add_one (t - 1), sub_add_cancel]
      rw [h2, kinkCurve_of_abs_lt (abs_lt.2 ⟨by linarith, by linarith⟩)]
      have h3 := sin_pi_rise_nonpos (x := 2 * (t - 1)) (by linarith) (by linarith)
      refine outer_of_forward (by linarith [(kinkSweep_mem (2 * (t - 1))).1])
        (kinkSweep_le_two_pi (by linarith)) (by linarith) ?_
      by_cases h4 : rise (2 * (t - 1)) = 0
      · left
        rw [h4, mul_zero, sin_zero, mul_zero]
      · exact Or.inr (kinkSweep_le_of_rise_ne_zero (by linarith) h4)
    · rw [kinkCurve_of_mem_Ioo_right (by linarith) (by linarith)]
      refine outer_of_vertical (by norm_num) (by norm_num) (abs_turn_le_one _) ?_
      exact cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)

/-! ### The rays from the centre of the small loop -/

/-- **The small loop of the kinked loop lies inside the big loop.**  If a point of the open big
loop lies on the ray from `X₀ = (0, 1/4)` through a point of the open small loop, it is farther
from `X₀`. -/
theorem one_lt_of_kinkCurve_eq :
    ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ t' ∈ Set.Ioo (1 / 2 : ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      kinkCurve t' 0 = ρ * kinkCurve t 0 → kinkCurve t' 1 - 1 / 4 = ρ * (kinkCurve t 1 - 1 / 4) →
      1 < ρ :=
  fun _ ht _ ht' _ hρ hX hY =>
    (inner_kinkCurve ht.1.le ht.2.le).one_lt_of_outer (kinkCurve_one_pos ht.1 ht.2)
      (outer_kinkCurve ht'.1.le ht'.2.le) hρ hX hY

/-- The segments from `X₀ = (0, 1/4)` to the points of the small loop of the kinked loop stay at
distance greater than `1` from the centres of the two holes. -/
theorem one_lt_kinkCurve_of_le :
    ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ l ∈ Set.Icc (0 : ℝ) 1,
      1 < (l * kinkCurve t 0 - 2) ^ 2 + (1 / 4 + l * (kinkCurve t 1 - 1 / 4)) ^ 2 ∧
        1 < (l * kinkCurve t 0 + 2) ^ 2 + (1 / 4 + l * (kinkCurve t 1 - 1 / 4)) ^ 2 :=
  fun _ ht _ hl => (inner_kinkCurve ht.1 ht.2).one_lt hl.1 hl.2

/-- The rays from `X₀ = (0, 1/4)` beyond the points of the big loop of the kinked loop stay at
distance greater than `1` from the centres of the two holes. -/
theorem one_lt_kinkCurve_of_ge :
    ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ l : ℝ, 1 ≤ l →
      1 < (l * kinkCurve t 0 - 2) ^ 2 + (1 / 4 + l * (kinkCurve t 1 - 1 / 4)) ^ 2 ∧
        1 < (l * kinkCurve t 0 + 2) ^ 2 + (1 / 4 + l * (kinkCurve t 1 - 1 / 4)) ^ 2 :=
  fun _ ht _ hl => (outer_kinkCurve ht.1 ht.2).one_lt hl

/-- The kinked loop stays at distance less than `4` from the centre of the disc. -/
theorem kinkCurve_sq_lt (t : ℝ) : kinkCurve t 0 ^ 2 + kinkCurve t 1 ^ 2 < 16 := by
  have h : (!₂[kinkCurve t 0, kinkCurve t 1] : EuclideanSpace ℝ (Fin 2)) ∈
      TopologicalSpace.Opens.interior twicePuncturedDisc := by
    have e : (!₂[kinkCurve t 0, kinkCurve t 1] : EuclideanSpace ℝ (Fin 2)) = kinkCurve t := by
      ext i
      fin_cases i <;> rfl
    rw [e]
    exact kinkCurve_mem_interior t
  exact (sq_lt_of_mk_mem_interior_twicePuncturedDisc h).1

end Skein.TwicePuncturedDisc.Plumbing
