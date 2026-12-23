import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.DilogarithmIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The cross ratio of the hump

Between its two upper critical values the hump has four points at each height `t`. Their cross
ratio is `crossRatio t`, which increases from `0` to `1` on `[1, 5/4]`.
-/

noncomputable section

open Real Set MeasureTheory

namespace Canon.Kontsevich

/-- The cross ratio `a₁₄a₂₃/(a₁₃a₂₄)` of the four points of the hump at height `t ∈ [1, 5/4]`. -/
def crossRatio (t : ℝ) : ℝ := 4 * √(t ^ 2 - 1) / (2 * t - 1 + 2 * √(t ^ 2 - 1))

/-- The derivative of `crossRatio` inside the interval `(1, 5/4)`. -/
def crossRatioDeriv (t : ℝ) : ℝ :=
  4 * (2 - t) / (√(t ^ 2 - 1) * (2 * t - 1 + 2 * √(t ^ 2 - 1)) ^ 2)

lemma crossRatio_denom_pos {t : ℝ} (ht : 1 ≤ t) : 0 < 2 * t - 1 + 2 * √(t ^ 2 - 1) := by
  nlinarith [sqrt_nonneg (t ^ 2 - 1)]

lemma crossRatio_one : crossRatio 1 = 0 := by simp [crossRatio]

lemma crossRatio_top : crossRatio (5 / 4) = 1 := by
  have h : √((5 / 4 : ℝ) ^ 2 - 1) = 3 / 4 := by
    rw [show (5 / 4 : ℝ) ^ 2 - 1 = (3 / 4) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [crossRatio, h]; norm_num

lemma continuousOn_crossRatio : ContinuousOn crossRatio (Ici 1) := by
  unfold crossRatio
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => (crossRatio_denom_pos ht).ne'

lemma hasDerivAt_crossRatio {t : ℝ} (ht : 1 < t) :
    HasDerivAt crossRatio (crossRatioDeriv t) t := by
  have hpos : 0 < t ^ 2 - 1 := by nlinarith
  have hr : HasDerivAt (fun x : ℝ => √(x ^ 2 - 1)) (t / √(t ^ 2 - 1)) t := by
    refine (((hasDerivAt_pow 2 t).sub_const 1).sqrt hpos.ne').congr_deriv ?_
    push_cast; ring
  have hd : HasDerivAt (fun x : ℝ => 2 * x - 1 + 2 * √(x ^ 2 - 1))
      (2 + 2 * (t / √(t ^ 2 - 1))) t := by
    have h : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
    exact h.add (hr.const_mul 2)
  refine ((hr.const_mul 4).div hd (crossRatio_denom_pos ht.le).ne').congr_deriv ?_
  have hsq : √(t ^ 2 - 1) ^ 2 = t ^ 2 - 1 := sq_sqrt hpos.le
  have := sqrt_pos.2 hpos
  have := crossRatio_denom_pos ht.le
  rw [crossRatioDeriv]
  generalize √(t ^ 2 - 1) = r at *
  have hnum : 4 * (t / r) * (2 * t - 1 + 2 * r) - 4 * r * (2 + 2 * (t / r)) =
      4 * (2 - t) / r := by
    field_simp
    linear_combination (-2 : ℝ) * hsq
  rw [hnum, div_div]

lemma crossRatioDeriv_pos {t : ℝ} (ht : t ∈ Ioo 1 (5 / 4 : ℝ)) : 0 < crossRatioDeriv t := by
  have h1 : 0 < 2 - t := by linarith [ht.2]
  have h2 := sqrt_pos.2 (show 0 < t ^ 2 - 1 by nlinarith [ht.1])
  have h3 := crossRatio_denom_pos ht.1.le
  unfold crossRatioDeriv; positivity

/-- The cross ratio increases from `0` to `1` along the band. -/
lemma isRiseFromZeroToOne_crossRatio :
    IsRiseFromZeroToOne 1 (5 / 4) crossRatio crossRatioDeriv where
  lt := by norm_num
  continuousOn := continuousOn_crossRatio.mono fun _ h => h.1
  apply_left := crossRatio_one
  apply_right := crossRatio_top
  hasDerivAt _ ht := hasDerivAt_crossRatio ht.1
  deriv_pos _ ht := crossRatioDeriv_pos ht
  measurable := by unfold crossRatio; fun_prop
  measurable_deriv := by unfold crossRatioDeriv; fun_prop

lemma crossRatio_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 1 (5 / 4 : ℝ)) : crossRatio t ∈ Ioo (0 : ℝ) 1 :=
  isRiseFromZeroToOne_crossRatio.mem_Ioo ht

end Canon.Kontsevich
