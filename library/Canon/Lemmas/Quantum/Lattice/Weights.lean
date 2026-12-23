/-
Weights and filters of stretched exponential decay.
-/
import Canon.Lemmas.Analysis.StretchedExpWeight
import Canon.Lemmas.Analysis.WeightPrimitive
import Canon.Quantum.Lattice.SpectralFlow

/-!
# Weights of the spectral flow

* `Quantum.SpectralFlow.exists_isWeight`: weights of stretched exponential decay exist.
* `Quantum.SpectralFlow.filter_decay`: their primitives are almost everywhere odd functions,
  integrable and decaying alike.
* `Quantum.SpectralFlow.exists_inverting_weight_decay`: odd weights `W` with transform
  `-i / ω` outside the gap and stretched exponential decay exist.
-/

open MeasureTheory Set Real LatticeDynamics

namespace Quantum.SpectralFlow

/-- The two ways of writing the stretched exponential. -/
theorem exp_neg_mul_div_log_sq (η r : ℝ) :
    exp (-η * r / log (exp 1 + r) ^ 2) = exp (-(η * logDampedExponent r)) := by
  rw [logDampedExponent, neg_mul, neg_div, mul_div_assoc]

/-- A stretched exponential with `log (2 + r)` is one with `log (e + r)`. -/
theorem exists_exp_neg_le_of_log_two_add {W : ℝ → ℝ}
    (h : ∃ C > 0, ∃ c > 0, ∀ t, |W t| ≤ C * exp (-c * |t| / log (2 + |t|) ^ 2)) :
    ∃ C > 0, ∃ c > 0, ∀ t, |W t| ≤ C * exp (-(c * logDampedExponent |t|)) := by
  obtain ⟨C, hC, c, hc, h⟩ := h
  refine ⟨C, hC, c, hc, fun t => (h t).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC.le)⟩
  rw [neg_mul, neg_div, neg_le_neg_iff, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (logDampedExponent_le_div_log_two_add (abs_nonneg t)) hc.le

/-- A stretched exponential with `log (e + r)` is one with `log (2 + r)` at a quarter of the
rate. -/
theorem exists_le_exp_log_two_add {W : ℝ → ℝ} {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (h : ∀ t, |W t| ≤ C * exp (-(c * logDampedExponent |t|))) :
    ∃ C > 0, ∃ c > 0, ∀ t, |W t| ≤ C * exp (-c * |t| / log (2 + |t|) ^ 2) := by
  refine ⟨C, hC, c / 4, by positivity,
    fun t => (h t).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC.le)⟩
  set r := |t|
  have hr : 0 ≤ r := abs_nonneg t
  have h2 : 0 < log (2 + r) := log_pos (by linarith)
  have he : 1 ≤ log (exp 1 + r) := one_le_log_exp_one_add hr
  have hle : log (exp 1 + r) ≤ 2 * log (2 + r) := by
    rw [← log_rpow (by linarith), rpow_two]
    exact log_le_log (by positivity) (by nlinarith [exp_one_lt_d9])
  rw [neg_mul, neg_div, neg_le_neg_iff, logDampedExponent,
    show c / 4 * r / log (2 + r) ^ 2 = c * (r / (2 * log (2 + r)) ^ 2) by field_simp; ring]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hr (by positivity)
    (pow_le_pow_left₀ (zero_le_one.trans he) hle 2)) hc.le

/-- Even weights of stretched exponential decay exist at every gap. -/
theorem exists_isWeight {γ : ℝ} (hγ : 0 < γ) :
    ∃ w : ℝ → ℝ, IsWeight γ w ∧ (∀ t, w (-t) = w t) ∧ ∃ K > 0, ∃ η > 0, ∀ t,
      |w t| ≤ K * exp (-η * |t| / log (exp 1 + |t|) ^ 2) := by
  obtain ⟨w, heven, hint, hone, hzero, K, hK, η, hη, hdec⟩ := exists_weight_stretchedExp hγ
  refine ⟨w, ⟨hint, hone, fun ω hω => ?_⟩, heven, K, hK, η, hη, fun t => ?_⟩
  · rw [← hzero (-ω) (by rwa [abs_neg])]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only
    congr 2
    push_cast
    ring
  · rw [exp_neg_mul_div_log_sq]
    exact hdec t

/-- Off the origin the function of an even weight is the odd primitive. -/
theorem filter_eq_sign_mul {w : ℝ → ℝ} (heven : ∀ t, w (-t) = w t) {t : ℝ} (ht : t ≠ 0) :
    filter w t = Real.sign t * ∫ u in Ioi |t|, w u := by
  rcases ht.lt_or_gt with h | h
  · have e : ∫ u in Iic t, w u = ∫ u in Ioi (-t), w u := by
      simpa [heven] using integral_comp_neg_Iic t w
    rw [filter, if_neg h.not_ge, Real.sign_of_neg h, abs_of_neg h, e, neg_one_mul]
  · rw [filter, if_pos h.le, Real.sign_of_pos h, abs_of_pos h, one_mul]

/-- Weights equal almost everywhere have equal generators. -/
theorem generator_congr_ae {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {W W' : ℝ → ℝ} (h : W =ᵐ[volume] W') (H H' : A) : generator W H H' = generator W' H H' :=
  integral_congr_ae (h.mono fun t ht => by simp only [ht])

/-- The function of an even weight of stretched exponential decay is almost everywhere an odd
integrable function, decaying alike at half the rate. -/
theorem filter_decay {γ : ℝ} {w : ℝ → ℝ} (hw : IsWeight γ w) (heven : ∀ t, w (-t) = w t)
    {K η : ℝ} (hη : 0 < η) (hdec : ∀ t, |w t| ≤ K * exp (-η * |t| / log (exp 1 + |t|) ^ 2)) :
    ∃ W : ℝ → ℝ, filter w =ᵐ[volume] W ∧ (∀ t, W (-t) = -W t) ∧ Integrable W ∧
      ∃ C > 0, ∀ t, |W t| ≤ C * exp (-(η / 2 * logDampedExponent |t|)) := by
  have h := weightPrimitive_le_exp hη hw.integrable fun t => exp_neg_mul_div_log_sq η |t| ▸ hdec t
  exact ⟨_, (Measure.ae_ne volume 0).mono fun t ht => filter_eq_sign_mul heven ht,
    weightPrimitive_neg w, h.1, h.2⟩

/-- Odd weights `W` of stretched exponential decay with transform `-i / ω` for `γ ≤ |ω|` exist. -/
theorem exists_inverting_weight_decay {γ : ℝ} (hγ : 0 < γ) :
    ∃ W : ℝ → ℝ, (∀ t, W (-t) = -W t) ∧ Integrable W ∧
      (∀ ω : ℝ, γ ≤ |ω| → ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) = -Complex.I / ω) ∧
      ∃ C > 0, ∃ c > 0, ∀ t, |W t| ≤ C * exp (-c * |t| / log (2 + |t|) ^ 2) := by
  obtain ⟨w, heven, hint, hone, hzero, K, hK, η, hη, hdec⟩ := exists_weight_stretchedExp hγ
  obtain ⟨hWint, C, hC, hWdec⟩ := weightPrimitive_le_exp hη hint hdec
  have hmom := integrable_pow_mul_of_abs_le_exp hη hint.aestronglyMeasurable hdec 1
  simp only [pow_one] at hmom
  refine ⟨fun t => -(Real.sign t * ∫ u in Ioi |t|, w u), fun t => ?_, hWint.neg, fun ω hω => ?_,
    exists_le_exp_log_two_add hC (half_pos hη) fun t => (abs_neg _).trans_le (hWdec t)⟩
  · simp only [neg_neg, weightPrimitive_neg w t]
  · have hω0 : ω ≠ 0 := fun h => by rw [h, abs_zero] at hω; linarith
    rw [neg_div, ← integral_weightPrimitive_mul_exp hint hmom heven hone hω0 (hzero ω hω),
      ← integral_neg]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [Complex.ofReal_neg, neg_mul]
    congr 3
    push_cast
    ring

end Quantum.SpectralFlow
