import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The dilogarithm as an iterated integral

Along any function `w` that increases from `0` to `1` the iterated integral of `d log w` at the
upper and `d log (1 - w)` at the lower parameter is `∫₀¹ log (1 - x) / x = -π²/6`.

## Main statements

* `Canon.IsRiseFromZeroToOne.integral_dilogDensity`.
-/

noncomputable section

open Real Set MeasureTheory

namespace Canon

/-- `∫₀¹ log (1 - x) / x = -π²/6`. -/
lemma integral_log_one_sub_div :
    IntegrableOn (fun x : ℝ => log (1 - x) / x) (Ioo 0 1) ∧
    ∫ x in Ioo (0 : ℝ) 1, log (1 - x) / x = -(π ^ 2 / 6) := by
  have hF : ∀ k : ℕ, IntegrableOn (fun x : ℝ => x ^ k / (k + 1)) (Ioo 0 1) := fun k =>
    ((continuous_pow k).div_const _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint : ∀ k : ℕ, ∫ x in Ioo (0 : ℝ) 1, x ^ k / (k + 1) = 1 / ((k : ℝ) + 1) ^ 2 := fun k => by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_div, integral_pow]
    simp; field_simp
  have hz : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    simpa using (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  have hnorm : ∀ k : ℕ, ∫ x in Ioo (0 : ℝ) 1, ‖x ^ k / ((k : ℝ) + 1)‖ =
      1 / ((k : ℝ) + 1) ^ 2 := fun k => by
    rw [← hint k]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => norm_of_nonneg ?_
    have := hx.1.le
    positivity
  have hsum : ∀ x ∈ Ioo (0 : ℝ) 1, HasSum (fun k : ℕ => x ^ k / (k + 1)) (-(log (1 - x) / x)) := by
    intro x hx
    have h := (hasSum_pow_div_log_of_abs_lt_one
      (by rw [abs_of_pos hx.1]; exact hx.2)).div_const x
    rw [← neg_div]
    refine h.congr_fun fun k => ?_
    have := hx.1.ne'
    field_simp
    ring
  have hval : ∫ x in Ioo (0 : ℝ) 1, -(log (1 - x) / x) = π ^ 2 / 6 := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun x hx => ((hsum x hx).tsum_eq).symm,
      ← integral_tsum_of_summable_integral_norm hF (hz.summable.congr fun k => (hnorm k).symm)]
    simp only [hint]
    exact hz.tsum_eq
  have hi : IntegrableOn (fun x : ℝ => -(log (1 - x) / x)) (Ioo 0 1) :=
    not_not.1 fun h => by
      rw [IntegrableOn] at h
      rw [integral_undef h] at hval
      nlinarith [pi_pos]
  refine ⟨hi.neg.congr_fun (fun x _ => by simp) measurableSet_Ioo, ?_⟩
  rw [integral_neg] at hval
  linarith

/-- The product of the derivatives of `log w` at the upper and of `log (1 - w)` at the lower of
two parameters in the interval from `a` to `b`, extended by zero. -/
def dilogDensity (a b : ℝ) (w w' : ℝ → ℝ) : ℝ × ℝ → ℝ :=
  {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo a p.1}.indicator fun p =>
    -(w' p.1 / w p.1) * (w' p.2 / (1 - w p.2))

/-- A function that increases from `0` to `1` between `a` and `b`, with its derivative. -/
structure IsRiseFromZeroToOne (a b : ℝ) (w w' : ℝ → ℝ) : Prop where
  lt : a < b
  continuousOn : ContinuousOn w (Icc a b)
  apply_left : w a = 0
  apply_right : w b = 1
  hasDerivAt : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t
  deriv_pos : ∀ t ∈ Ioo a b, 0 < w' t
  measurable : Measurable w
  measurable_deriv : Measurable w'

namespace IsRiseFromZeroToOne

variable {a b : ℝ} {w w' : ℝ → ℝ} (h : IsRiseFromZeroToOne a b w w')
include h

lemma strictMonoOn : StrictMonoOn w (Icc a b) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) h.continuousOn
    (fun t ht => (h.hasDerivAt t (interior_Icc (α := ℝ) ▸ ht)).hasDerivWithinAt)
    fun t ht => h.deriv_pos t (interior_Icc (α := ℝ) ▸ ht)

lemma mem_Ioo {t : ℝ} (ht : t ∈ Ioo a b) : w t ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · rw [← h.apply_left]
    exact h.strictMonoOn (left_mem_Icc.2 h.lt.le) (Ioo_subset_Icc_self ht) ht.1
  · rw [← h.apply_right]
    exact h.strictMonoOn (Ioo_subset_Icc_self ht) (right_mem_Icc.2 h.lt.le) ht.2

lemma image_Ioo : w '' Ioo a b = Ioo 0 1 := by
  refine subset_antisymm (image_subset_iff.2 fun t ht => h.mem_Ioo ht) ?_
  have := intermediate_value_Ioo h.lt.le h.continuousOn
  rwa [h.apply_left, h.apply_right] at this

/-- `∫ d log (1 - w)` from `a` to `t`. -/
lemma integral_deriv_log_one_sub {t : ℝ} (ht : t ∈ Ioo a b) :
    IntegrableOn (fun s => -w' s / (1 - w s)) (Ioo a t) ∧
    ∫ s in Ioo a t, -w' s / (1 - w s) = log (1 - w t) := by
  have hv : ∀ s ∈ Icc a t, 0 < 1 - w s := fun s hs => by
    have := h.strictMonoOn (show s ∈ Icc a b from ⟨hs.1, hs.2.trans ht.2.le⟩)
      (right_mem_Icc.2 h.lt.le) (hs.2.trans_lt ht.2)
    rw [h.apply_right] at this; linarith
  have hc : ContinuousOn (fun s => log (1 - w s)) (Icc a t) :=
    (continuousOn_const.sub (h.continuousOn.mono (Icc_subset_Icc_right ht.2.le))).log
      fun s hs => (hv s hs).ne'
  have hmem : ∀ s ∈ Ioo a t, s ∈ Ioo a b := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hd : ∀ s ∈ Ioo a t, HasDerivAt (fun x => log (1 - w x))
      (-w' s / (1 - w s)) s := fun s hs =>
    ((h.hasDerivAt s (hmem s hs)).const_sub 1).log (hv s (Ioo_subset_Icc_self hs)).ne'
  have hn : IntegrableOn (fun s => -w' s / (1 - w s)) (Ioc a t) := by
    have := intervalIntegral.integrableOn_deriv_of_nonneg (g := fun x => -log (1 - w x))
      (g' := fun s => -(-w' s / (1 - w s))) hc.neg
      (fun s hs => (hd s hs).neg) fun s hs => by
        rw [neg_div, neg_neg]
        exact (div_pos (h.deriv_pos s (hmem s hs)) (hv s (Ioo_subset_Icc_self hs))).le
    have h2 := this.neg
    simp only [Pi.neg_def, neg_neg] at h2
    exact h2
  refine ⟨hn.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hc hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2 hn)]
  simp [h.apply_left]

/-- `∫ log (1 - w) d log w` from `a` to `b`. -/
lemma integral_log_one_sub_mul :
    IntegrableOn (fun t => w' t / w t * log (1 - w t)) (Ioo a b) ∧
    ∫ t in Ioo a b, w' t / w t * log (1 - w t) = -(π ^ 2 / 6) := by
  have hinj : InjOn w (Ioo a b) := (h.strictMonoOn.mono Ioo_subset_Icc_self).injOn
  have hd : ∀ x ∈ Ioo a b, HasDerivWithinAt w (w' x) (Ioo a b) x :=
    fun x hx => (h.hasDerivAt x hx).hasDerivWithinAt
  obtain ⟨hi, hval⟩ := integral_log_one_sub_div
  have he : ∀ t ∈ Ioo a b,
      |w' t| • (log (1 - w t) / w t) = w' t / w t * log (1 - w t) := fun t ht => by
    rw [abs_of_pos (h.deriv_pos t ht), smul_eq_mul]; ring
  rw [← h.image_Ioo] at hi hval
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hinj] at hi
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj,
    setIntegral_congr_fun measurableSet_Ioo he] at hval
  exact ⟨hi.congr_fun he measurableSet_Ioo, hval⟩

lemma dilogDensity_slice {x : ℝ} (hx : x ∈ Ioo a b) :
    Integrable (fun y => dilogDensity a b w w' (x, y)) ∧
    (∫ y, dilogDensity a b w w' (x, y)) = w' x / w x * log (1 - w x) := by
  obtain ⟨hi, hv⟩ := h.integral_deriv_log_one_sub hx
  have he : (fun y => dilogDensity a b w w' (x, y)) = (Ioo a x).indicator fun y =>
      w' x / w x * (-w' y / (1 - w y)) := by
    funext y
    by_cases hy : y ∈ Ioo a x
    · rw [indicator_of_mem hy, dilogDensity, indicator_of_mem]
      · ring
      · exact ⟨hx, hy⟩
    · rw [indicator_of_notMem hy, dilogDensity, indicator_of_notMem]
      exact fun h' => hy h'.2
  rw [he, integrable_indicator_iff measurableSet_Ioo, integral_indicator measurableSet_Ioo,
    integral_const_mul, hv]
  exact ⟨hi.const_mul _, rfl⟩

lemma dilogDensity_nonpos (p : ℝ × ℝ) : dilogDensity a b w w' p ≤ 0 := by
  refine indicator_apply_le' (fun hp => ?_) fun _ => le_rfl
  obtain ⟨hx, hy⟩ := hp
  have hy' : p.2 ∈ Ioo a b := ⟨hy.1, hy.2.trans hx.2⟩
  refine mul_nonpos_of_nonpos_of_nonneg ?_ ?_
  · linarith [div_pos (h.deriv_pos _ hx) (h.mem_Ioo hx).1]
  · exact (div_pos (h.deriv_pos _ hy') (by linarith [(h.mem_Ioo hy').2])).le

lemma measurable_dilogDensity : Measurable (dilogDensity a b w w') := by
  have hw := h.measurable
  have hw' := h.measurable_deriv
  refine Measurable.indicator (by fun_prop) ?_
  simp only [Set.mem_Ioo, Set.ofPred_and]
  refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) (MeasurableSet.inter ?_ ?_) <;>
    apply measurableSet_lt <;> fun_prop

/-- The iterated integral of `d log w` and `d log (1 - w)` is `-π²/6`. -/
lemma integral_dilogDensity :
    Integrable (dilogDensity a b w w') ∧ ∫ p, dilogDensity a b w w' p = -(π ^ 2 / 6) := by
  obtain ⟨hi, hv⟩ := h.integral_log_one_sub_mul
  have hout : ∀ x ∉ Ioo a b, ∀ y, dilogDensity a b w w' (x, y) = 0 := fun x hx y =>
    indicator_of_notMem (fun h' => hx h'.1) _
  have hslice : ∀ x, (∫ y, dilogDensity a b w w' (x, y)) = (Ioo a b).indicator
      (fun x => w' x / w x * log (1 - w x)) x := fun x => by
    by_cases hx : x ∈ Ioo a b
    · rw [indicator_of_mem hx]; exact (h.dilogDensity_slice hx).2
    · rw [indicator_of_notMem hx]; simp [hout x hx]
  have hint : Integrable (dilogDensity a b w w') := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      integrable_prod_iff h.measurable_dilogDensity.aestronglyMeasurable]
    refine ⟨.of_forall fun x => ?_, ?_⟩
    · by_cases hx : x ∈ Ioo a b
      · exact (h.dilogDensity_slice hx).1
      · simp [hout x hx]
    · simp only [norm_eq_abs, abs_of_nonpos (h.dilogDensity_nonpos _), integral_neg, hslice]
      exact ((integrable_indicator_iff measurableSet_Ioo).2 hi).neg
  refine ⟨hint, ?_⟩
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integral_prod _ hint]
  simp only [hslice]
  rw [integral_indicator measurableSet_Ioo, hv]

end IsRiseFromZeroToOne

end Canon
