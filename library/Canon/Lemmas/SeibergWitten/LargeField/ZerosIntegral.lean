/-
Integrals of negative powers of a function whose small values are rare.
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Integrals near the zeros of a field

Let `w` be a function such that the set `{w ≤ ε}` has measure at most `C ε²`, or `C ε ^ p` with
`p > 2`, like the length of a field whose zeros lie on curves or are isolated points.  We bound the
integrals of negative powers of `w² + δ²` for small `δ`.

## Main results

* `SeibergWitten.LargeField.integral_inv_sq_add_sq_le`,
  `SeibergWitten.LargeField.integral_rpow_neg_le`: zeros on curves.
* `SeibergWitten.LargeField.integral_inv_sq_add_sq_le_of_rpow`,
  `SeibergWitten.LargeField.integrable_inv_sq_of_rpow`: isolated zeros.
-/

open Filter MeasureTheory Set Topology

noncomputable section

namespace SeibergWitten.LargeField

/-- If the set of points with `w ≤ ε` has measure at most `C ε²`, then the integral of
`1 / (w² + δ²)` grows at most like `- log δ`. -/
theorem integral_inv_sq_add_sq_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {w : X → ℝ} (hw : Measurable w) {C : ℝ}
    (hC : ∀ ε > 0, μ.real {x | w x ≤ ε} ≤ C * ε ^ 2) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ x, (w x ^ 2 + δ ^ 2)⁻¹ ∂μ ≤ μ.real univ - 2 * C * Real.log δ := by
  have hp (x : X) : 0 < w x ^ 2 + δ ^ 2 := by positivity
  have hb (x : X) : (w x ^ 2 + δ ^ 2)⁻¹ ≤ (δ ^ 2)⁻¹ := by
    gcongr
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hm : Measurable fun x => (w x ^ 2 + δ ^ 2)⁻¹ := by fun_prop
  have hi : Integrable (fun x => (w x ^ 2 + δ ^ 2)⁻¹) μ :=
    .of_bound hm.aestronglyMeasurable (δ ^ 2)⁻¹ (.of_forall fun x => by
      rw [Real.norm_of_nonneg (inv_nonneg.2 (hp x).le)]
      exact hb x)
  have hδ2 : 1 ≤ (δ ^ 2)⁻¹ := one_le_inv_iff₀.2 ⟨by positivity, pow_le_one₀ hδ.le hδ1⟩
  have hC0 : 0 ≤ C := by
    have := (measureReal_nonneg (μ := μ)).trans (hC 1 one_pos)
    linarith
  have hanti : Antitone fun t : ℝ => μ.real {x | t ≤ (w x ^ 2 + δ ^ 2)⁻¹} := fun s t hst =>
    measureReal_mono fun x hx => hst.trans hx
  have hloc (a b : ℝ) :
      IntegrableOn (fun t : ℝ => μ.real {x | t ≤ (w x ^ 2 + δ ^ 2)⁻¹}) (Ioc a b) :=
    (hanti.antitoneOn _).integrableOn_isCompact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  rw [hi.integral_eq_integral_Ioc_meas_le (.of_forall fun x => (inv_pos.2 (hp x)).le)
    (.of_forall hb), ← Ioc_union_Ioc_eq_Ioc zero_le_one hδ2,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hloc _ _) (hloc _ _)]
  have h1 : ∫ t in Ioc (0 : ℝ) 1, μ.real {x | t ≤ (w x ^ 2 + δ ^ 2)⁻¹} ≤ μ.real univ := by
    refine (setIntegral_mono_on (hloc _ _) (integrableOn_const (C := μ.real univ) (by simp))
      measurableSet_Ioc fun t _ => measureReal_mono (subset_univ _)).trans_eq ?_
    simp
  have h2 : ∫ t in Ioc (1 : ℝ) (δ ^ 2)⁻¹, μ.real {x | t ≤ (w x ^ 2 + δ ^ 2)⁻¹} ≤
      -(2 * C * Real.log δ) := by
    have hci : IntegrableOn (fun t : ℝ => C * t⁻¹) (Ioc 1 (δ ^ 2)⁻¹) := by
      refine ContinuousOn.integrableOn_Icc (μ := volume) ?_ |>.mono_set Ioc_subset_Icc_self
      exact continuousOn_const.mul (continuousOn_inv₀.mono fun t ht => (one_pos.trans_le ht.1).ne')
    refine (setIntegral_mono_on (hloc _ _) hci measurableSet_Ioc fun t ht => ?_).trans_eq ?_
    · have ht0 : 0 < t := one_pos.trans ht.1
      refine (measureReal_mono fun x (hx : t ≤ _) => ?_).trans ((hC (√t⁻¹) (by positivity)).trans_eq
        (by rw [Real.sq_sqrt (by positivity)]))
      refine Real.le_sqrt_of_sq_le (le_trans (le_add_of_nonneg_right (sq_nonneg δ)) ?_)
      exact (le_inv_comm₀ ht0 (hp x)).1 hx
    · rw [← intervalIntegral.integral_of_le hδ2, intervalIntegral.integral_const_mul,
        integral_inv_of_pos one_pos (by positivity), div_one, Real.log_inv, Real.log_pow]
      push_cast
      ring
  linarith

/-- If the set of points with `w ≤ ε` has measure at most `C ε²`, then the integral of
`(w² + δ²) ^ (-p)` with `p < 1` is bounded uniformly in `δ`. -/
theorem integral_rpow_neg_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {w : X → ℝ} (hw : Measurable w) {C : ℝ}
    (hC : ∀ ε > 0, μ.real {x | w x ≤ ε} ≤ C * ε ^ 2) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {δ : ℝ}
    (hδ : 0 < δ) :
    ∫ x, (w x ^ 2 + δ ^ 2) ^ (-p) ∂μ ≤ μ.real univ + C * (p / (1 - p)) := by
  have hh (x : X) : 0 < w x ^ 2 + δ ^ 2 := by positivity
  set T := max ((δ ^ 2) ^ (-p)) 1
  have hb (x : X) : (w x ^ 2 + δ ^ 2) ^ (-p) ≤ T :=
    (Real.rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
      (by linarith)).trans (le_max_left _ _)
  have hT : 1 ≤ T := le_max_right _ _
  have hm : Measurable fun x => (w x ^ 2 + δ ^ 2) ^ (-p) := by fun_prop
  have hi : Integrable (fun x => (w x ^ 2 + δ ^ 2) ^ (-p)) μ :=
    .of_bound hm.aestronglyMeasurable T (.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hh x).le _)]
      exact hb x)
  have hC0 : 0 ≤ C := by
    have := (measureReal_nonneg (μ := μ)).trans (hC 1 one_pos)
    linarith
  have hanti : Antitone fun t : ℝ => μ.real {x | t ≤ (w x ^ 2 + δ ^ 2) ^ (-p)} := fun s t hst =>
    measureReal_mono fun x hx => hst.trans hx
  have hloc (a b : ℝ) :
      IntegrableOn (fun t : ℝ => μ.real {x | t ≤ (w x ^ 2 + δ ^ 2) ^ (-p)}) (Ioc a b) :=
    (hanti.antitoneOn _).integrableOn_isCompact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  rw [hi.integral_eq_integral_Ioc_meas_le (.of_forall fun x => Real.rpow_nonneg (hh x).le _)
    (.of_forall hb), ← Ioc_union_Ioc_eq_Ioc zero_le_one hT,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hloc _ _) (hloc _ _)]
  refine add_le_add ?_ ?_
  · refine (setIntegral_mono_on (hloc _ _) (integrableOn_const (C := μ.real univ) (by simp))
      measurableSet_Ioc fun t _ => measureReal_mono (subset_univ _)).trans_eq ?_
    simp
  · have hci : IntegrableOn (fun t : ℝ => C * t ^ (-p⁻¹)) (Ioc 1 T) := by
      refine ContinuousOn.integrableOn_Icc (μ := volume) ?_ |>.mono_set Ioc_subset_Icc_self
      exact continuousOn_const.mul (continuousOn_id.rpow_const fun t ht =>
        .inl (one_pos.trans_le (show 1 ≤ t from ht.1)).ne')
    refine (setIntegral_mono_on (hloc _ _) hci measurableSet_Ioc fun t ht => ?_).trans ?_
    · have ht0 : 0 < t := one_pos.trans ht.1
      have h1 : (t ^ (-(p⁻¹ / 2))) ^ 2 = t ^ (-p⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
        congr 1
        push_cast
        ring
      refine (measureReal_mono fun x (hx : t ≤ _) => ?_).trans
        ((hC (t ^ (-(p⁻¹ / 2))) (by positivity)).trans_eq (by rw [h1]))
      refine le_of_pow_le_pow_left₀ (a := w x) two_ne_zero (by positivity) ?_
      rw [h1]
      have h2 := Real.rpow_le_rpow_of_nonpos ht0 hx (neg_nonpos.2 (inv_nonneg.2 hp.le))
      rw [← Real.rpow_mul (hh x).le, neg_mul_neg, mul_inv_cancel₀ hp.ne', Real.rpow_one] at h2
      exact (le_add_of_nonneg_right (sq_nonneg δ)).trans h2
    · have h1 : -p⁻¹ + 1 < 0 := by
        have := (one_lt_inv₀ hp).2 hp1
        linarith
      rw [← intervalIntegral.integral_of_le hT, intervalIntegral.integral_const_mul,
        integral_rpow (.inr ⟨by linarith, by
          rw [uIcc_of_le hT]
          exact fun h => absurd h.1 (by norm_num)⟩), Real.one_rpow]
      refine mul_le_mul_of_nonneg_left ?_ hC0
      have h2 : p / (1 - p) = (0 - 1) / (-p⁻¹ + 1) := by
        have : 1 - p ≠ 0 := by linarith
        have : -1 + p ≠ 0 := by linarith
        field_simp
        ring
      rw [h2]
      exact div_le_div_of_nonpos_of_le h1.le
        (sub_le_sub_right (Real.rpow_nonneg (by linarith) _) 1)

/-- If the set of points with `w ≤ ε` has measure at most `C ε ^ p` with `p > 2`, then the integral
of `1 / (w² + δ²)` is bounded uniformly in `δ`. -/
theorem integral_inv_sq_add_sq_le_of_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {w : X → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {C p : ℝ} (hp : 2 < p)
    (hC : ∀ ε > 0, μ.real {x | w x ≤ ε} ≤ C * ε ^ p) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x, (w x ^ 2 + δ ^ 2)⁻¹ ∂μ ≤ μ.real univ + C * (2 / (p - 2)) := by
  have hp0 : 0 < p := by linarith
  have h2 : p / 2 * (2 / p) = 1 := by field_simp
  have h3 {t : ℝ} (ht : 0 ≤ t) : (t ^ (p / 2)) ^ 2 = (t ^ 2) ^ (p / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht, mul_comm, Real.rpow_mul ht, Real.rpow_natCast]
  have h1 := integral_rpow_neg_le (μ := μ) (w := fun x => w x ^ (p / 2)) (C := C)
    (by fun_prop) (fun ε hε => ?_) (p := 2 / p) (by positivity)
    ((div_lt_one hp0).2 hp) (δ := δ ^ (p / 2)) (by positivity)
  · have h0 (x : X) : 0 < (w x ^ 2) ^ (p / 2) + (δ ^ 2) ^ (p / 2) := by positivity
    simp only [h3 (hw0 _), h3 hδ.le] at h1
    have h4 : 2 / p / (1 - 2 / p) = 2 / (p - 2) := by
      rw [one_sub_div hp0.ne', div_div_div_cancel_right₀ hp0.ne']
    rw [h4] at h1
    refine (integral_mono_of_nonneg (.of_forall fun x => by positivity) ?_
      (.of_forall fun x => ?_)).trans h1
    · refine .of_bound (Measurable.aestronglyMeasurable (by fun_prop))
        (((δ ^ 2) ^ (p / 2)) ^ (-(2 / p))) (.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (h0 x).le _)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (le_add_of_nonneg_left (by positivity)) (neg_nonpos.2 (by positivity))
    · show (w x ^ 2 + δ ^ 2)⁻¹ ≤ ((w x ^ 2) ^ (p / 2) + (δ ^ 2) ^ (p / 2)) ^ (-(2 / p))
      rw [Real.rpow_neg (h0 x).le]
      refine inv_anti₀ (Real.rpow_pos_of_pos (h0 x) _) ?_
      have h5 := Real.rpow_le_rpow (h0 x).le (Real.add_rpow_le_rpow_add (sq_nonneg (w x))
        (sq_nonneg δ) (by linarith : 1 ≤ p / 2)) (by positivity : 0 ≤ 2 / p)
      rwa [← Real.rpow_mul (by positivity), h2, Real.rpow_one] at h5
  · have h4 : (ε ^ (2 / p)) ^ p = ε ^ 2 := by
      rw [← Real.rpow_mul hε.le, div_mul_cancel₀ _ hp0.ne', Real.rpow_two]
    refine (measureReal_mono fun x (hx : w x ^ (p / 2) ≤ ε) => ?_).trans
      ((hC (ε ^ (2 / p)) (by positivity)).trans_eq (by rw [h4]))
    have h5 := Real.rpow_le_rpow (Real.rpow_nonneg (hw0 x) _) hx (by positivity : 0 ≤ 2 / p)
    rwa [← Real.rpow_mul (hw0 x), h2, Real.rpow_one] at h5

/-- If the set of points with `w ≤ ε` has measure at most `C ε ^ p` with `p > 0`, then `w` is
positive almost everywhere. -/
theorem ae_pos_of_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → ℝ} {C p : ℝ} (hp : 0 < p) (hC : ∀ ε > 0, μ.real {x | w x ≤ ε} ≤ C * ε ^ p) :
    ∀ᵐ x ∂μ, 0 < w x := by
  have h1 : Tendsto (fun ε : ℝ => C * ε ^ p) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (continuous_const.mul (Real.continuous_rpow_const hp.le)) 0 0
      (by simp [hp.ne'])).mono_left nhdsWithin_le_nhds
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm (ge_of_tendsto h1 ?_) measureReal_nonneg
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (measureReal_mono fun x hx => (not_lt.1 hx).trans (le_of_lt hε)).trans (hC ε hε)

/-- If the set of points with `w ≤ ε` has measure at most `C ε ^ p` with `p > 2`, then `1 / w²` is
integrable. -/
theorem integrable_inv_sq_of_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {w : X → ℝ} (hw : Measurable w) {C p : ℝ} (hp : 2 < p)
    (hC : ∀ ε > 0, μ.real {x | w x ≤ ε} ≤ C * ε ^ p) : Integrable (fun x => (w x ^ 2)⁻¹) μ := by
  have hm : Measurable fun x => (w x ^ 2)⁻¹ := by fun_prop
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => by positivity),
    lintegral_eq_lintegral_meas_lt μ (.of_forall fun x => by positivity) hm.aemeasurable,
    ← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · exact (lintegral_mono fun t => measure_mono (subset_univ _)).trans_lt (by simp)
  · have h1 : IntegrableOn (fun t : ℝ => C * t ^ (-(p / 2))) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul C
    refine (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_).trans_lt h1.lintegral_lt_top
    have ht0 : 0 < t := one_pos.trans ht
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((measureReal_mono fun x (hx : t < _) => ?_).trans
      ((hC √t⁻¹ (by positivity)).trans_eq ?_))
    · exact Real.le_sqrt_of_sq_le ((lt_inv_comm₀ ht0 (inv_pos.1 (ht0.trans hx))).1 hx).le
    · rw [Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg ht0.le, ← Real.rpow_mul ht0.le,
        neg_mul, one_div_mul_eq_div]

end SeibergWitten.LargeField
