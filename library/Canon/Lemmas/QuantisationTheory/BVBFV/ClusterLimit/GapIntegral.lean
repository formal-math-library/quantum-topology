/-
Products of gap weights of independent functionals are uniformly integrable in the scale.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.ProductIntegrable
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.GapBound
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The integral of a product of gap weights

The gap weight is antitone, and its integral over a bounded interval is bounded independently of
the scale: next to `h` it is `(r/h) ^ δ / r` below and `(h/r) ^ δ / r` above, both of integral
`1/δ`.  Hence the products at independent functionals have uniformly bounded integrals over a
bounded set.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.gapWeight_anti`: monotonicity.
* `QuantisationTheory.BVBFV.ClusterLimit.exists_setIntegral_prod_gapWeight_le`: the uniform bound.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Function Set
open scoped NNReal

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {δ h : ℝ}

/-- The gap weight below and above the scale. -/
theorem gapWeight_eq (hh : 0 < h) {r : ℝ} (hr : 0 < r) :
    gapWeight δ h r = (if r ≤ h then h ^ (-δ) * r ^ (δ - 1) else h ^ δ * r ^ (-δ - 1)) +
      r ^ (δ - 1) := by
  have h1 : ∀ x y : ℝ, 0 < x → 0 < y → (x / y) ^ δ / r = y ^ (-δ) * (x ^ δ / r) :=
    fun x y hx hy => by
    rw [Real.div_rpow hx.le hy.le, Real.rpow_neg hy.le]; ring
  rw [gapWeight, add_div, Real.rpow_sub_one hr.ne']
  congr 1
  split_ifs with hle
  · rw [min_eq_left ((div_le_div_iff₀ hh hr).2 (mul_le_mul hle hle hr.le hh.le)), h1 r h hr hh]
  · have hle' := (not_le.1 hle).le
    rw [min_eq_right ((div_le_div_iff₀ hr hh).2 (mul_le_mul hle' hle' hh.le hr.le)),
      h1 h r hh hr, Real.rpow_sub_one hr.ne']
    ring

/-- The gap weight is not negative. -/
theorem gapWeight_nonneg (hh : 0 ≤ h) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ gapWeight δ h r :=
  div_nonneg (add_nonneg (Real.rpow_nonneg (le_min (div_nonneg hr hh) (div_nonneg hh hr)) _)
    (Real.rpow_nonneg hr _)) hr

/-- The gap weight is antitone. -/
theorem gapWeight_anti (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hh : 0 < h) {r r' : ℝ} (hr : 0 < r)
    (hle : r ≤ r') : gapWeight δ h r' ≤ gapWeight δ h r := by
  have hr' := hr.trans_le hle
  rw [gapWeight_eq hh hr, gapWeight_eq hh hr']
  have ha : ∀ x y : ℝ, 0 < x → x ≤ y → y ^ (δ - 1) ≤ x ^ (δ - 1) := fun x y hx hxy =>
    Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)
  have hb : ∀ x y : ℝ, 0 < x → x ≤ y → y ^ (-δ - 1) ≤ x ^ (-δ - 1) := fun x y hx hxy =>
    Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)
  refine add_le_add ?_ (ha r r' hr hle)
  split_ifs with h1 h2 h2
  · exact mul_le_mul_of_nonneg_left (ha r r' hr hle) (Real.rpow_nonneg hh.le _)
  · exact absurd (hle.trans h1) h2
  · have hsame : h ^ δ * h ^ (-δ - 1) = h ^ (-δ) * h ^ (δ - 1) := by
      rw [← Real.rpow_add hh, ← Real.rpow_add hh]; ring_nf
    exact ((mul_le_mul_of_nonneg_left (hb h r' hh (not_le.1 h1).le)
      (Real.rpow_nonneg hh.le _)).trans
      hsame.le).trans (mul_le_mul_of_nonneg_left (ha r h hr h2) (Real.rpow_nonneg hh.le _))
  · exact mul_le_mul_of_nonneg_left (hb r r' hr hle) (Real.rpow_nonneg hh.le _)

/-- **The integral of the gap weight over an interval is bounded independently of the scale.** -/
theorem exists_integral_gapWeight_le (hδ0 : 0 < δ) (R : ℝ) :
    ∃ C, ∀ h : ℝ, 0 < h → IntegrableOn (fun x => gapWeight δ h |x|) (Icc (-R) R) ∧
      ∫ x in Icc (-R) R, gapWeight δ h |x| ≤ C := by
  refine ⟨2 * (1 / δ + 1 / δ + |R| ^ δ / δ), fun h hh => ?_⟩
  let F : ℝ → ℝ := (Ioc 0 h).indicator (fun r => h ^ (-δ) * r ^ (δ - 1)) +
    (Ioi h).indicator (fun r => h ^ δ * r ^ (-δ - 1)) + (Ioc 0 |R|).indicator fun r => r ^ (δ - 1)
  have hs : -1 < δ - 1 := by linarith
  have hs' : -δ - 1 < -1 := by linarith
  have hlow : ∀ c : ℝ, 0 ≤ c → IntegrableOn (fun r : ℝ => r ^ (δ - 1)) (Ioc 0 c) ∧
      ∫ r in Ioc 0 c, r ^ (δ - 1) = c ^ δ / δ := fun c hc => by
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hc).1
      (intervalIntegral.intervalIntegrable_rpow' hs), ?_⟩
    rw [← intervalIntegral.integral_of_le hc, integral_rpow (Or.inl hs), sub_add_cancel,
      Real.zero_rpow hδ0.ne', sub_zero]
  have i1 : Integrable ((Ioc 0 h).indicator fun r => h ^ (-δ) * r ^ (δ - 1)) :=
    (integrable_indicator_iff measurableSet_Ioc).2 ((hlow h hh.le).1.const_mul _)
  have i2 : Integrable ((Ioi h).indicator fun r => h ^ δ * r ^ (-δ - 1)) :=
    (integrable_indicator_iff measurableSet_Ioi).2
      ((integrableOn_Ioi_rpow_of_lt hs' hh).const_mul _)
  have i3 : Integrable ((Ioc 0 |R|).indicator fun r : ℝ => r ^ (δ - 1)) :=
    (integrable_indicator_iff measurableSet_Ioc).2 (hlow |R| (abs_nonneg R)).1
  have hFint : Integrable F := (i1.add i2).add i3
  have hF : ∫ r, F r = 1 / δ + 1 / δ + |R| ^ δ / δ := by
    rw [integral_add' (i1.add i2) i3, integral_add' i1 i2, integral_indicator measurableSet_Ioc,
      integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioc,
      integral_const_mul, integral_const_mul, (hlow h hh.le).2, (hlow |R| (abs_nonneg R)).2,
      integral_Ioi_rpow_of_lt hs' hh, sub_add_cancel, ← mul_div_assoc, ← mul_div_assoc,
      mul_neg, neg_div_neg_eq, ← Real.rpow_add hh, ← Real.rpow_add hh, neg_add_cancel,
      add_neg_cancel,
      Real.rpow_zero]
  have hF0 : ∀ r, 0 ≤ F r := fun r => by
    refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> refine indicator_nonneg (fun r hr => ?_) r
    · exact mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg hr.1.le _)
    · exact mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg (hh.trans hr).le _)
    · exact Real.rpow_nonneg hr.1.le _
  have hG : Integrable fun x => F |x| := by
    have h1 : IntegrableOn (fun x => F |x|) (Ioi 0) :=
      hFint.integrableOn.congr_fun (fun x (hx : 0 < x) => by rw [abs_of_pos hx]) measurableSet_Ioi
    have h2 : IntegrableOn (fun x => F |x|) (Iic 0) :=
      hFint.comp_neg.integrableOn.congr_fun (fun x (hx : x ≤ 0) => by rw [abs_of_nonpos hx])
        measurableSet_Iic
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact h2.union h1
  have hle : ∀ x ∈ Icc (-R) R, gapWeight δ h |x| ≤ F |x| := fun x hx => by
    rcases (abs_nonneg x).eq_or_lt with h0 | h0
    · rw [← h0, gapWeight, div_zero]; exact hF0 0
    have hR : |x| ≤ |R| := (abs_le.2 hx).trans (le_abs_self R)
    rw [gapWeight_eq hh h0]
    split_ifs with h1
    · simp [F, h0, h1, hR, not_lt.2 h1]
    · simp [F, h0, h1, hR, not_le.1 h1]
  have hmeas : Measurable fun x : ℝ => gapWeight δ h |x| := by
    unfold gapWeight; fun_prop
  have hnn : ∀ x : ℝ, 0 ≤ gapWeight δ h |x| := fun x => gapWeight_nonneg hh.le (abs_nonneg x)
  have hint : IntegrableOn (fun x => gapWeight δ h |x|) (Icc (-R) R) := by
    refine Integrable.mono' hG.integrableOn hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
    exact hle x hx
  refine ⟨hint, ?_⟩
  calc ∫ x in Icc (-R) R, gapWeight δ h |x|
      ≤ ∫ x in Icc (-R) R, F |x| := setIntegral_mono_on hint hG.integrableOn measurableSet_Icc hle
    _ ≤ ∫ x, F |x| := setIntegral_le_integral hG (Filter.Eventually.of_forall fun x => hF0 _)
    _ = 2 * ∫ r in Ioi 0, F r := integral_comp_abs
    _ ≤ _ := by
        rw [← hF]
        exact mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hFint (Filter.Eventually.of_forall hF0)) zero_le_two

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι]

/-- **The products of gap weights at independent functionals have integrals over a bounded set
which are bounded independently of the scale.** -/
theorem exists_setIntegral_prod_gapWeight_le (f : ι → V →ₗ[ℝ] ℝ)
    (hf : Bijective (LinearMap.pi f)) (hδ0 : 0 < δ) {S : Set V} (hS : Bornology.IsBounded S) :
    ∃ C, ∀ h : ℝ, 0 < h → IntegrableOn (fun v => ∏ i, gapWeight δ h |f i v|) S μ ∧
      ∫ v in S, ∏ i, gapWeight δ h |f i v| ∂μ ≤ C := by
  classical
  let L : V ≃L[ℝ] (ι → ℝ) := (LinearEquiv.ofBijective (LinearMap.pi f) hf).toContinuousLinearEquiv
  obtain ⟨R, hR⟩ := (L.lipschitz.isBounded_image hS).subset_closedBall 0
  let box : Set (ι → ℝ) := univ.pi fun _ => Icc (-R) R
  have hbox : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hsub : S ⊆ L ⁻¹' box := by
    intro v hv i _
    have h1 : ‖L v‖ ≤ R := by simpa using hR ⟨v, hv, rfl⟩
    exact abs_le.1 (((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (L v) i)).trans h1)
  have : (μ.map L).IsAddHaarMeasure := L.isAddHaarMeasure_map μ
  obtain ⟨C, hC⟩ := exists_integral_gapWeight_le hδ0 R
  set k : ℝ≥0 := Measure.addHaarScalarFactor (μ.map L) volume
  refine ⟨k * C ^ Fintype.card ι, fun h hh => ?_⟩
  obtain ⟨hi, hle⟩ := hC h hh
  let g : (ι → ℝ) → ℝ := fun w => ∏ i, gapWeight δ h |w i|
  have hvol : IntegrableOn g box volume := by
    rw [IntegrableOn, volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod fun _ => hi
  have hμ : μ.map L = k • volume := Measure.isAddLeftInvariant_eq_smul _ _
  have hmap : IntegrableOn g box (μ.map L) := by
    rw [hμ, IntegrableOn, Measure.restrict_smul]
    exact hvol.smul_measure_nnreal
  have hemb : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have hon : IntegrableOn (fun v => ∏ i, gapWeight δ h |f i v|) (L ⁻¹' box) μ :=
    (hemb.integrableOn_map_iff.1 hmap).congr_fun (fun v _ => rfl) (hemb.measurable hbox)
  have hnn : ∀ v, 0 ≤ ∏ i, gapWeight δ h |f i v| := fun v =>
    Finset.prod_nonneg fun i _ => gapWeight_nonneg hh.le (abs_nonneg _)
  refine ⟨hon.mono_set hsub, ?_⟩
  calc ∫ v in S, ∏ i, gapWeight δ h |f i v| ∂μ
      ≤ ∫ v in L ⁻¹' box, g (L v) ∂μ := setIntegral_mono_set hon
        (Filter.Eventually.of_forall hnn) hsub.eventuallyLE
    _ = ∫ w in box, g w ∂(μ.map L) := (hemb.setIntegral_map g box).symm
    _ = k * (∫ x in Icc (-R) R, gapWeight δ h |x|) ^ Fintype.card ι := by
        rw [hμ, Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
          volume_pi, Measure.restrict_pi_pi]
        exact congrArg _ (integral_fintype_prod_eq_pow fun x : ℝ => gapWeight δ h |x|)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (setIntegral_nonneg measurableSet_Icc fun x _ => gapWeight_nonneg hh.le (abs_nonneg x))
          hle _) k.coe_nonneg

end QuantisationTheory.BVBFV.ClusterLimit

end
