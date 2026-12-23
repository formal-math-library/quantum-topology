import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.ConeLift
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# The mass of the exponential weights

The weight `exp (-s d(x₀, p))` about `x₀ = (0, 1)` has finite mass for `2 < s`, and the mass grows
without bound as `s` comes down to two.

## Main results

* `Canon.UpperHalfSpace3.radialMass_lt_top`
* `Canon.UpperHalfSpace3.tendsto_radialMass`
-/

noncomputable section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

namespace Canon.UpperHalfSpace3

/-- The distance from `(0, 1)`, through its hyperbolic cosine. -/
theorem cosh_dist_default (p : UpperHalfSpace3) :
    cosh (dist default p) = (Complex.normSq p.base + p.height ^ 2 + 1) / (2 * p.height) := by
  rw [← formInner_lorentzPoint]
  simp [formInner, lorentzPoint_eq, default_eq, axisPoint]
  field_simp
  ring

/-- The weight at exponent `s`. -/
def radialWeight (s : ℝ) (p : UpperHalfSpace3) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (-s * dist default p))

/-- The mass of the weight at exponent `s`. -/
def radialMass (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ p, radialWeight s p ∂hyperbolicMeasure

/-- The weight is continuous. -/
theorem continuous_radialWeight (s : ℝ) : Continuous (radialWeight s) := by
  unfold radialWeight
  exact ENNReal.continuous_ofReal.comp (by fun_prop)

/-- The weight is at most a power of the reciprocal of the hyperbolic cosine. -/
theorem exp_neg_dist_le {s : ℝ} (hs : 0 ≤ s) (p : UpperHalfSpace3) :
    exp (-s * dist default p) ≤ (cosh (dist default p)) ^ (-s) := by
  rw [neg_mul, exp_neg, rpow_neg (cosh_pos _).le, mul_comm, exp_mul]
  gcongr
  rw [cosh_eq]
  linarith [exp_le_exp.2 (show -dist default p ≤ dist default p by
    linarith [dist_nonneg (x := default) (y := p)])]

/-- The weight is at least a power of the reciprocal of twice the hyperbolic cosine. -/
theorem le_exp_neg_dist {s : ℝ} (hs : 0 ≤ s) (p : UpperHalfSpace3) :
    (2 * cosh (dist default p)) ^ (-s) ≤ exp (-s * dist default p) := by
  rw [neg_mul, exp_neg, rpow_neg (by positivity), mul_comm s, exp_mul]
  gcongr
  rw [cosh_eq]
  linarith [exp_pos (-dist default p)]

/-- An integral over the half-space against a function of the three coordinates. -/
theorem lintegral_coords {f : ℝ × (Fin 2 → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p : UpperHalfSpace3, f (p.height, ![p.base.re, p.base.im]) ∂hyperbolicMeasure =
      ∫⁻ x in Ioi 0 ×ˢ univ, f x * ENNReal.ofReal (x.1 ^ 3)⁻¹ := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  set q : EuclideanSpace ℝ (Fin 3) → ℝ × (Fin 2 → ℝ) := fun v => e (WithLp.ofLp v) with hq
  have hmp : MeasurePreserving q volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp
      (PiLp.volume_preserving_ofLp _)
  have hp : ∀ p : UpperHalfSpace3, q p.toEuclidean = (p.height, ![p.base.re, p.base.im]) := by
    intro p
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;>
      simp [hq, e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, toEuclidean,
        Fin.removeNth, Fin.succAbove]
  have hpre : q ⁻¹' (Ioi 0 ×ˢ univ) = range toEuclidean := by
    rw [range_toEuclidean]
    ext v
    simp [hq, e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  have hh : Measurable fun p : UpperHalfSpace3 => ENNReal.ofReal (p.height ^ 3)⁻¹ :=
    ((continuous_height.measurable.pow_const 3).inv).ennreal_ofReal
  rw [hyperbolicMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hh
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  set g : ℝ × (Fin 2 → ℝ) → ℝ≥0∞ := fun x => f x * ENNReal.ofReal (x.1 ^ 3)⁻¹ with hg
  rw [← hmp.setLIntegral_comp_preimage (measurableSet_Ioi.prod MeasurableSet.univ)
    (f := g) (by fun_prop), hpre,
    ← measurableEmbedding_toEuclidean.map_comap,
    measurableEmbedding_toEuclidean.lintegral_map]
  exact lintegral_congr fun p => by simp [hp, hg, mul_comm]

/-- The mass is finite above two. -/
theorem radialMass_lt_top {s : ℝ} (hs : 2 < s) : radialMass s < ∞ := by
  set A : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (2 ^ s * (if t ≤ 1 then t ^ (s - 3) else t ^ (-3 : ℝ))) with hA
  set B : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(s / 2) / 2)) with hB
  have hAm : Measurable A := ((Measurable.ite measurableSet_Iic (by fun_prop)
    (by fun_prop)).const_mul _).ennreal_ofReal
  have hbound : ∀ p : UpperHalfSpace3, radialWeight s p ≤
      (A p.height * ENNReal.ofReal (p.height ^ 3)) * (B p.base.re * B p.base.im) := fun p => by
    have ht := p.height_pos
    simp only [hA, hB, radialWeight]
    rw [← ENNReal.ofReal_mul (by split_ifs <;> positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by split_ifs <;> positivity)]
    refine ENNReal.ofReal_le_ofReal ((exp_neg_dist_le (by linarith) p).trans ?_)
    rw [cosh_dist_default, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs, Complex.normSq_apply]
    set x := p.base.re
    set y := p.base.im
    set t := p.height
    have h1 : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have h2 : (0 : ℝ) < 1 + y ^ 2 := by positivity
    have h3 : (0 : ℝ) < 1 + t ^ 2 := by positivity
    set m := x * x + y * y + t ^ 2 + 1
    have hm : 0 < m := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, sq_nonneg t]
    -- the square of the denominator dominates the product of the three factors
    have hkey : (1 + t ^ 2) * ((1 + x ^ 2) * (1 + y ^ 2)) ^ (1 / 2 : ℝ) ≤ m ^ 2 := by
      calc (1 + t ^ 2) * ((1 + x ^ 2) * (1 + y ^ 2)) ^ (1 / 2 : ℝ)
          ≤ (1 + t ^ 2) * (m ^ 2) ^ (1 / 2 : ℝ) := by
            gcongr
            nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg t]
        _ = (1 + t ^ 2) * m := by rw [← sqrt_eq_rpow, sqrt_sq hm.le]
        _ ≤ m ^ 2 := by
          rw [sq m]
          exact mul_le_mul_of_nonneg_right (by nlinarith [mul_self_nonneg x, mul_self_nonneg y])
            hm.le
    have hrhs : ((1 + x ^ 2) ^ (-(s / 2) / 2) * (1 + y ^ 2) ^ (-(s / 2) / 2)) =
        (((1 + x ^ 2) * (1 + y ^ 2)) ^ (1 / 2 : ℝ)) ^ (-(s / 2)) := by
      rw [← mul_rpow h1.le h2.le, ← rpow_mul (by positivity)]
      ring_nf
    rw [hrhs, div_rpow hm.le (by positivity), div_eq_mul_inv, ← rpow_neg (by positivity), neg_neg,
      mul_rpow two_pos.le ht.le]
    calc m ^ (-s) * (2 ^ s * t ^ s)
        = 2 ^ s * t ^ s * (m ^ 2) ^ (-(s / 2)) := by
          rw [← rpow_natCast m 2, ← rpow_mul hm.le]; push_cast; ring_nf
      _ ≤ 2 ^ s * t ^ s *
            ((1 + t ^ 2) * ((1 + x ^ 2) * (1 + y ^ 2)) ^ (1 / 2 : ℝ)) ^ (-(s / 2)) := by
          gcongr 2 ^ s * t ^ s * ?_
          exact rpow_le_rpow_of_nonpos (by positivity) hkey (by linarith)
      _ = 2 ^ s * (t ^ s * (1 + t ^ 2) ^ (-(s / 2))) *
            (((1 + x ^ 2) * (1 + y ^ 2)) ^ (1 / 2 : ℝ)) ^ (-(s / 2)) := by
          rw [mul_rpow h3.le (by positivity)]; ring
      _ ≤ _ := by
          gcongr ?_ * _
          rw [mul_assoc]
          gcongr 2 ^ s * ?_
          rw [← rpow_natCast t 3]
          split_ifs
          · rw [← rpow_add ht]
            norm_num
            exact mul_le_of_le_one_right (by positivity)
              (rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith))
          · rw [← rpow_add ht]
            norm_num
            rw [← le_div_iff₀' (by positivity), one_div, ← rpow_neg ht.le,
              show -s = 2 * -(s / 2) by ring, rpow_mul ht.le]
            exact rpow_le_rpow_of_nonpos (by positivity) (by norm_num) (by linarith)
  have hA' : ∫⁻ t in Ioi 0, A t < ∞ := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl), ENNReal.add_lt_top]
    constructor
    · rw [setLIntegral_congr_fun measurableSet_Ioc fun t (ht : t ∈ Ioc 0 1) =>
        show A t = ENNReal.ofReal (2 ^ s * t ^ (s - 3)) by simp [hA, ht.2]]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
        |>.lintegral_lt_top
    · rw [setLIntegral_congr_fun measurableSet_Ioi fun t (ht : t ∈ Ioi 1) =>
        show A t = ENNReal.ofReal (2 ^ s * t ^ (-3 : ℝ)) by simp [hA, (mem_Ioi.1 ht).not_ge]]
      exact ((integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _).lintegral_lt_top
  have hB' : ∫⁻ x, B x < ∞ :=
    (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (by simp; linarith))
      |>.lintegral_lt_top
  calc radialMass s ≤ ∫⁻ p : UpperHalfSpace3, (fun x : ℝ × (Fin 2 → ℝ) =>
          (A x.1 * ENNReal.ofReal (x.1 ^ 3)) * (B (x.2 0) * B (x.2 1)))
          (p.height, ![p.base.re, p.base.im]) ∂hyperbolicMeasure :=
        lintegral_mono fun p => by simpa using hbound p
    _ = ∫⁻ x in Ioi (0 : ℝ) ×ˢ (univ : Set (Fin 2 → ℝ)), A x.1 * (B (x.2 0) * B (x.2 1)) := by
        refine (lintegral_coords (f := fun x : ℝ × (Fin 2 → ℝ) =>
          A x.1 * ENNReal.ofReal (x.1 ^ 3) * (B (x.2 0) * B (x.2 1))) (by fun_prop)).trans ?_
        refine setLIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun x hx => ?_
        have hx : 0 < x.1 := hx.1
        rw [mul_assoc, mul_comm (B _ * B _), ← mul_assoc,
          mul_assoc (A x.1), ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
          ENNReal.ofReal_one, mul_one]
    _ = (∫⁻ t in Ioi 0, A t) * ((∫⁻ x, B x) * ∫⁻ x, B x) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
          lintegral_prod_mul hAm.aemeasurable (g := fun v : Fin 2 → ℝ => B (v 0) * B (v 1))
            (by fun_prop),
          ← lintegral_prod_mul (μ := volume) (ν := volume) (f := B) (g := B) (by fun_prop)
            (by fun_prop)]
        congr 1
        exact (volume_preserving_finTwoArrow ℝ).lintegral_comp_emb
          MeasurableEquiv.finTwoArrow.measurableEmbedding fun x => B x.1 * B x.2
    _ < ∞ := by
        exact ENNReal.mul_lt_top hA' (ENNReal.mul_lt_top hB' hB')

/-- The mass at exponent two is infinite. -/
theorem radialMass_two : radialMass 2 = ∞ := by
  set A : ℝ → ℝ≥0∞ := (Ioc 0 1).indicator fun t => ENNReal.ofReal (t ^ 2 / 16) with hA
  set B : (Fin 2 → ℝ) → ℝ≥0∞ := (Icc 0 1).indicator 1 with hB
  have hbound : ∀ p : UpperHalfSpace3,
      A p.height * B ![p.base.re, p.base.im] ≤ radialWeight 2 p := fun p => by
    by_cases h : p.height ∈ Ioc 0 1 ∧ ![p.base.re, p.base.im] ∈ Icc (0 : Fin 2 → ℝ) 1
    · obtain ⟨ht, hv⟩ := h
      simp only [hA, hB, indicator_of_mem ht, indicator_of_mem hv, Pi.one_apply, mul_one,
        radialWeight]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_exp_neg_dist zero_le_two p))
      simp [Pi.le_def, Fin.forall_fin_two] at hv
      have hd : 0 < cosh (dist default p) := cosh_pos _
      have hm0 : 0 < p.base.re * p.base.re + p.base.im * p.base.im + p.height ^ 2 + 1 := by
        nlinarith [mul_self_nonneg p.base.re, mul_self_nonneg p.base.im, sq_nonneg p.height]
      rw [rpow_neg (by positivity), cosh_dist_default, Complex.normSq_apply,
        rpow_two, ← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero, div_pow, inv_div]
      have hm : p.base.re * p.base.re + p.base.im * p.base.im + p.height ^ 2 + 1 ≤ 4 := by
        nlinarith [ht.1, ht.2]
      gcongr
      calc (p.base.re * p.base.re + p.base.im * p.base.im + p.height ^ 2 + 1) ^ 2 ≤ 4 ^ 2 := by
              gcongr
        _ = 16 := by norm_num
    · rcases not_and_or.1 h with h | h <;> simp [hA, hB, indicator_of_notMem h]
  refine top_le_iff.1 (le_trans ?_ (lintegral_mono hbound))
  have hAm : Measurable A := (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (t ^ 2 / 16))
    |>.indicator measurableSet_Ioc
  have hBm : Measurable B := measurable_one.indicator measurableSet_Icc
  rw [lintegral_coords (f := fun x => A x.1 * B x.2)
    ((hAm.comp measurable_fst).mul (hBm.comp measurable_snd))]
  simp only [mul_right_comm (A _) (B _)]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod_mul (f := fun t : ℝ => A t * ENNReal.ofReal (t ^ 3)⁻¹) (by fun_prop)
      hBm.aemeasurable, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc_pi]
  have hA' : ∫⁻ t in Ioi 0, A t * ENNReal.ofReal (t ^ 3)⁻¹ = ∞ := by
    refine top_le_iff.1 (le_trans (le_of_eq ?_) (lintegral_mono_set Ioc_subset_Ioi_self
      (s := Ioc 0 1)))
    rw [setLIntegral_congr_fun measurableSet_Ioc fun t (ht : t ∈ Ioc 0 1) =>
      show A t * ENNReal.ofReal (t ^ 3)⁻¹ = ENNReal.ofReal (t⁻¹ / 16) by
        rw [hA, indicator_of_mem ht, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have := ht.1.ne'
        field_simp]
    by_contra h
    have hint : IntegrableOn (fun t : ℝ => t⁻¹ / 16) (Ioc 0 1) :=
      ⟨(measurable_inv.div_const _).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioc).2
          (.of_forall fun t ht => by have := ht.1; positivity))).2
            (lt_top_iff_ne_top.2 (Ne.symm h))⟩
    have := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hint).mul_const 16
    simp [intervalIntegrable_inv_iff, uIcc_of_le] at this
  rw [hA']
  simp

/-- The mass grows without bound towards two. -/
theorem tendsto_radialMass :
    Tendsto (fun n : ℕ => radialMass (2 + 1 / (n + 1))) atTop (𝓝 ⊤) := by
  have h : ∀ p, Tendsto (fun n : ℕ => radialWeight (2 + 1 / (n + 1)) p) atTop
      (𝓝 (radialWeight 2 p)) := fun p => by
    have hc : Continuous fun s : ℝ => radialWeight s p :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have : Tendsto (fun n : ℕ => (2 : ℝ) + 1 / (n + 1)) atTop (𝓝 2) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (2 : ℝ)
    exact (hc.tendsto 2).comp this
  refine tendsto_of_le_liminf_of_limsup_le ?_ le_top
  rw [← radialMass_two]
  refine le_trans ?_ (lintegral_liminf_le fun n => (continuous_radialWeight _).measurable)
  exact lintegral_mono fun p => (h p).liminf_eq.ge

/-- Against the fourth power of the reciprocal of the hyperbolic cosine the masses stay bounded:
the weights put little mass near the centre. -/
theorem lintegral_inv_cosh_sq_le {s : ℝ} (hs : 2 ≤ s) :
    ∫⁻ p, ENNReal.ofReal (cosh (dist default p) ^ 2)⁻¹ * radialWeight s p ∂hyperbolicMeasure ≤
      4 * radialMass 4 := by
  rw [radialMass, ← lintegral_const_mul _ (continuous_radialWeight 4).measurable]
  refine lintegral_mono fun p => ?_
  rw [radialWeight, radialWeight, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  set d := dist default p
  have hd : 0 ≤ d := dist_nonneg
  calc (cosh d ^ 2)⁻¹ * exp (-s * d) ≤ ((exp d / 2) ^ 2)⁻¹ * exp (-2 * d) := by
        gcongr
        rw [cosh_eq]; linarith [exp_pos (-d)]
    _ = 4 * exp (-4 * d) := by
        rw [div_pow, inv_div, ← exp_nat_mul, div_eq_mul_inv, ← exp_neg, mul_assoc, ← exp_add]
        norm_num
        ring_nf

end Canon.UpperHalfSpace3

end
