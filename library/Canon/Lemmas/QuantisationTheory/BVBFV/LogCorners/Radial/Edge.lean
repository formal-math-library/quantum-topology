/-
Logarithmic expansions of radial integrals of functions of one scale.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Radial.Division
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Radial.LogPower
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Functions of one scale

The radial integral of a function of one scale times a fixed cut-off of the other has a
logarithmic expansion, and so has that with the two scales exchanged.

## Main definitions

* `QuantisationTheory.BVBFV.scaleCutoff`: the cut-off.

## Main results

* `QuantisationTheory.BVBFV.hasLogExpansion_radialIntegral_fst`
* `QuantisationTheory.BVBFV.hasLogExpansion_radialIntegral_snd`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Real
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- A smooth cut-off of a scale: one on `[-1, 1]`, zero off `(-2, 2)`. -/
def scaleCutoff : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, one_pos, one_lt_two⟩

theorem scaleCutoff_eq_one {x : ℝ} (h : |x| ≤ 1) : scaleCutoff x = 1 :=
  scaleCutoff.one_of_mem_closedBall (by
    simpa [Metric.mem_closedBall, Real.dist_eq, scaleCutoff] using h)

theorem scaleCutoff_eq_zero {x : ℝ} (h : 2 ≤ |x|) : scaleCutoff x = 0 :=
  scaleCutoff.zero_of_le_dist (by simpa [Real.dist_eq, scaleCutoff] using h)

variable {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

omit [CompleteSpace W] in
/-- The binomial expansion of a shifted power against an integrable family. -/
theorem integral_add_pow_smul (L : ℝ) (q : ℕ) {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℝ} {g : X → W} (hg : ∀ j, Integrable (fun x => w x ^ j • g x) μ) :
    ∫ x, (L + w x) ^ q • g x ∂μ =
      ∑ j ∈ Finset.range (q + 1), (L ^ j * q.choose j) • ∫ x, w x ^ (q - j) • g x ∂μ := by
  simp only [add_pow, Finset.sum_smul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_smul]
    ring_nf
  · intro j _
    have h : (fun x => (L ^ j * w x ^ (q - j) * (q.choose j : ℝ)) • g x) =
        fun x => (L ^ j * q.choose j) • (w x ^ (q - j) • g x) := by
      funext x; rw [smul_smul]; ring_nf
    rw [h]
    exact (hg _).smul _

omit [FiniteDimensional ℝ P] in
/-- The radial integral of the two cut-offs. -/
theorem hasLogExpansion_radialIntegral_cutoff (q : ℕ) :
    HasLogExpansion (q + 2) (radialIntegral q fun x : P × ℝ × ℝ =>
      scaleCutoff x.2.1 * scaleCutoff x.2.2) := by
  let χ : ℝ → ℝ := fun x => scaleCutoff x
  have hχ : ContDiff ℝ ∞ χ := scaleCutoff.contDiff
  let f : ℝ × ℝ × ℝ → ℝ := fun x => χ x.2.1 * χ x.2.2
  have hsup : VanishesOffSquare 2 f := fun z a b h => by
    rcases h with h | h <;> simp [f, χ, scaleCutoff_eq_zero h.le]
  have hf : ContDiff ℝ ∞ f := (hχ.comp (by fun_prop)).mul (hχ.comp (by fun_prop))
  let C : ℝ → ℝ := fun r => radialIntegral q f (0, r)
  have hC : ∀ (z : P) r, radialIntegral q (fun x : P × ℝ × ℝ =>
      scaleCutoff x.2.1 * scaleCutoff x.2.2) (z, r) = C r := fun z r => rfl
  let A : ℝ := ∫ u in Ici 0, u ^ q * χ (exp u)
  let B : ℕ → ℝ := fun j => ∫ v, v ^ j * (Iio 0).indicator (fun v => χ (exp (-v))) v
  have hBint : ∀ j, Integrable fun v : ℝ =>
      v ^ j • (Iio 0).indicator (fun v => χ (exp (-v))) v := by
    intro j
    have h : Integrable fun v : ℝ => v ^ j • χ (exp (-v)) * (if v ∈ Icc (-log 2) 0 then 1 else 0) :=
      ((((continuous_pow j).mul
        (hχ.continuous.comp (f := fun v : ℝ => exp (-v)) (by fun_prop))).integrableOn_Icc
        (a := -log 2) (b := 0)).integrable_indicator measurableSet_Icc).congr
        (Eventually.of_forall fun v => by by_cases hv : v ∈ Icc (-log 2) 0 <;> simp [hv])
    refine (h.indicator measurableSet_Iio (s := Iio (0 : ℝ))).congr
      (Eventually.of_forall fun v => ?_)
    by_cases hv : v < 0
    · simp only [indicator_of_mem (show v ∈ Iio 0 from hv), smul_eq_mul]
      split_ifs with h'
      · rw [mul_one]
      · have hv' : log 2 ≤ -v := by
          simp only [mem_Icc, not_and_or, not_le] at h'
          rcases h' with h' | h' <;> linarith
        have : χ (exp (-v)) = 0 := scaleCutoff_eq_zero (by
          rw [abs_of_pos (exp_pos _)]
          calc (2 : ℝ) = exp (log 2) := (exp_log two_pos).symm
            _ ≤ exp (-v) := exp_le_exp.2 hv')
        simp [this]
    · simp [indicator_of_notMem (show v ∉ Iio (0 : ℝ) from hv)]
  let p : ℝ → ℝ := fun L =>
    A + (∑ j ∈ Finset.range (q + 1), L ^ j * q.choose j * B (q - j)) - L ^ (q + 1) / (q + 1)
  have hCp : ∀ r, 0 < r → r < 1 → C r = p (log r) := by
    intro r hr hr1
    have hint := integrable_radialIntegrand q two_pos hf.continuous hsup (y := ((0 : ℝ), r)) hr
    have hL : log r < 0 := log_neg hr hr1
    show ∫ u : ℝ, u ^ q • f (0, exp u, r * exp (-u)) = _
    rw [← integral_add_compl measurableSet_Ici hint (s := Ici 0), compl_Ici]
    have h1 : ∫ u in Ici (0 : ℝ), u ^ q • f (0, exp u, r * exp (-u)) = A := by
      refine setIntegral_congr_fun measurableSet_Ici fun u (hu : 0 ≤ u) => ?_
      have : χ (r * exp (-u)) = 1 := scaleCutoff_eq_one (by
        rw [abs_of_pos (mul_pos hr (exp_pos _))]
        exact mul_le_one₀ hr1.le (exp_pos _).le (exp_le_one_iff.2 (by linarith)))
      simp [f, this]
    have h2 : ∫ u in Iio (0 : ℝ), u ^ q • f (0, exp u, r * exp (-u)) =
        (∑ j ∈ Finset.range (q + 1), log r ^ j * q.choose j * B (q - j)) -
          log r ^ (q + 1) / (q + 1) := by
      have e : ∀ u ∈ Iio (0 : ℝ), u ^ q • f (0, exp u, r * exp (-u)) =
          u ^ q * χ (r * exp (-u)) := fun u (hu : u < 0) => by
        have : χ (exp u) = 1 := scaleCutoff_eq_one (by
          rw [abs_of_pos (exp_pos _)]; exact exp_le_one_iff.2 hu.le)
        simp [f, this]
      rw [setIntegral_congr_fun measurableSet_Iio e, ← integral_indicator measurableSet_Iio,
        ← integral_add_right_eq_self _ (log r)]
      set L := log r
      have hr' : ∀ v, r * exp (-(v + L)) = exp (-v) := fun v => by
        rw [neg_add, exp_add, exp_neg L, exp_log hr]; field_simp
      have hpt : ∀ v, (Iio (0 : ℝ)).indicator (fun u => u ^ q * χ (r * exp (-u))) (v + L) =
          (L + v) ^ q • (Iio (0 : ℝ)).indicator (fun v => χ (exp (-v))) v +
            (Ico 0 (-L)).indicator (fun v => (L + v) ^ q) v := by
        intro v
        rcases lt_trichotomy v 0 with hv | hv | hv
        · rw [indicator_of_mem (show v + L ∈ Iio 0 by simp; linarith), hr',
            indicator_of_mem (show v ∈ Iio 0 from hv),
            indicator_of_notMem (fun h => absurd h.1 (not_le.2 hv)), add_zero, add_comm L v,
            smul_eq_mul]
        · subst hv
          rw [indicator_of_mem (show (0 : ℝ) + L ∈ Iio 0 by simpa using hL), hr',
            indicator_of_notMem (show (0 : ℝ) ∉ Iio 0 by simp), smul_zero, zero_add,
            indicator_of_mem (show (0 : ℝ) ∈ Ico 0 (-L) from ⟨le_rfl, by linarith⟩),
            show χ (exp (-0)) = 1 from scaleCutoff_eq_one (by simp)]
          simp
        · rw [indicator_of_notMem (show v ∉ Iio 0 from not_lt.2 hv.le), smul_zero, zero_add]
          by_cases hvL : v + L < 0
          · rw [indicator_of_mem (show v + L ∈ Iio 0 from hvL),
              indicator_of_mem (show v ∈ Ico 0 (-L) from ⟨hv.le, by linarith⟩), hr',
              show χ (exp (-v)) = 1 from scaleCutoff_eq_one (by
                rw [abs_of_pos (exp_pos _)]; exact exp_le_one_iff.2 (by linarith)),
              mul_one, add_comm L v]
          · rw [indicator_of_notMem (show v + L ∉ Iio 0 from hvL),
              indicator_of_notMem (fun h => hvL (by linarith [h.2]))]
      have hi1 : Integrable fun v =>
          (L + v) ^ q • (Iio (0 : ℝ)).indicator (fun v => χ (exp (-v))) v := by
        simp only [add_pow, Finset.sum_smul]
        refine integrable_finsetSum _ fun j _ =>
          ((hBint (q - j)).const_mul (L ^ j * q.choose j)).congr
          (Eventually.of_forall fun v => ?_)
        simp only [smul_eq_mul]; ring
      have hi2 : Integrable ((Ico 0 (-L)).indicator fun v => (L + v) ^ q) :=
        (((continuous_const.add continuous_id).pow q).integrableOn_Icc.mono_set
          Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
      simp only [hpt]
      rw [integral_add hi1 hi2, integral_add_pow_smul L q (w := fun v => v) hBint,
        integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ -L),
        intervalIntegral.integral_comp_add_left (fun u => u ^ q) L]
      simp [B, sub_eq_add_neg, neg_div, integral_pow]
    rw [h1, h2]
    simp only [p]; ring
  let δ : ℝ → ℝ := fun r => if 0 < r then C r - p (log r) else 0
  have hδ : ContDiff ℝ ∞ δ := contDiff_iff_contDiffAt.2 fun r => by
    rcases lt_or_ge r 1 with h | h
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds h] with x hx
      by_cases hx0 : 0 < x <;> simp [δ, hx0]
      rw [hCp x hx0 hx, sub_self]
    · have hr : 0 < r := one_pos.trans_le h
      have h1 : ContDiffAt ℝ ∞ C r := (contDiffAt_radialIntegral q two_pos hf hsup
        (y₀ := ((0 : ℝ), r)) hr).comp r (contDiffAt_const.prodMk contDiffAt_id)
      have h2 : ContDiffAt ℝ ∞ (fun x => p (log x)) r := by
        have hlog : ContDiffAt ℝ ∞ log r := Real.contDiffAt_log.2 hr.ne'
        exact (ContDiff.contDiffAt (by fun_prop : ContDiff ℝ ∞ p)).comp r hlog
      refine (h1.sub h2).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hr] with x (hx : 0 < x)
      simp [δ, hx]
  have hp : HasLogExpansion (q + 2) fun y : P × ℝ => p (log y.2) := by
    have hk : ∀ k (c : ℝ), k < q + 2 →
        HasLogExpansion (q + 2) fun y : P × ℝ => log y.2 ^ k * c := fun k c hk => by
      have h := ((hasLogExpansion_of_contDiff (G := fun _ : P × ℝ => c) contDiff_const).log_pow_smul
        k).mono (d' := q + 2) (by omega)
      simpa using h
    refine (((hk 0 A (by omega)).add (HasLogExpansion.sum (Finset.range (q + 1)) fun j hj =>
      hk j (q.choose j * B (q - j)) (by simp at hj; omega))).add
        (hk (q + 1) (-1 / (q + 1)) (by omega))).congr fun z r _ => ?_
    simp only [p, Pi.add_apply, Finset.sum_apply, pow_zero, one_mul, mul_assoc]
    ring
  refine (hp.add ((hasLogExpansion_of_contDiff (G := fun y : P × ℝ => δ y.2)
    (hδ.comp contDiff_snd)).mono (by omega))).congr fun z r hr => ?_
  simp [δ, hC, hr]

omit [CompleteSpace W] in
/-- The radial integral of a function of the first scale times it, cut off in the second. -/
theorem hasLogExpansion_radialIntegral_scale_mul (q : ℕ) {R : ℝ} {A : P × ℝ → W}
    (hA : ContDiff ℝ ∞ A) (hsupA : ∀ z a, R < |a| → A (z, a) = 0) :
    HasLogExpansion (q + 2) (radialIntegral q fun x : P × ℝ × ℝ =>
      (x.2.1 * scaleCutoff x.2.2) • A (x.1, x.2.1)) := by
  let χ : ℝ → ℝ := fun x => scaleCutoff x
  have hχ : ContDiff ℝ ∞ χ := scaleCutoff.contDiff
  have hlogw : ∀ c j, Integrable ((Ioc 0 c).indicator fun a : ℝ => log a ^ j) := fun c j =>
    (integrableOn_log_pow_Ioc j c).integrable_indicator measurableSet_Ioc
  have hwK : ∀ (c : ℝ) j, ∀ a ∉ Icc (0 : ℝ) c, (Ioc 0 c).indicator (fun a => log a ^ j) a = 0 :=
    fun c j a ha => indicator_of_notMem (fun h => ha (Ioc_subset_Icc_self h)) _
  let S₀ : P × ℝ → W := fun y => ∫ a, (Ioc 0 R).indicator (fun a => log a ^ q) a • A (y.1, a)
  have hS₀ : ContDiff ℝ ∞ S₀ := contDiff_integral_weight_smul (hlogw R q) isCompact_Icc (hwK R q)
    (G := fun x : (P × ℝ) × ℝ => A (x.1.1, x.2)) (hA.comp (by fun_prop))
  let v : ℕ → ℝ → ℝ := fun j t => (Ioc 0 1).indicator (fun t => log t ^ j) t * (1 - χ (1 / t))
  have hv : ∀ j, Integrable (v j) := fun j => by
    refine (hlogw 1 j).mul_bdd (c := 1) ?_ ?_
    · exact (measurable_const.sub
        (hχ.continuous.measurable.comp (measurable_const.div measurable_id))).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs, abs_le]
      have h := scaleCutoff.nonneg (x := 1 / t)
      have h' := scaleCutoff.le_one (x := 1 / t)
      constructor <;> simp only [χ] <;> linarith
  have hvK : ∀ j, ∀ t ∉ Icc (0 : ℝ) 1, v j t = 0 := fun j t ht => by simp [v, hwK 1 j t ht]
  let T : ℕ → P × ℝ → W := fun j y => y.2 • ∫ t, v j t • A (y.1, y.2 * t)
  have hT : ∀ j, ContDiff ℝ ∞ (T j) := fun j => contDiff_snd.smul
    (contDiff_integral_weight_smul (hv j) isCompact_Icc (hvK j)
      (G := fun x : (P × ℝ) × ℝ => A (x.1.1, x.1.2 * x.2)) (hA.comp (by fun_prop)))
  refine (((hasLogExpansion_of_contDiff hS₀).mono (by omega)).add
    (HasLogExpansion.sum (d := q + 2) (Finset.range (q + 1)) fun j hj =>
      (((hasLogExpansion_of_contDiff (hT (q - j))).log_pow_smul j).mono
        (by simp at hj; omega)).smul_contDiff
      (c := fun _ => -(q.choose j : ℝ)) contDiff_const)).congr fun z r hr => ?_
  set L := log r
  have hsub : radialIntegral q (fun x : P × ℝ × ℝ =>
      (x.2.1 * scaleCutoff x.2.2) • A (x.1, x.2.1)) (z, r) =
      ∫ a in Ioi (0 : ℝ), (log a ^ q * χ (r / a)) • A (z, a) := by
    rw [show Ioi (0 : ℝ) = exp '' univ by rw [image_univ, Real.range_exp],
      integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
        (fun u _ => (hasDerivAt_exp u).hasDerivWithinAt) exp_injective.injOn, Measure.restrict_univ]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [smul_smul, abs_of_pos (exp_pos _), log_exp, exp_neg, χ, div_eq_mul_inv]
    ring_nf
  let g₁ : ℝ → W := fun a => (Ioc 0 R).indicator (fun a => log a ^ q) a • A (z, a)
  let g₂ : ℝ → W := fun a =>
    ((Ioc 0 R).indicator (fun a => log a ^ q) a * (1 - χ (r / a))) • A (z, a)
  have hg₁ : Integrable g₁ := integrable_weight_smul (hlogw R q) isCompact_Icc (hwK R q)
    (hA.continuous.comp (Continuous.prodMk_right z))
  have hg₂ : Integrable g₂ := by
    refine (hg₁.bdd_smul (C := 1) (φ := fun a : ℝ => 1 - χ (r / a))
      ((measurable_const.sub (hχ.continuous.measurable.comp
        (measurable_const.div measurable_id))).aestronglyMeasurable) ?_).congr
      (Eventually.of_forall fun a => by simp [g₁, g₂, smul_smul, mul_comm])
    refine Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_le]
    have h := scaleCutoff.nonneg (x := r / t)
    have h' := scaleCutoff.le_one (x := r / t)
    constructor <;> simp only [χ] <;> linarith
  have hsplit : ∫ a in Ioi (0 : ℝ), (log a ^ q * χ (r / a)) • A (z, a) =
      (∫ a, g₁ a) - ∫ a, g₂ a := by
    rw [← integral_sub hg₁ hg₂, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    by_cases ha : a ∈ Ioc 0 R
    · simp only [g₁, g₂, indicator_of_mem ha, indicator_of_mem (show a ∈ Ioi 0 from ha.1)]
      rw [← sub_smul]; ring_nf
    · by_cases ha0 : 0 < a
      · have : R < |a| := by
          rw [abs_of_pos ha0]; exact not_le.1 fun h => ha ⟨ha0, h⟩
        simp [g₁, g₂, hsupA z a this]
      · simp [g₁, g₂, indicator_of_notMem ha, indicator_of_notMem (show a ∉ Ioi 0 from ha0)]
  have hscale : ∫ a, g₂ a =
      ∑ j ∈ Finset.range (q + 1), (L ^ j * q.choose j) • T (q - j) (z, r) := by
    have h1 : ∫ a, g₂ a = r • ∫ t, g₂ (r * t) := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 hr), smul_smul,
        mul_inv_cancel₀ hr.ne', one_smul]
    have h2 : ∀ t, g₂ (r * t) = (L + log t) ^ q •
        ((Ioc 0 1).indicator (fun _ => (1 : ℝ)) t * (1 - χ (1 / t))) • A (z, r * t) := by
      intro t
      by_cases ht : t ∈ Ioc 0 1
      · by_cases hR' : r * t ≤ R
        · simp only [g₂, indicator_of_mem ht,
            indicator_of_mem (show r * t ∈ Ioc 0 R from ⟨mul_pos hr ht.1, hR'⟩),
            log_mul hr.ne' ht.1.ne', smul_smul, one_mul]
          congr 2
          rw [show r / (r * t) = 1 / t by field_simp]
        · have : R < |r * t| := by rw [abs_of_pos (mul_pos hr ht.1)]; exact not_le.1 hR'
          simp [g₂, hsupA z _ this]
      · rw [indicator_of_notMem ht, zero_mul, zero_smul, smul_zero]
        simp only [g₂]
        by_cases ht0 : 0 < t
        · have ht1 : 1 < t := not_le.1 fun h => ht ⟨ht0, h⟩
          have : χ (r / (r * t)) = 1 := scaleCutoff_eq_one (by
            rw [show r / (r * t) = 1 / t by field_simp, abs_of_pos (by positivity),
              div_le_one ht0]
            exact ht1.le)
          simp [this]
        · rw [indicator_of_notMem (fun h => ht0 (pos_of_mul_pos_right h.1 hr.le)), zero_mul,
            zero_smul]
    rw [h1]
    simp only [h2]
    rw [integral_add_pow_smul L q (w := log)]
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [T, smul_comm r (L ^ j * (q.choose j : ℝ))]
      refine congrArg _ (congrArg _ (integral_congr_ae (Eventually.of_forall fun t => ?_)))
      by_cases ht : t ∈ Ioc 0 1 <;> simp [v, ht, smul_smul]
    · intro j
      refine (integrable_weight_smul (hv j) isCompact_Icc (hvK j)
        (hA.continuous.comp (f := fun t : ℝ => (z, r * t)) (by fun_prop))).congr
        (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Ioc 0 1 <;> simp [v, ht, smul_smul]
  rw [hsub, hsplit, hscale]
  simp only [Pi.add_apply, Finset.sum_apply, smul_smul, ← sub_eq_add_neg, neg_smul,
    Finset.sum_neg_distrib, neg_mul]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_)
  simp only [L]
  rw [mul_comm]

/-- **A function of the first scale, cut off in the second.** -/
theorem hasLogExpansion_radialIntegral_fst (q : ℕ) {R : ℝ} (hR : 2 ≤ R) {A : P × ℝ → W}
    (hA : ContDiff ℝ ∞ A) (hsupA : ∀ z a, R < |a| → A (z, a) = 0) :
    HasLogExpansion (q + 2) (radialIntegral q fun x : P × ℝ × ℝ =>
      scaleCutoff x.2.2 • A (x.1, x.2.1)) := by
  have hR0 : 0 < R := two_pos.trans_le hR
  have hA0 : ContDiff ℝ ∞ fun z => A (z, 0) := hA.comp (by fun_prop)
  obtain ⟨B, hB, hBeq, hBU⟩ := exists_eq_smul_of_zero_at_zero
    (F := fun y : P × ℝ => A y - scaleCutoff y.2 • A (y.1, 0))
    (hA.sub ((scaleCutoff.contDiff.comp contDiff_snd).smul (hA0.comp contDiff_fst)))
    fun z => by simp [scaleCutoff_eq_one (show |(0 : ℝ)| ≤ 1 by simp)]
  have hsupB : ∀ z a, R < |a| → B (z, a) = 0 := fun z a h =>
    hBU {y | R < |y.2|} (isOpen_lt continuous_const (continuous_abs.comp continuous_snd))
      (fun y hy => by
        simp only [scaleCutoff_eq_zero (hR.trans (le_of_lt hy)), zero_smul, sub_zero]
        exact hsupA y.1 y.2 hy) _ h
  refine (((hasLogExpansion_radialIntegral_cutoff (P := P) q).smul_vector
    (v := fun y => A (y.1, 0)) (hA0.comp contDiff_fst)).add
      (hasLogExpansion_radialIntegral_scale_mul q hB hsupB)).congr fun z r hr => ?_
  let f₁ : P × ℝ × ℝ → W := fun x => (scaleCutoff x.2.1 * scaleCutoff x.2.2) • A (x.1, 0)
  let f₂ : P × ℝ × ℝ → W := fun x => (x.2.1 * scaleCutoff x.2.2) • B (x.1, x.2.1)
  have hs₁ : VanishesOffSquare R f₁ := fun z a b h => by
    rcases h with h | h <;> simp [f₁, scaleCutoff_eq_zero (hR.trans h.le)]
  have hs₂ : VanishesOffSquare R f₂ := fun z a b h => by
    rcases h with h | h
    · simp [f₂, hsupB z a h]
    · simp [f₂, scaleCutoff_eq_zero (hR.trans h.le)]
  have hc₁ : Continuous f₁ := ((scaleCutoff.continuous.comp (by fun_prop)).mul
    (scaleCutoff.continuous.comp (by fun_prop))).smul (hA.continuous.comp (by fun_prop))
  have hc₂ : Continuous f₂ := ((continuous_snd.fst).mul
    (scaleCutoff.continuous.comp (by fun_prop))).smul (hB.continuous.comp (by fun_prop))
  simp only [Pi.add_apply, radialIntegral]
  rw [← integral_smul_const, ← integral_add]
  · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have h := hBeq (z, exp u)
    simp only [sub_eq_iff_eq_add] at h
    simp only [h, smul_add, smul_smul, smul_eq_mul]
    module
  · exact (integrable_radialIntegrand q hR0 hc₁ hs₁ (y := (z, r)) hr).congr
      (Eventually.of_forall fun u => by simp [f₁, smul_smul])
  · exact integrable_radialIntegrand q hR0 hc₂ hs₂ (y := (z, r)) hr

/-- **A function of the second scale, cut off in the first.** -/
theorem hasLogExpansion_radialIntegral_snd (q : ℕ) {R : ℝ} (hR : 2 ≤ R) {B : P × ℝ → W}
    (hB : ContDiff ℝ ∞ B) (hsupB : ∀ z b, R < |b| → B (z, b) = 0) :
    HasLogExpansion (q + 2) (radialIntegral q fun x : P × ℝ × ℝ =>
      scaleCutoff x.2.1 • B (x.1, x.2.2)) := by
  refine (HasLogExpansion.sum (d := q + 2) (Finset.range (q + 1)) fun j hj =>
    (((hasLogExpansion_radialIntegral_fst (q - j) hR hB hsupB).log_pow_smul j).mono
      (by simp at hj; omega)).smul_contDiff
      (c := fun _ => (q.choose j : ℝ) * (-1) ^ (q - j)) contDiff_const).congr fun z r hr => ?_
  let f : P × ℝ × ℝ → W := fun x => scaleCutoff x.2.2 • B (x.1, x.2.1)
  have hs : VanishesOffSquare R f := fun z a b h => by
    rcases h with h | h
    · simp [f, hsupB z a h]
    · simp [f, scaleCutoff_eq_zero (hR.trans h.le)]
  have hc : Continuous f :=
    (scaleCutoff.continuous.comp (by fun_prop)).smul (hB.continuous.comp (by fun_prop))
  have hI := fun j => integrable_radialIntegrand j (two_pos.trans_le hR) hc hs (y := (z, r)) hr
  simp only [radialIntegral, Finset.sum_apply]
  rw [← integral_sub_left_eq_self _ _ (log r)]
  have hpt : ∀ v, (log r - v) ^ q • scaleCutoff (exp (log r - v)) •
      B (z, r * exp (-(log r - v))) =
      (log r + -v) ^ q • f (z, exp v, r * exp (-v)) := fun v => by
    have e1 : exp (log r - v) = r * exp (-v) := by rw [sub_eq_add_neg, exp_add, exp_log hr]
    have e2 : r * exp (-(log r - v)) = exp v := by
      rw [neg_sub, exp_sub, exp_log hr]; field_simp
    rw [e1, e2]; simp [f, sub_eq_add_neg]
  simp only [hpt]
  rw [integral_add_pow_smul (log r) q (w := fun v => -v) (fun j => ?_)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, ← integral_smul, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [f, smul_smul, neg_pow v]
    ring_nf
  · refine ((hI j).smul ((-1 : ℝ) ^ j)).congr (Eventually.of_forall fun v => ?_)
    simp [smul_smul, ← neg_pow]

end QuantisationTheory.BVBFV

end
