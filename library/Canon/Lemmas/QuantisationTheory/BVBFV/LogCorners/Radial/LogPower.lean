/-
Integrable powers of logarithms and expansions in powers of a logarithm.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Radial.Integral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Powers of logarithms

Powers of the logarithm are integrable on bounded intervals of positive numbers.  A function of
a parameter and `r` has a logarithmic expansion when for positive `r` it is a finite sum of powers
of `log r` times functions smooth up to and across `r = 0`.

## Main definitions

* `QuantisationTheory.BVBFV.HasLogExpansion`: the expansion.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Real
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- Powers of the logarithm are integrable on bounded intervals of positive numbers. -/
theorem integrableOn_log_pow_Ioc (j : ℕ) (c : ℝ) :
    IntegrableOn (fun t => log t ^ j) (Ioc 0 c) := by
  have hm : Measurable fun t => log t ^ j := Real.measurable_log.pow_const j
  have h1 : IntegrableOn (fun t => log t ^ j) (Ioc 0 1) := by
    have he : (0 : ℝ) < 1 / (2 * j + 2) := by positivity
    set e : ℝ := 1 / (2 * j + 2)
    have hi : IntegrableOn (fun t : ℝ => (1 / e) ^ j * t ^ (-(e * j))) (Ioc 0 1) := by
      have h : -1 < -(e * j) := by
        rw [neg_lt_neg_iff, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
        linarith [j.cast_nonneg (α := ℝ)]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        ((intervalIntegral.intervalIntegrable_rpow' h).const_mul _))
    refine Integrable.mono' hi hm.aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
    have h := (Real.abs_log_mul_self_rpow_lt t e ht.1 ht.2 he).le
    rw [abs_mul, abs_of_pos (rpow_pos_of_pos ht.1 e), ← le_div_iff₀ (rpow_pos_of_pos ht.1 e)] at h
    rw [norm_pow, Real.norm_eq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h j).trans_eq ?_
    rw [div_pow, ← rpow_natCast (t ^ e) j, ← rpow_mul ht.1.le, rpow_neg ht.1.le, div_eq_mul_inv]
  rcases le_total c 1 with hc | hc
  · exact h1.mono_set (Ioc_subset_Ioc_right hc)
  · rw [← Ioc_union_Ioc_eq_Ioc zero_le_one hc]
    refine h1.union (((continuousOn_log.mono fun t (ht : t ∈ Icc 1 c) => ?_).pow j
      ).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    exact (zero_lt_one.trans_le ht.1).ne'


variable {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- For positive `r` the function is a sum of the first `d` powers of `log r` times smooth
functions. -/
def HasLogExpansion (d : ℕ) (F : P × ℝ → W) : Prop :=
  ∃ g : ℕ → P × ℝ → W, (∀ i, ContDiff ℝ ∞ (g i)) ∧
    ∀ z r, 0 < r → F (z, r) = ∑ i ∈ Finset.range d, log r ^ i • g i (z, r)

theorem hasLogExpansion_of_contDiff {G : P × ℝ → W} (hG : ContDiff ℝ ∞ G) :
    HasLogExpansion 1 G :=
  ⟨fun _ => G, fun _ => hG, fun z r _ => by simp⟩

theorem HasLogExpansion.mono {d d' : ℕ} {F : P × ℝ → W} (hF : HasLogExpansion d F) (h : d ≤ d') :
    HasLogExpansion d' F := by
  obtain ⟨g, hg, he⟩ := hF
  refine ⟨fun i x => if i < d then g i x else 0, fun i => ?_, fun z r hr => ?_⟩
  · by_cases hi : i < d <;> simp only [hi, if_true, if_false]
    exacts [hg i, contDiff_const]
  · simp only
    rw [← Finset.sum_subset (Finset.range_mono h) fun i _ hi => by
      rw [if_neg (by simpa using hi), smul_zero], he z r hr]
    exact Finset.sum_congr rfl fun i hi => by rw [if_pos (by simpa using hi)]

theorem HasLogExpansion.congr {d : ℕ} {F G : P × ℝ → W} (hF : HasLogExpansion d F)
    (h : ∀ z r, 0 < r → G (z, r) = F (z, r)) : HasLogExpansion d G := by
  obtain ⟨g, hg, he⟩ := hF
  exact ⟨g, hg, fun z r hr => (h z r hr).trans (he z r hr)⟩

theorem HasLogExpansion.add {d : ℕ} {F G : P × ℝ → W} (hF : HasLogExpansion d F)
    (hG : HasLogExpansion d G) : HasLogExpansion d (F + G) := by
  obtain ⟨g, hg, he⟩ := hF
  obtain ⟨g', hg', he'⟩ := hG
  exact ⟨fun i => g i + g' i, fun i => (hg i).add (hg' i), fun z r hr => by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, he z r hr, he' z r hr]⟩

theorem HasLogExpansion.sum {d : ℕ} {α : Type*} (s : Finset α) {F : α → P × ℝ → W}
    (h : ∀ a ∈ s, HasLogExpansion d (F a)) : HasLogExpansion d (∑ a ∈ s, F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ => contDiff_const, fun z r _ => by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem HasLogExpansion.smul_contDiff {d : ℕ} {F : P × ℝ → W} (hF : HasLogExpansion d F)
    {c : P × ℝ → ℝ} (hc : ContDiff ℝ ∞ c) : HasLogExpansion d fun y => c y • F y := by
  obtain ⟨g, hg, he⟩ := hF
  exact ⟨fun i x => c x • g i x, fun i => hc.smul (hg i), fun z r hr => by
    simp only [he z r hr, Finset.smul_sum, smul_comm (c (z, r))]⟩

theorem HasLogExpansion.log_pow_smul {d : ℕ} {F : P × ℝ → W} (hF : HasLogExpansion d F) (k : ℕ) :
    HasLogExpansion (k + d) fun y => log y.2 ^ k • F y := by
  obtain ⟨g, hg, he⟩ := hF
  refine ⟨fun i x => if k ≤ i then g (i - k) x else 0, fun i => ?_, fun z r hr => ?_⟩
  · by_cases h : k ≤ i <;> simp only [h, if_true, if_false]
    exacts [hg _, contDiff_const]
  · simp only
    rw [Finset.sum_range_add, Finset.sum_eq_zero fun i hi => by
      rw [if_neg (by simpa using hi), smul_zero], zero_add, he z r hr, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [if_pos (Nat.le_add_right k i), Nat.add_sub_cancel_left, smul_smul, pow_add]

/-- A scalar expansion times a smooth vector is an expansion. -/
theorem HasLogExpansion.smul_vector {d : ℕ} {F : P × ℝ → ℝ} (hF : HasLogExpansion d F)
    {v : P × ℝ → W} (hv : ContDiff ℝ ∞ v) : HasLogExpansion d fun y => F y • v y := by
  obtain ⟨g, hg, he⟩ := hF
  exact ⟨fun i x => g i x • v x, fun i => (hg i).smul hv, fun z r hr => by
    simp only [he z r hr, Finset.sum_smul, smul_smul, smul_eq_mul]⟩

/-- Near a positive `r` the radial integral is smooth. -/
theorem contDiffAt_radialIntegral [FiniteDimensional ℝ P] (q : ℕ) {R : ℝ} (hR : 0 < R)
    {f : P × ℝ × ℝ → W} (hf : ContDiff ℝ ∞ f) (hsup : VanishesOffSquare R f) {y₀ : P × ℝ}
    (hy₀ : 0 < y₀.2) : ContDiffAt ℝ ∞ (radialIntegral q f) y₀ := by
  have hw : Integrable ((Icc (log (y₀.2 / 2 / R)) (log R)).indicator fun u : ℝ => u ^ q) :=
    ((continuous_pow q).integrableOn_Icc).integrable_indicator measurableSet_Icc
  have h := contDiff_integral_weight_smul hw isCompact_Icc (fun u hu => indicator_of_notMem hu _)
    (G := fun x : (P × ℝ) × ℝ => f (x.1.1, exp x.2, x.1.2 * exp (-x.2))) (hf.comp (by fun_prop))
  refine h.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds
    (show y₀.2 / 2 < y₀.2 from half_lt_self hy₀)] with y hy
  exact radialIntegral_eq_integral_indicator q hR hsup (half_pos hy₀) (le_of_lt hy)

end QuantisationTheory.BVBFV

end
