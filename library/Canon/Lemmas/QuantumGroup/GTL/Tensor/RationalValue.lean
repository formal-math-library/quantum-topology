/-
The values of rational exponentials in a Banach algebra.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.Rational
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Values of rational exponentials

`ratExpVal e` is the rational function with expansion `exp (∑ e m u ^ (-m))` at infinity.  In a
finite-dimensional commutative Banach algebra it equals that exponential for large `u`, is
meromorphic everywhere and, off a finite set, an analytic unit, inverse to `ratExpVal (-e)`.

## Main results

* `QuantumGroup.GTL.norm_logCoeff_le`: the logarithm of a geometrically bounded series is
  geometrically bounded.
* `QuantumGroup.GTL.hasSum_value`: the value of a rational series is the sum of the series.
* `QuantumGroup.GTL.IsRationalExp.ratExpVal_eq_exp`
* `QuantumGroup.GTL.IsRationalExp.exists_finset_ratExpVal_mul_neg`
* `QuantumGroup.GTL.IsRationalExp.meromorphicAt_ratExpVal`
-/

noncomputable section

open Filter Topology Finset Polynomial LinearRecurrence

namespace QuantumGroup.GTL

section Module

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] {c : ℕ → M} {P : Finset ℂ} {K : ℕ}

/-- A rational sequence grows at most geometrically. -/
theorem exists_norm_le_of_isGeneratingPoly (hc : ∃ g : ℂ[X], g ≠ 0 ∧ IsGeneratingPoly g c) :
    ∃ C σ : ℝ, 0 ≤ C ∧ 1 ≤ σ ∧ ∀ r, ‖c r‖ ≤ C * σ ^ r := by
  obtain ⟨P, K, hP, -⟩ := exists_isAdapted hc
  set B : ℝ := 1 + ∑ p ∈ P, ‖p‖
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨∑ p ∈ P, ∑ l ∈ range K, ‖part c P K p l‖, 2 * B, by positivity, by linarith,
    fun r => ?_⟩
  rw [hP.apply_eq_sum r, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  rw [norm_smul, norm_mul, norm_natCast, norm_pow, mul_comm, mul_pow]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    (norm_nonneg _)
  · exact_mod_cast Nat.choose_le_two_pow r l
  · refine (pow_le_pow_left₀ (norm_nonneg p) ?_ _).trans
      (pow_le_pow_right₀ hB (Nat.sub_le r l))
    exact (single_le_sum (fun q _ => norm_nonneg q) hp).trans (by linarith)

/-- **The value of a rational series is its sum** outside a disc containing the poles. -/
theorem hasSum_value (hc : IsAdapted c P K) {z : ℂ} (hz : ∀ p ∈ P, ‖p‖ < ‖z‖) :
    HasSum (fun r => (z ^ (r + 1))⁻¹ • c r) (RationalSeries.value c z) := by
  have hzP : z ∉ P := fun h => lt_irrefl _ (hz z h)
  rw [hc.value_eq hzP, evalSeq_resolvent]
  simp only [hc.apply_eq_sum, smul_sum, smul_smul]
  refine hasSum_sum fun p hp => hasSum_sum fun l _ => HasSum.smul_const ?_ _
  have hz0 : z ≠ 0 := norm_pos_iff.1 ((norm_nonneg p).trans_lt (hz p hp))
  have hr : ‖p / z‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hz0)]
    exact hz p hp
  have hval : (z ^ (l + 1))⁻¹ * (1 / (1 - p / z) ^ (l + 1)) = ((z - p) ^ (l + 1))⁻¹ := by
    rw [one_div, ← mul_inv, ← mul_pow, mul_sub, mul_one, mul_div_cancel₀ p hz0]
  refine ((hasSum_nat_add_iff' l).1 ?_)
  rw [sum_eq_zero fun r hr => by
    rw [Nat.choose_eq_zero_of_lt (mem_range.1 hr), Nat.cast_zero, zero_mul, mul_zero], sub_zero,
    ← hval]
  refine ((hasSum_choose_mul_geometric_of_norm_lt_one l hr).mul_left _).congr_fun fun n => ?_
  rw [Nat.add_sub_cancel, div_pow, show n + l + 1 = (l + 1) + n by ring, pow_add, mul_inv]
  ring

/-- Off the poles the value of a rational series is analytic. -/
theorem analyticAt_value (hc : IsAdapted c P K) {z : ℂ} (hz : z ∉ P) :
    AnalyticAt ℂ (RationalSeries.value c) z := by
  have hev : ∀ᶠ w in 𝓝 z, evalSeq c (resolvent P K w) = RationalSeries.value c w := by
    filter_upwards [P.finite_toSet.isClosed.isOpen_compl.mem_nhds hz] with w hw
    exact (hc.value_eq hw).symm
  refine AnalyticAt.congr ?_ hev
  simp only [evalSeq_resolvent]
  refine Finset.analyticAt_fun_sum _ fun p hp => Finset.analyticAt_fun_sum _ fun l _ => ?_
  exact (((analyticAt_id.sub analyticAt_const).pow _).inv
    (pow_ne_zero _ (sub_ne_zero.2 fun h => hz (by simp_all)))).smul analyticAt_const

/-- The value of a rational series is meromorphic. -/
theorem meromorphicAt_value (hc : IsAdapted c P K) (z : ℂ) :
    MeromorphicAt (RationalSeries.value c) z := by
  have hev : ∀ᶠ w in 𝓝[≠] z, evalSeq c (resolvent P K w) = RationalSeries.value c w := by
    filter_upwards [nhdsNE_le_cofinite z (P.finite_toSet.compl_mem_cofinite)] with w hw
    exact (hc.value_eq hw).symm
  refine MeromorphicAt.congr ?_ hev
  simp only [evalSeq_resolvent]
  refine MeromorphicAt.fun_sum fun p _ => MeromorphicAt.fun_sum fun l _ => ?_
  exact (((analyticAt_id.sub analyticAt_const).meromorphicAt.pow _).inv).smul
    (MeromorphicAt.const _ z)

end Module

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]

/-- **The logarithm of a geometrically bounded series is geometrically bounded.** -/
theorem norm_logCoeff_le {S : ℕ → R} {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hS : ∀ n, ‖S (n + 1)‖ ≤ C * ρ ^ (n + 1)) (n : ℕ) :
    ‖logCoeff S n‖ ≤ ((1 + C) * ρ) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [logCoeff]
    | succ n =>
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hgeom : C * ∑ m ∈ range (n + 1), (1 + C) ^ m = (1 + C) ^ (n + 1) - 1 := by
        have := geom_sum_mul (1 + C) (n + 1)
        linear_combination this
      rw [logCoeff, Fin.sum_univ_eq_sum_range
        (fun m => (m : ℂ) • (logCoeff S m * S (n + 1 - m))) (n + 1)]
      refine (norm_sub_le _ _).trans ?_
      have hterm : ∀ m ∈ range (n + 1), ‖(m : ℂ) • (logCoeff S m * S (n + 1 - m))‖ ≤
          ((n : ℝ) + 1) * (C * ρ ^ (n + 1) * (if m = 0 then 0 else (1 + C) ^ m)) := by
        intro m hm
        rw [mem_range] at hm
        rcases eq_or_ne m 0 with rfl | hm0
        · simp
        rw [norm_smul, norm_natCast, if_neg hm0]
        refine mul_le_mul (by exact_mod_cast hm.le) ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
          hn.le
        refine (mul_le_mul (ih m hm) (?_ : _ ≤ C * ρ ^ (n + 1 - m)) (norm_nonneg _)
          (by positivity)).trans (le_of_eq ?_)
        · rw [show n + 1 - m = n - m + 1 by omega]
          exact hS _
        · rw [mul_pow, show ρ ^ (n + 1) = ρ ^ m * ρ ^ (n + 1 - m) by rw [← pow_add]; congr 1; omega]
          ring
      calc ‖S (n + 1)‖ + ‖((n : ℂ) + 1)⁻¹ •
            ∑ m ∈ range (n + 1), (m : ℂ) • (logCoeff S m * S (n + 1 - m))‖
          ≤ C * ρ ^ (n + 1) + ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1) *
              (C * ρ ^ (n + 1) * ∑ m ∈ range (n + 1), if m = 0 then 0 else (1 + C) ^ m)) := by
            refine add_le_add (hS n) ?_
            rw [norm_smul, norm_inv, ← Nat.cast_add_one, norm_natCast, Nat.cast_add_one]
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((sum_le_sum hterm).trans
              (le_of_eq ?_))) (by positivity)
            simp only [mul_sum]
        _ = ρ ^ (n + 1) * ((1 + C) ^ (n + 1) - 1) := by
            rw [inv_mul_cancel_left₀ hn.ne', ← hgeom, sum_range_succ' _ n,
              sum_range_succ' (fun m => (1 + C) ^ m) n]
            simp only [Nat.succ_ne_zero, if_false, if_true, pow_zero]
            ring
        _ ≤ ((1 + C) * ρ) ^ (n + 1) := by
            rw [mul_pow]
            nlinarith [pow_nonneg hρ (n + 1)]

variable {e : ℕ → R}

/-- The rational function with expansion `exp (∑ e m u ^ (-m))` at infinity. -/
def ratExpVal (e : ℕ → R) (z : ℂ) : R :=
  1 + RationalSeries.value (fun n => QuantumAffine.expCoeff e (n + 1)) z

/-- **A sequence with rational exponential grows at most geometrically.** -/
theorem IsRationalExp.exists_norm_le (h : IsRationalExp e) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 1 ≤ ρ ∧ ∀ m, ‖e m‖ ≤ C * ρ ^ m := by
  obtain ⟨C, σ, hC, hσ, hc⟩ := exists_norm_le_of_isGeneratingPoly h
  refine ⟨max 1 ‖e 0‖, (1 + C) * σ, le_max_of_le_left zero_le_one,
    one_le_mul_of_one_le_of_one_le (by linarith) hσ, fun m => ?_⟩
  rcases m with _ | m
  · simp
  rw [← logCoeff_expCoeff e m]
  refine (norm_logCoeff_le hC (by linarith) (fun n => (hc n).trans ?_) (m + 1)).trans
    (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hσ n.le_succ) hC

/-- Finitely many points contain the singularities of the value. -/
theorem IsRationalExp.exists_finset_analyticAt (h : IsRationalExp e) :
    ∃ P : Finset ℂ, ∀ z ∉ P, AnalyticAt ℂ (ratExpVal e) z := by
  obtain ⟨P, K, hP, -⟩ := exists_isAdapted h
  exact ⟨P, fun z hz => analyticAt_const.fun_add (analyticAt_value hP hz)⟩

/-- The value is meromorphic everywhere. -/
theorem IsRationalExp.meromorphicAt_ratExpVal (h : IsRationalExp e) (z : ℂ) :
    MeromorphicAt (ratExpVal e) z := by
  obtain ⟨P, K, hP, -⟩ := exists_isAdapted h
  exact (MeromorphicAt.const 1 z).fun_add (meromorphicAt_value hP z)

omit [NormedAlgebra ℂ R] in
/-- The coefficients of the powers of a geometrically bounded series without constant term. -/
private theorem norm_coeff_pow_le {F : PowerSeries R} (hF0 : PowerSeries.coeff 0 F = 0) {C ρ : ℝ}
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hF : ∀ m, ‖PowerSeries.coeff m F‖ ≤ C * ρ ^ m) (l n : ℕ) :
    ‖PowerSeries.coeff n (F ^ l)‖ ≤ ‖(1 : R)‖ * C ^ l * (2 * ρ) ^ n := by
  induction l generalizing n with
  | zero =>
    rw [pow_zero, pow_zero, mul_one, PowerSeries.coeff_one]
    split_ifs with hn
    · simp [hn]
    · simp only [norm_zero]; positivity
  | succ l ih =>
    rw [pow_succ', PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ', hF0, zero_mul, add_zero]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ range n, ‖PowerSeries.coeff (i + 1) F * PowerSeries.coeff (n - (i + 1)) (F ^ l)‖
        ≤ ∑ i ∈ range n, ‖(1 : R)‖ * C ^ (l + 1) * (2 * ρ) ^ n * ((1 / 2) * (1 / 2) ^ i) := by
          refine sum_le_sum fun i hi => (norm_mul_le _ _).trans ?_
          refine (mul_le_mul (hF _) (ih _) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
          have hn : (2 * ρ) ^ n * ((1 / 2) * (1 / 2) ^ i) =
              ρ ^ (i + 1) * (2 * ρ) ^ (n - (i + 1)) := by
            have e1 : (2 * ρ) ^ n = (2 * ρ) ^ (i + 1) * (2 * ρ) ^ (n - (i + 1)) := by
              rw [← pow_add, Nat.add_sub_cancel' (mem_range.1 hi)]
            have e2 : (2 : ℝ) ^ (i + 1) * (1 / 2) ^ (i + 1) = 1 := by
              rw [← mul_pow]; norm_num
            rw [e1, mul_pow, ← pow_succ' (1 / 2 : ℝ) i]
            linear_combination (ρ ^ (i + 1) * (2 * ρ) ^ (n - (i + 1))) * e2
          linear_combination (-(‖(1 : R)‖ * C ^ (l + 1))) * hn
      _ ≤ ‖(1 : R)‖ * C ^ (l + 1) * (2 * ρ) ^ n := by
          rw [← mul_sum, ← mul_sum]
          refine mul_le_of_le_one_right (by positivity) ?_
          linarith [sum_geometric_two_le n]

variable [CompleteSpace R]

/-- Powers of an absolutely convergent series without constant term. -/
private theorem tsum_pow {F : PowerSeries R} (hF0 : PowerSeries.coeff 0 F = 0) {C ρ : ℝ}
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hF : ∀ m, ‖PowerSeries.coeff m F‖ ≤ C * ρ ^ m) {x : ℂ}
    (hx : 2 * ρ * ‖x‖ < 1) (l : ℕ) :
    (∑' m, x ^ m • PowerSeries.coeff m F) ^ l = ∑' n, x ^ n • PowerSeries.coeff n (F ^ l) := by
  have hsum : ∀ l, Summable fun n => ‖x ^ n • PowerSeries.coeff n (F ^ l)‖ := fun l => by
    refine .of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (by positivity) hx).mul_left (‖(1 : R)‖ * C ^ l))
    rw [norm_smul, norm_pow, mul_pow _ ‖x‖]
    nlinarith [mul_le_mul_of_nonneg_left (norm_coeff_pow_le hF0 hC hρ hF l n)
      (pow_nonneg (norm_nonneg x) n)]
  induction l with
  | zero =>
    rw [pow_zero, pow_zero, tsum_eq_single 0 fun n hn => by simp [PowerSeries.coeff_one, hn]]
    simp
  | succ l ih =>
    have h1 := hsum 1
    rw [pow_one] at h1
    rw [pow_succ', ih, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm h1 (hsum l)]
    refine tsum_congr fun n => ?_
    rw [pow_succ', PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [smul_mul_smul_comm, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hk))]

/-- The exponential of an absolutely convergent series. -/
theorem hasSum_exp {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (he : ∀ m, ‖e m‖ ≤ C * ρ ^ m) {x : ℂ}
    (hx : 2 * ρ * ‖x‖ < 1) :
    HasSum (fun n => x ^ n • QuantumAffine.expCoeff e n)
      (NormedSpace.exp (∑' m, x ^ (m + 1) • e (m + 1))) := by
  set F : PowerSeries R := PowerSeries.mk fun m => if m = 0 then 0 else e m with hF
  have hF0 : PowerSeries.coeff 0 F = 0 := by simp [hF]
  have hFb : ∀ m, ‖PowerSeries.coeff m F‖ ≤ C * ρ ^ m := fun m => by
    rcases m with _ | m
    · simpa [hF] using hC
    · simpa [hF] using he (m + 1)
  set f : ℕ → ℕ → R := fun l n => (l.factorial : ℂ)⁻¹ • (x ^ n • PowerSeries.coeff n (F ^ l))
  have hf : Summable (Function.uncurry f) := by
    refine .of_norm_bounded ((Real.summable_pow_div_factorial C).mul_of_nonneg
      ((summable_geometric_of_lt_one (by positivity) hx).mul_left ‖(1 : R)‖)
      (fun l => by positivity) (fun n => by positivity)) fun ⟨l, n⟩ => ?_
    simp only [Function.uncurry_apply_pair, f, norm_smul, norm_inv, norm_natCast, norm_pow]
    rw [div_eq_inv_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left (norm_coeff_pow_le hF0 hC hρ hFb l n)
      (by positivity)).trans (le_of_eq ?_)
    rw [mul_pow _ ‖x‖]
    ring
  have ha : ∑' m, x ^ m • PowerSeries.coeff m F = ∑' m, x ^ (m + 1) • e (m + 1) := by
    have hs : Summable fun m => x ^ m • PowerSeries.coeff m F := by
      refine .of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hx).mul_left C)
        fun m => ?_
      rw [norm_smul, norm_pow, mul_pow _ ‖x‖]
      refine (mul_le_mul_of_nonneg_left (hFb m) (by positivity)).trans ?_
      rw [mul_comm (‖x‖ ^ m)]
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ (by linarith : ρ ≤ 2 * ρ) m)
        (mul_nonneg hC (pow_nonneg (norm_nonneg x) m))]
    rw [hs.tsum_eq_zero_add, hF0, smul_zero, zero_add]
    exact tsum_congr fun m => by simp [hF]
  have hfn : ∀ n, ∑' l, f l n = x ^ n • QuantumAffine.expCoeff e n := fun n => by
    rw [tsum_eq_sum (s := range (n + 1)) fun l hl => ?_]
    · simp only [f, QuantumAffine.expCoeff, ← hF, smul_sum, smul_comm (x ^ n)]
    · have : PowerSeries.coeff n (F ^ l) = 0 := PowerSeries.X_pow_dvd_iff.1
        (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2
          (by rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply])) l) n (by simpa using hl)
      simp [f, this]
  have hexp : NormedSpace.exp (∑' m, x ^ (m + 1) • e (m + 1)) = ∑' l, ∑' n, f l n := by
    rw [NormedSpace.exp_eq_tsum ℂ, ← ha]
    refine tsum_congr fun l => ?_
    rw [tsum_pow hF0 hC hρ hFb hx l, ← tsum_const_smul'']
  rw [hexp, ← hf.tsum_comm]
  simp only [← hfn]
  exact (Summable.hasSum (hf.prod_symm.prod))

namespace IsRationalExp

/-- **For large `z` the value is the exponential of the series.** -/
theorem ratExpVal_eq_exp (h : IsRationalExp e) :
    ∃ r : ℝ, ∀ z : ℂ, r < ‖z‖ →
      ratExpVal e z = NormedSpace.exp (∑' m, (z ^ (m + 1))⁻¹ • e (m + 1)) := by
  obtain ⟨P, K, hP, -⟩ := exists_isAdapted h
  obtain ⟨C, ρ, hC, hρ, he⟩ := h.exists_norm_le
  refine ⟨(∑ p ∈ P, ‖p‖) + 2 * ρ, fun z hz => ?_⟩
  have hsum : 0 ≤ ∑ p ∈ P, ‖p‖ := by positivity
  have hzP : ∀ p ∈ P, ‖p‖ < ‖z‖ := fun p hp =>
    (single_le_sum (fun q _ => norm_nonneg q) hp).trans_lt (by linarith)
  have hx : 2 * ρ * ‖z⁻¹‖ < 1 := by
    rw [norm_inv, ← div_eq_mul_inv, div_lt_one (by linarith)]
    linarith
  have h1 := hasSum_exp hC (by linarith) he hx
  simp only [← inv_pow] at *
  rw [ratExpVal, ← h1.tsum_eq, h1.summable.tsum_eq_zero_add,
    ← (hasSum_value hP hzP).tsum_eq]
  simp [inv_pow, QuantumAffine.expCoeff]

variable [FiniteDimensional ℂ R]

/-- **Off a finite set the value is an analytic unit, inverse to that of the opposite
sequence.** -/
theorem exists_finset_ratExpVal_mul_neg (h : IsRationalExp e) :
    ∃ F : Finset ℂ, ∀ z ∉ F, AnalyticAt ℂ (ratExpVal e) z ∧
      ratExpVal e z * ratExpVal (-e) z = 1 := by
  classical
  obtain ⟨P, hP⟩ := h.exists_finset_analyticAt
  obtain ⟨Q, hQ⟩ := h.neg.exists_finset_analyticAt
  obtain ⟨r, hr⟩ := h.ratExpVal_eq_exp
  obtain ⟨r', hr'⟩ := h.neg.ratExpVal_eq_exp
  let : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  refine ⟨P ∪ Q, fun z hz => ⟨hP z fun hzP => hz (mem_union_left _ hzP), ?_⟩⟩
  set U : Set ℂ := ((P ∪ Q : Finset ℂ) : Set ℂ)ᶜ
  have hU : IsPreconnected U :=
    ((P ∪ Q).finite_toSet.countable.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, max (max r r') (∑ p ∈ P ∪ Q, ‖p‖) < ‖z₀‖ :=
    NormedField.exists_lt_norm ℂ _
  simp only [max_lt_iff] at hz₀
  have han : AnalyticOnNhd ℂ (fun w => ratExpVal e w * ratExpVal (-e) w) U := fun w hw =>
    (hP w fun hp => hw (by simp [hp])).mul (hQ w fun hq => hw (by simp [hq]))
  refine han.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const) hU (z₀ := z₀) ?_ ?_ hz
  · exact fun hmem => absurd
      (single_le_sum (fun q _ => norm_nonneg q) (Finset.mem_coe.1 hmem)) (not_le.2 hz₀.2)
  · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz₀.1.1,
      (isOpen_lt continuous_const continuous_norm).mem_nhds hz₀.1.2] with w hw hw'
    rw [hr w hw, hr' w hw', ← NormedSpace.exp_add_of_commute (Commute.all _ _)]
    simp [tsum_neg]

/-- Off a finite set the value is a unit. -/
theorem exists_finset_isUnit_ratExpVal (h : IsRationalExp e) :
    ∃ F : Finset ℂ, ∀ z ∉ F, AnalyticAt ℂ (ratExpVal e) z ∧ IsUnit (ratExpVal e z) := by
  obtain ⟨F, hF⟩ := h.exists_finset_ratExpVal_mul_neg
  exact ⟨F, fun z hz => ⟨(hF z hz).1, IsUnit.of_mul_eq_one _ (hF z hz).2⟩⟩

end IsRationalExp

end QuantumGroup.GTL
