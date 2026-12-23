/-
Series in inverse powers and their Taylor coefficients.
-/
import Canon.Lemmas.QuantumGroup.GTL.Exchange
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Series in inverse powers

For coefficients `t` of at most geometric growth `r ^ q` the series `∑ t q / y ^ (q + 1)` is
analytic for `r < ‖y‖`; its Taylor coefficients are the series with binomial coefficients, and
they tend to zero at infinity.

## Main definitions

* `QuantumGroup.GTL.logVal t y`

## Main results

* `QuantumGroup.GTL.jet_logVal`
* `QuantumGroup.GTL.tendsto_jet_logVal_cobounded`
-/

noncomputable section

open Filter Topology Finset

namespace QuantumGroup.GTL

/-- The Taylor coefficients of an inverse power. -/
theorem jet_inv_pow {p : ℂ} (hp : p ≠ 0) (k n : ℕ) :
    jet (fun z : ℂ => (z ^ k)⁻¹) p n =
      (-1) ^ n * ((k + n - 1).choose n : ℂ) * (p ^ (k + n))⁻¹ := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero, inv_one, jet_const]
    cases n with
    | zero => simp
    | succ n => simp
  | succ k ih =>
    have ha : AnalyticAt ℂ (fun z : ℂ => (z ^ (k + 1))⁻¹) p :=
      (analyticAt_id.pow (k + 1)).inv (pow_ne_zero _ hp)
    induction n with
    | zero => simp
    | succ n ihn =>
      have hev : (fun z : ℂ => (z - 0) • (z ^ (k + 1))⁻¹) =ᶠ[𝓝 p] fun z => (z ^ k)⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds hp] with z hz
        simp only [sub_zero, smul_eq_mul]
        rw [pow_succ, mul_inv, mul_left_comm, mul_inv_cancel₀ hz, mul_one]
      have h := (jet_sub_smul ha 0 (n + 1)).symm.trans ((jet_congr hev _).trans (ih (n + 1)))
      rw [sub_zero, if_neg n.succ_ne_zero, Nat.add_sub_cancel, smul_eq_mul, ihn] at h
      refine mul_left_cancel₀ hp ((eq_sub_of_add_eq h).trans ?_)
      rw [show k + (n + 1) - 1 = k + n by omega, show k + 1 + n - 1 = k + n by omega,
        show k + 1 + (n + 1) - 1 = k + n + 1 by omega, Nat.choose_succ_succ' (k + n) n,
        show k + 1 + n = k + n + 1 by omega, show k + (n + 1) = k + n + 1 by omega,
        show k + 1 + (n + 1) = k + n + 1 + 1 by omega, pow_succ' p (k + n + 1), mul_inv]
      push_cast
      field_simp
      ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The series `∑ t q / y ^ (q + 1)`. -/
def logVal (t : ℕ → E) (y : ℂ) : E :=
  ∑' q : ℕ, (y ^ (q + 1))⁻¹ • t q

variable {t : ℕ → E} {D r : ℝ}

omit [NormedSpace ℂ E] in
/-- A bound on coefficients of geometric growth has a non-negative constant. -/
theorem nonneg_of_norm_le_mul_pow (ht : ∀ q, ‖t q‖ ≤ D * r ^ q) : 0 ≤ D := by
  simpa using (norm_nonneg _).trans (ht 0)

/-- The terms of the series are geometrically bounded away from the disc. -/
theorem norm_inv_pow_smul_le (ht : ∀ q, ‖t q‖ ≤ D * r ^ q) {ρ : ℝ} (hρ : 0 < ρ)
    {y : ℂ} (hy : ρ ≤ ‖y‖) (m q : ℕ) :
    ‖(y ^ (q + m))⁻¹ • t q‖ ≤ D * (ρ ^ m)⁻¹ * (r / ρ) ^ q := by
  have hD := nonneg_of_norm_le_mul_pow ht
  rw [norm_smul, norm_inv, norm_pow]
  refine (mul_le_mul (inv_anti₀ (pow_pos hρ _) (pow_le_pow_left₀ hρ.le hy _)) (ht q)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_add, mul_inv, div_pow]
  ring

variable [CompleteSpace E]

/-- The partial sums converge locally uniformly outside the disc. -/
theorem tendstoLocallyUniformlyOn_logVal (hr : 0 < r) (ht : ∀ q, ‖t q‖ ≤ D * r ^ q) :
    TendstoLocallyUniformlyOn (fun N y => ∑ q ∈ range N, (y ^ (q + 1))⁻¹ • t q) (logVal t) atTop
      {y : ℂ | r < ‖y‖} := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro y₀ hy₀
  obtain ⟨ρ, h1, h2⟩ := exists_between (show r < ‖y₀‖ from hy₀)
  have hρ : 0 < ρ := hr.trans h1
  have hopen : IsOpen {y : ℂ | ρ < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hU : TendstoUniformlyOn (fun N y => ∑ q ∈ range N, (y ^ (q + 1))⁻¹ • t q) (logVal t)
      atTop {y : ℂ | ρ < ‖y‖} :=
    tendstoUniformlyOn_tsum_nat
      ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hρ).2 h1)).mul_left
        (D * (ρ ^ 1)⁻¹))
      fun q y hy => norm_inv_pow_smul_le ht hρ (le_of_lt hy) 1 q
  have h := (tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hU.tendstoLocallyUniformlyOn) y₀ h2
  rwa [nhdsWithin_eq_nhds.2 (hopen.mem_nhds h2), ← nhdsWithin_eq_nhds.2
    ((isOpen_lt continuous_const continuous_norm).mem_nhds hy₀)] at h

omit [CompleteSpace E] in
/-- The partial sums are analytic away from zero. -/
theorem analyticAt_partial_logVal (t : ℕ → E) {y : ℂ} (hy : y ≠ 0) (N : ℕ) :
    AnalyticAt ℂ (fun z : ℂ => ∑ q ∈ range N, (z ^ (q + 1))⁻¹ • t q) y :=
  Finset.analyticAt_fun_sum _ fun q _ =>
    ((analyticAt_id.pow (q + 1)).inv (pow_ne_zero _ hy)).fun_smul analyticAt_const

/-- The series is analytic outside the disc. -/
theorem analyticAt_logVal (hr : 0 < r) (ht : ∀ q, ‖t q‖ ≤ D * r ^ q) {y : ℂ} (hy : r < ‖y‖) :
    AnalyticAt ℂ (logVal t) y :=
  ((tendstoLocallyUniformlyOn_logVal hr ht).differentiableOn
    (Eventually.of_forall fun N _ hz => (analyticAt_partial_logVal t
      (norm_pos_iff.1 (hr.trans hz)) N).differentiableAt.differentiableWithinAt)
    (isOpen_lt continuous_const continuous_norm)).analyticAt
    ((isOpen_lt continuous_const continuous_norm).mem_nhds hy)

omit [CompleteSpace E] in
/-- The series of the `n`-th coefficient is absolutely summable. -/
theorem summable_norm_jet_terms (hr : 0 < r) (ht : ∀ q, ‖t q‖ ≤ D * r ^ q) {ρ : ℝ} (hρ : r < ρ)
    {y : ℂ} (hy : ρ ≤ ‖y‖) (n : ℕ) :
    Summable fun q => ‖((q + n).choose n : ℂ) • (y ^ (q + n + 1))⁻¹ • t q‖ := by
  have hρ0 : 0 < ρ := hr.trans hρ
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
    ((summable_choose_mul_geometric_of_norm_lt_one n (show ‖r / ρ‖ < 1 by
      rw [Real.norm_of_nonneg (by positivity), div_lt_one hρ0]; exact hρ)).mul_left
      (D * (ρ ^ (n + 1))⁻¹))
  rw [norm_smul, Complex.norm_natCast, add_assoc]
  refine (mul_le_mul_of_nonneg_left (norm_inv_pow_smul_le ht hρ0 hy (n + 1) q)
    (Nat.cast_nonneg _)).trans_eq ?_
  ring

/-- **The Taylor coefficients of the series.** -/
theorem jet_logVal (hr : 0 < r) (ht : ∀ q, ‖t q‖ ≤ D * r ^ q) {y : ℂ} (hy : r < ‖y‖) (n : ℕ) :
    jet (logVal t) y n =
      (-1 : ℂ) ^ n • ∑' q : ℕ, ((q + n).choose n : ℂ) • (y ^ (q + n + 1))⁻¹ • t q := by
  have hy0 : y ≠ 0 := norm_pos_iff.1 (hr.trans hy)
  have h := tendsto_jet (isOpen_lt continuous_const continuous_norm)
    (tendstoLocallyUniformlyOn_logVal hr ht)
    (fun N z hz => analyticAt_partial_logVal t (norm_pos_iff.1 (hr.trans hz)) N) hy n
  refine tendsto_nhds_unique h ?_
  refine (((summable_norm_jet_terms hr ht hy le_rfl n).of_norm.hasSum.tendsto_sum_nat).const_smul
    ((-1 : ℂ) ^ n)).congr fun N => ?_
  have hq : ∀ q : ℕ, AnalyticAt ℂ (fun z : ℂ => (z ^ (q + 1))⁻¹) y := fun q =>
    (analyticAt_id.pow (q + 1)).inv (pow_ne_zero _ hy0)
  rw [jet_sum _ (f := fun q z => (z ^ (q + 1))⁻¹ • t q) fun q _ =>
    (hq q).fun_smul analyticAt_const, smul_sum]
  refine sum_congr rfl fun q _ => ?_
  refine Eq.trans ?_ (jet_clm (ContinuousLinearMap.toSpanSingleton ℂ (t q))
    (hq q) n).symm
  rw [jet_inv_pow hy0, ContinuousLinearMap.toSpanSingleton_apply, smul_smul, smul_smul,
    show q + 1 + n - 1 = q + n by omega, show q + 1 + n = q + n + 1 by omega]

/-- **The coefficients decay at infinity.** -/
theorem exists_norm_jet_logVal_le (hr : 0 < r) (ht : ∀ q, ‖t q‖ ≤ D * r ^ q) (n : ℕ) :
    ∃ C Y : ℝ, ∀ y : ℂ, Y ≤ ‖y‖ → ‖jet (logVal t) y n‖ ≤ C * ‖y‖⁻¹ := by
  have hD := nonneg_of_norm_le_mul_pow ht
  refine ⟨D * ∑' q : ℕ, ((q + n).choose n : ℝ) * (1 / 2) ^ q, 2 * r + 1, fun y hy => ?_⟩
  have hy1 : 1 ≤ ‖y‖ := by linarith
  have hlt : r < ‖y‖ := by linarith
  have hsum := (summable_choose_mul_geometric_of_norm_lt_one n
    (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)).mul_left D |>.mul_right ‖y‖⁻¹
  rw [jet_logVal hr ht hlt, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    ← tsum_mul_left, ← tsum_mul_right]
  refine tsum_of_norm_bounded hsum.hasSum fun q => ?_
  rw [norm_smul, Complex.norm_natCast, add_assoc]
  refine (mul_le_mul_of_nonneg_left (norm_inv_pow_smul_le ht (hr.trans hlt) le_rfl (n + 1) q)
    (Nat.cast_nonneg _)).trans ?_
  have hu : r / ‖y‖ ≤ 1 / 2 := by
    rw [div_le_iff₀ (hr.trans hlt)]
    linarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left
    (inv_anti₀ (by linarith) (le_self_pow₀ hy1 n.succ_ne_zero)) hD)
    (pow_le_pow_left₀ (by positivity) hu q) (by positivity) (by positivity))
    (Nat.cast_nonneg _)).trans_eq ?_
  ring

/-- The coefficients tend to zero at infinity. -/
theorem tendsto_jet_logVal_cobounded (hr : 0 < r) (ht : ∀ q, ‖t q‖ ≤ D * r ^ q) (n : ℕ) :
    Tendsto (fun y => jet (logVal t) y n) (Bornology.cobounded ℂ) (𝓝 0) := by
  obtain ⟨C, Y, hC⟩ := exists_norm_jet_logVal_le hr ht n
  refine squeeze_zero_norm' ((tendsto_norm_cobounded_atTop.eventually
    (eventually_ge_atTop Y)).mono hC) ?_
  simpa using (tendsto_norm_cobounded_atTop.inv_tendsto_atTop).const_mul C

end QuantumGroup.GTL
