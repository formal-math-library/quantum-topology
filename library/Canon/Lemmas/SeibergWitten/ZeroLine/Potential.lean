/-
The potential of the solution along a line of zeros.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Barrier
import Canon.Lemmas.SeibergWitten.PlaneVortex.Semilinear
import Canon.Lemmas.SeibergWitten.ZeroLine.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The potential of the solution along a line of zeros

Write `μ` for `|m|` and `q` for `1 / √(σ² + |z|²)`.  The function `(log (μ q) + c q / (2 μ)) / 2`
solves the equation for the potential up to an error of order `q`.  For a large constant `K` it
becomes a supersolution when `K q²` is added and a subsolution when `K q²` is subtracted.  So there
is a solution between them.  It is unique by the maximum principle, since the right side of the
equation grows with the potential.

## Main results

* `SeibergWitten.ZeroLine.exists_isPotential`: existence.
* `SeibergWitten.ZeroLine.IsPotential.eq`: uniqueness.
* `SeibergWitten.ZeroLine.IsPotential.eq_of_norm_eq`: the potential is radial.
* `SeibergWitten.ZeroLine.IsPotential.scale`: the potential for a multiple of the constants.
-/

open Filter InnerProductSpace Laplacian Real Set SeibergWitten.PlaneVortex Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ c : ℝ} {m : ℂ} {g g' : ℂ → ℝ}

/-- The Laplacian of a power of `s + |z|²`. -/
theorem laplacian_add_norm_sq_rpow {s : ℝ} (hs : 0 < s) (p : ℝ) (z : ℂ) :
    Δ (fun w : ℂ => (s + ‖w‖ ^ 2) ^ p) z = 4 * p ^ 2 * (s + ‖z‖ ^ 2) ^ (p - 1) -
      4 * p * (p - 1) * s * (s + ‖z‖ ^ 2) ^ (p - 2) := by
  have h0 (w : ℂ) : 0 < s + ‖w‖ ^ 2 := by positivity
  have h1 (q : ℝ) (w : ℂ) : HasFDerivAt (fun w : ℂ => (s + ‖w‖ ^ 2) ^ q)
      ((q * (s + ‖w‖ ^ 2) ^ (q - 1)) • (2 • innerSL ℝ) w) w :=
    ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_add s).rpow_const (.inl (h0 w).ne')
  have h2 : fderiv ℝ (fun w : ℂ => (s + ‖w‖ ^ 2) ^ p) =
      fun w => (p * (s + ‖w‖ ^ 2) ^ (p - 1)) • (2 • innerSL ℝ) w := funext fun w => (h1 p w).fderiv
  have h3 : HasFDerivAt (fun w : ℂ => (p * (s + ‖w‖ ^ 2) ^ (p - 1)) • (2 • innerSL ℝ) w) _ z :=
    ((h1 (p - 1) z).const_mul p).smul (2 • innerSL ℝ).hasFDerivAt
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, h2, h3.fderiv]
  have h4 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h6 (v : ℂ) : innerSL ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  have h7 : (s + ‖z‖ ^ 2) ^ (p - 1) = (s + ‖z‖ ^ 2) ^ (p - 2) * (s + ‖z‖ ^ 2) := by
    rw [← Real.rpow_add_one (h0 z).ne']; ring_nf
  have h8 : p - 1 - 1 = p - 2 := by ring
  simp [Complex.inner, h6, h8]
  rw [h7, h4]
  ring

/-- The Laplacian of a function of a multiple of the coordinate. -/
theorem laplacian_comp_mul (hg : ContDiff ℝ 2 g) (a z : ℂ) :
    Δ (fun w => g (a * w)) z = ‖a‖ ^ 2 * Δ g (a * z) := by
  have h1 (v : ℂ) : iteratedFDeriv ℝ 2 (fun w => g (a * w)) z ![v, v] =
      fderiv ℝ (fderiv ℝ g) (a * z) (a * v) (a * v) := by
    have h2 := (ContinuousLinearMap.mul ℝ ℂ a).iteratedFDeriv_comp_right hg z (i := 2) le_rfl
    have h3 := congrArg (· ![v, v]) h2
    simpa [iteratedFDeriv_two_apply, Function.comp_def] using h3
  have h2 : a * 1 = a.re • (1 : ℂ) + a.im • Complex.I := by simp
  have h3 : a * Complex.I = (-a.im) • (1 : ℂ) + a.re • Complex.I := by simp [Complex.ext_iff]
  have h4 : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, h1]
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, h2, h3, h4]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- The right side of the equation for the potential grows with the potential. -/
theorem four_mul_mul_sub_le (r μ : ℝ) {s t : ℝ} (hst : s ≤ t) :
    4 * (r * μ) * (t - s) ≤ (r ^ 2 * exp (2 * t) - μ ^ 2 * exp (-(2 * t))) -
      (r ^ 2 * exp (2 * s) - μ ^ 2 * exp (-(2 * s))) := by
  have h1 (x : ℝ) : HasDerivAt (fun x => r ^ 2 * exp (2 * x) - μ ^ 2 * exp (-(2 * x)) -
      4 * (r * μ) * x) (2 * (r * exp x - μ * exp (-x)) ^ 2) x := by
    have h2 := (hasDerivAt_id x).const_mul 2
    refine (((h2.exp.const_mul (r ^ 2)).sub (h2.neg.exp.const_mul (μ ^ 2))).sub
      ((hasDerivAt_id x).const_mul (4 * (r * μ)))).congr_deriv ?_
    have h3 : exp (2 * x) = exp x ^ 2 := by rw [sq, ← exp_add]; ring_nf
    have h4 : exp (-(2 * x)) = exp (-x) ^ 2 := by rw [sq, ← exp_add]; ring_nf
    have h5 : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    simp only [id, Pi.neg_apply, h3, h4]
    linear_combination 4 * (r * μ) * h5
  have h2 := monotone_of_hasDerivAt_nonneg h1 (fun x => by positivity) hst
  simp only at h2
  linarith

/-- The right side of the equation determines the potential. -/
theorem four_mul_mul_abs_sub_le (r μ s t : ℝ) :
    4 * (r * μ) * |t - s| ≤ |(r ^ 2 * exp (2 * t) - μ ^ 2 * exp (-(2 * t))) -
      (r ^ 2 * exp (2 * s) - μ ^ 2 * exp (-(2 * s)))| := by
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact (four_mul_mul_sub_le r μ h).trans (le_abs_self _)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm]
    exact (four_mul_mul_sub_le r μ h).trans (le_abs_self _)

/-- The function `q²` is a barrier for the linearised equation. -/
private theorem le_barrier {l q r σ : ℝ} (hσ : 0 < σ) (hl : 2 ≤ l * σ ^ 3) (hq : 0 < q)
    (hr0 : 0 ≤ r) (hr : q ^ 2 * (σ ^ 2 + r ^ 2) = 1) :
    q ≤ 8 * σ ^ 3 * (4 * l * r * q ^ 2 - (4 * q ^ 4 - 8 * σ ^ 2 * q ^ 6)) := by
  set u := r * q with hu
  set v := σ * q with hv
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 < v := by positivity
  have huv : u ^ 2 + v ^ 2 = 1 := by rw [← hr]; ring
  have hv1 : v ≤ 1 := by nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have h1 : 1 / 32 ≤ u + v ^ 5 := by
    rcases le_total (1 / 2) v with h | h
    · have : (1 / 2 : ℝ) ^ 5 ≤ v ^ 5 := by gcongr
      linarith
    · have : 0 < v ^ 5 := by positivity
      nlinarith
  have h2 : v ^ 3 * u ^ 2 ≤ u := by
    have : v ^ 3 ≤ 1 := pow_le_one₀ hv0.le hv1
    nlinarith [mul_le_mul_of_nonneg_left hu1 hu0]
  have h3 : 8 * σ ^ 3 * (4 * l * r * q ^ 2 - (4 * q ^ 4 - 8 * σ ^ 2 * q ^ 6)) =
      q * (32 * (l * σ ^ 3) * u - 32 * v ^ 3 * (u ^ 2 + v ^ 2) + 64 * v ^ 5) := by
    rw [huv]
    simp only [hu, hv]
    ring
  rw [h3]
  refine le_mul_of_one_le_right hq.le ?_
  nlinarith [mul_le_mul_of_nonneg_right hl hu0]

/-- The difference of the squares of the parts of the spinor for a potential near
`log (μ q) / 2`. -/
private theorem abs_sub_le {μ σ d K q r t : ℝ} (hμ : 0 < μ) (hq : 0 < q) (hq1 : q ≤ 1)
    (hr : q ^ 2 * (σ ^ 2 + r ^ 2) = 1) (ht : |t| ≤ K * q ^ 2) (hK : (|d| + 2 * K) * q ≤ 1) :
    |r ^ 2 * exp (2 * ((log μ + log q + d * q) / 2 + t)) -
      μ ^ 2 * exp (-(2 * ((log μ + log q + d * q) / 2 + t))) - 2 * μ * d| ≤
        μ * (4 * K + 2 * (|d| + 2 * K) ^ 2 + 3 * σ ^ 2) * q := by
  set y := d * q + 2 * t with hy
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((abs_nonneg t).trans ht) (pow_pos hq 2)
  have hy1 : |y| ≤ (|d| + 2 * K) * q := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hq, abs_two]
    nlinarith [mul_nonneg hK0 hq.le]
  have h1 := abs_exp_sub_one_sub_id_le (hy1.trans hK)
  have h2 := abs_exp_sub_one_sub_id_le ((abs_neg y).trans_le (hy1.trans hK))
  have h3 : exp y ≤ 3 := by
    have := abs_le.1 (hy1.trans hK)
    nlinarith [(abs_le.1 h1).2]
  have h4 : r ^ 2 * exp (2 * ((log μ + log q + d * q) / 2 + t)) -
      μ ^ 2 * exp (-(2 * ((log μ + log q + d * q) / 2 + t))) - 2 * μ * d =
        μ * ((4 * t + ((exp y - 1 - y) - (exp (-y) - 1 - -y))) / q) - μ * (σ ^ 2 * exp y * q) := by
    have h5 : 2 * ((log μ + log q + d * q) / 2 + t) = log μ + log q + y := by ring
    have h6 : r ^ 2 = 1 / q ^ 2 - σ ^ 2 := by field_simp; linarith
    have h7 : exp (log μ + log q) = μ * q := by rw [exp_add, exp_log hμ, exp_log hq]
    rw [h5, neg_add, exp_add _ y, exp_add _ (-y), exp_neg (log μ + log q), h7, h6]
    field_simp
    rw [hy]
    ring
  rw [h4]
  have h5 : |4 * t + ((exp y - 1 - y) - (exp (-y) - 1 - -y))| ≤
      (4 * K + 2 * (|d| + 2 * K) ^ 2) * q ^ 2 := by
    have h6 : y ^ 2 ≤ ((|d| + 2 * K) * q) ^ 2 := sq_le_sq' (abs_le.1 hy1).1 (abs_le.1 hy1).2
    refine (abs_add_le _ _).trans ((add_le_add_right (abs_sub _ _) _).trans ?_)
    rw [abs_mul, abs_of_pos (four_pos (α := ℝ))]
    rw [neg_sq] at h2
    nlinarith
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hμ, abs_div, abs_of_pos hq,
    abs_of_nonneg (show 0 ≤ σ ^ 2 * exp y * q by positivity), ← mul_add, mul_assoc μ, add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hμ.le
  · rw [div_le_iff₀ hq, mul_assoc, ← sq]
    exact h5
  · rw [mul_comm (3 : ℝ)]
    gcongr

/-- The constant for which adding or subtracting `K q²` gives a supersolution or a subsolution. -/
private theorem exists_const (hκ : 0 < κ) {μ σ d : ℝ} (hμ : 0 < μ) (hσ : 1 ≤ σ) (hd : |d| ≤ σ)
    (hl : 2 ≤ κ * μ * σ ^ 3) : ∃ K, 0 ≤ K ∧ ∀ q r t : ℝ, 0 < q → 0 ≤ r →
      q ^ 2 * (σ ^ 2 + r ^ 2) = 1 → t = (log μ + log q + d * q) / 2 →
        κ * (r ^ 2 * exp (2 * (t + -K * q ^ 2)) - μ ^ 2 * exp (-(2 * (t + -K * q ^ 2))) -
          2 * μ * d) ≤ -σ ^ 2 * q ^ 4 + d / 2 * (q ^ 3 - 3 * σ ^ 2 * q ^ 5) +
            -K * (4 * q ^ 4 - 8 * σ ^ 2 * q ^ 6) ∧
        -σ ^ 2 * q ^ 4 + d / 2 * (q ^ 3 - 3 * σ ^ 2 * q ^ 5) +
          K * (4 * q ^ 4 - 8 * σ ^ 2 * q ^ 6) ≤ κ * (r ^ 2 * exp (2 * (t + K * q ^ 2)) -
            μ ^ 2 * exp (-(2 * (t + K * q ^ 2))) - 2 * μ * d) := by
  set M := κ * (μ * (2 * d ^ 2 + 3 * σ ^ 2)) + σ ^ 2 + |d| / 2 * (1 + 3 * σ ^ 2)
  have hM : 0 ≤ M := by positivity
  refine ⟨8 * σ ^ 3 * M, by positivity, fun q r t hq hr0 hr ht => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (le_barrier (by positivity) hl hq hr0 hr) hM
  have hqσ : q * σ ≤ 1 := by
    refine (sq_le_one_iff₀ (by positivity)).1 ?_
    nlinarith [mul_nonneg (sq_nonneg q) (sq_nonneg r)]
  have hq1 : q ≤ 1 := (le_mul_of_one_le_right hq.le hσ).trans hqσ
  have h2 := abs_le.1 (abs_sub_le (d := d) (K := 0) (t := 0) hμ hq hq1 hr (by simp) (by
    rw [mul_zero, add_zero, mul_comm]
    exact (mul_le_mul_of_nonneg_left hd hq.le).trans hqσ))
  rw [← ht, add_zero] at h2
  have h3 (n : ℕ) (hn : n ≠ 0) : q ^ n ≤ q := pow_le_of_le_one hq.le hq1 hn
  have h4 : |-σ ^ 2 * q ^ 4 + d / 2 * (q ^ 3 - 3 * σ ^ 2 * q ^ 5)| ≤
      (σ ^ 2 + |d| / 2 * (1 + 3 * σ ^ 2)) * q := by
    have h5 : |q ^ 3 - 3 * σ ^ 2 * q ^ 5| ≤ (1 + 3 * σ ^ 2) * q := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos (by positivity), abs_of_nonneg (by positivity), add_mul, one_mul]
      gcongr
      exacts [h3 3 (by norm_num), h3 5 (by norm_num)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg σ), abs_div, abs_two,
      abs_of_pos (pow_pos hq 4), add_mul, mul_assoc (|d| / 2)]
    gcongr
    exact h3 4 (by norm_num)
  have h5 := abs_le.1 h4
  set K := 8 * σ ^ 3 * M
  have hK : 0 ≤ K * q ^ 2 := by positivity
  have h6 := mul_le_mul_of_nonneg_left
    (four_mul_mul_sub_le r μ (s := t + -K * q ^ 2) (t := t) (by linarith)) hκ.le
  have h7 := mul_le_mul_of_nonneg_left
    (four_mul_mul_sub_le r μ (s := t) (t := t + K * q ^ 2) (by linarith)) hκ.le
  have h8 := mul_le_mul_of_nonneg_left h2.1 hκ.le
  have h9 := mul_le_mul_of_nonneg_left h2.2 hκ.le
  rw [mul_zero, zero_add, mul_zero, add_zero, sq_abs] at h8 h9
  have h10 : M * q = κ * (μ * (2 * d ^ 2 + 3 * σ ^ 2) * q) +
    (σ ^ 2 + |d| / 2 * (1 + 3 * σ ^ 2)) * q := by ring
  have h11 : M * (8 * σ ^ 3 * (4 * (κ * μ) * r * q ^ 2 - (4 * q ^ 4 - 8 * σ ^ 2 * q ^ 6))) =
    κ * (4 * (r * μ) * (K * q ^ 2)) - K * (4 * q ^ 4 - 8 * σ ^ 2 * q ^ 6) := by ring
  rw [h10, h11] at h1
  constructor <;> linarith

/-- The function `1 / √(σ² + |z|²)` and some Laplacians. -/
theorem exists_profile {σ : ℝ} (hσ : 0 < σ) : ∃ q : ℂ → ℝ, ContDiff ℝ ∞ q ∧
    Tendsto q (cocompact ℂ) (𝓝 0) ∧ ∀ z, 0 < q z ∧ q z ^ 2 * (σ ^ 2 + ‖z‖ ^ 2) = 1 ∧
      Δ (fun w => log (q w)) z = -2 * σ ^ 2 * q z ^ 4 ∧ Δ q z = q z ^ 3 - 3 * σ ^ 2 * q z ^ 5 ∧
        Δ (fun w => q w ^ 2) z = 4 * q z ^ 4 - 8 * σ ^ 2 * q z ^ 6 := by
  have hs : 0 < σ ^ 2 := by positivity
  have hN (z : ℂ) : 0 < σ ^ 2 + ‖z‖ ^ 2 := by positivity
  have hNs : ContDiff ℝ ∞ fun z : ℂ => σ ^ 2 + ‖z‖ ^ 2 := contDiff_const.add (contDiff_norm_sq ℝ)
  have hq (z : ℂ) (n : ℕ) :
      ((σ ^ 2 + ‖z‖ ^ 2) ^ (-(1 / 2) : ℝ)) ^ n = (σ ^ 2 + ‖z‖ ^ 2) ^ (-(n / 2) : ℝ) := by
    rw [← rpow_natCast, ← rpow_mul (hN z).le]
    ring_nf
  refine ⟨fun z => (σ ^ 2 + ‖z‖ ^ 2) ^ (-(1 / 2) : ℝ), hNs.rpow_const_of_ne fun z => (hN z).ne',
    (tendsto_rpow_neg_atTop one_half_pos).comp (tendsto_atTop_add_const_left _ _
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop)), fun z =>
    ⟨rpow_pos_of_pos (hN z) _, ?_, ?_, ?_, ?_⟩⟩
  · rw [hq]
    norm_num [rpow_neg_one, (hN z).ne']
  · have h1 : ContDiff ℝ 2 fun w : ℂ => log (σ ^ 2 + ‖w‖ ^ 2) :=
      contDiff_infty.1 (hNs.log fun z => (hN z).ne') 2
    simp_rw [fun w => log_rpow (hN w), hq]
    refine (laplacian_smul (-(1 / 2) : ℝ) h1.contDiffAt).trans ?_
    rw [laplacian_log_add_norm_sq hs]
    norm_num [rpow_neg (hN z).le]
    ring
  · have h4 := laplacian_add_norm_sq_rpow hs (-(1 / 2)) z
    simp only [hq]
    norm_num at h4 ⊢
    exact h4
  · have h4 := laplacian_add_norm_sq_rpow hs (-1) z
    simp only [hq]
    norm_num at h4 ⊢
    exact h4

/-- The Laplacian is linear. -/
private theorem laplacian_add_mul {f h : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h) (t : ℝ)
    (z : ℂ) : Δ (fun w => f w + t * h w) z = Δ f z + t * Δ h z :=
  (hf.contDiffAt.laplacian_add (hh.contDiffAt.const_smul t)).trans
    (congrArg _ (laplacian_smul t hh.contDiffAt))

/-- **Existence of the potential**. -/
theorem exists_isPotential (hκ : 0 < κ) (hm : m ≠ 0) (c : ℝ) : ∃ g, IsPotential κ c m g := by
  have hμ : 0 < ‖m‖ := norm_pos_iff.2 hm
  obtain ⟨d, rfl⟩ : ∃ d, c = 2 * ‖m‖ * d := ⟨c / (2 * ‖m‖), by field_simp⟩
  have h1 : 0 < 2 / (κ * ‖m‖) := by positivity
  set σ := 1 + |d| + 2 / (κ * ‖m‖)
  have hσ : 1 ≤ σ := by linarith [abs_nonneg d]
  have hl : 2 ≤ κ * ‖m‖ * σ ^ 3 := by
    have h2 : 2 / (κ * ‖m‖) ≤ σ ^ 3 :=
      (le_self_pow₀ hσ three_ne_zero).trans' (by linarith [abs_nonneg d])
    rwa [div_le_iff₀' (by positivity)] at h2
  obtain ⟨q, hq, hlim, hqz⟩ := exists_profile (zero_lt_one.trans_le hσ)
  obtain ⟨K, hK, hKz⟩ := exists_const hκ hμ hσ (d := d) (by linarith) hl
  generalize σ = σ at *
  let b (k : ℝ) (z : ℂ) : ℝ := (log ‖m‖ + log (q z) + d * q z) / 2 + k * q z ^ 2
  have hq2 : ContDiff ℝ 2 q := contDiff_infty.1 hq 2
  have hlog : ContDiff ℝ ∞ fun z => log (q z) := hq.log fun z => (hqz z).1.ne'
  have hb (k : ℝ) : ContDiff ℝ ∞ (b k) :=
    (((contDiff_const.add hlog).add (contDiff_const.mul hq)).div_const 2).add
      (contDiff_const.mul (hq.pow 2))
  have hΔb (k : ℝ) (z : ℂ) : Δ (b k) z = -σ ^ 2 * q z ^ 4 +
      d / 2 * (q z ^ 3 - 3 * σ ^ 2 * q z ^ 5) + k * (4 * q z ^ 4 - 8 * σ ^ 2 * q z ^ 6) := by
    have e : b k = fun z => log ‖m‖ / 2 + 1 / 2 * log (q z) + d / 2 * q z + k * q z ^ 2 := by
      ext z
      simp only [b]
      ring
    have h2 : ContDiff ℝ 2 fun z => log (q z) := contDiff_infty.1 hlog 2
    obtain ⟨-, -, h3, h4, h5⟩ := hqz z
    rw [e, laplacian_add_mul ((contDiff_const.add (contDiff_const.mul h2)).add
      (contDiff_const.mul hq2)) (hq2.pow 2), laplacian_add_mul (contDiff_const.add
      (contDiff_const.mul h2)) hq2, laplacian_add_mul contDiff_const h2, congrFun laplacian_const z,
      h3, h4, h5, Pi.zero_apply]
    ring
  have hq1 (z : ℂ) : q z ≤ 1 := by
    refine (sq_le_one_iff₀ (hqz z).1.le).1 ((le_mul_of_one_le_right (sq_nonneg _) ?_).trans_eq
      (hqz z).2.1)
    nlinarith [sq_nonneg ‖z‖]
  let F (p : ℂ × ℝ) : ℝ :=
    κ * (‖p.1‖ ^ 2 * exp (2 * p.2) - ‖m‖ ^ 2 * exp (-(2 * p.2)) - 2 * ‖m‖ * d)
  have hF : ContDiff ℝ ∞ F := by
    have h2 : ContDiff ℝ ∞ fun p : ℂ × ℝ => 2 * p.2 := contDiff_const.mul contDiff_snd
    exact contDiff_const.mul (((((contDiff_norm_sq ℝ).comp contDiff_fst).mul h2.exp).sub
      (contDiff_const.mul h2.neg.exp)).sub contDiff_const)
  obtain ⟨g, hg, hgb, hΔ⟩ := exists_laplacian_eq_between (C := 4) hF (hb (-K)) (hb K)
    (fun z => add_le_add_right (mul_le_mul_of_nonneg_right (neg_le_self hK) (sq_nonneg _)) _)
    (fun z => by
      have h2 : q z ^ 4 ≤ q z ^ 2 := pow_le_pow_of_le_one (hqz z).1.le (hq1 z) (by norm_num)
      have h3 : 0 ≤ σ ^ 2 * q z ^ 6 := by have := (hqz z).1; positivity
      rw [hΔb, hΔb]
      simp only [b]
      nlinarith)
    (fun z => by
      rw [hΔb]
      exact (hKz (q z) ‖z‖ _ (hqz z).1 (norm_nonneg z) (hqz z).2.1 rfl).1)
    (fun z => by
      rw [hΔb]
      exact (hKz (q z) ‖z‖ _ (hqz z).1 (norm_nonneg z) (hqz z).2.1 rfl).2)
  have hlim' (t : ℝ) : Tendsto (fun z => t * q z) (cocompact ℂ) (𝓝 0) := by
    simpa using hlim.const_mul t
  refine ⟨g, hg, hΔ, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun z =>
    norm_nonneg _) ?_ (hlim' (‖m‖ * (4 * K + 2 * (|d| + 2 * K) ^ 2 + 3 * σ ^ 2))))⟩
  filter_upwards [(hlim' (|d| + 2 * K)).eventually_le_const one_pos] with z hz
  have h2 := hgb z
  simp only [b, mem_Icc] at h2
  have h3 := abs_sub_le (d := d) (t := g z - (log ‖m‖ + log (q z) + d * q z) / 2) hμ (hqz z).1
    (hq1 z) (hqz z).2.1 (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩) hz
  rwa [add_sub_cancel] at h3

/-- Comparison of two potentials. -/
private theorem IsPotential.le (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g)
    (h' : IsPotential κ c m g') (z : ℂ) : g' z ≤ g z := by
  have hμ : 0 < ‖m‖ := norm_pos_iff.2 hm
  have h2 := contDiff_infty.1 h.contDiff 2
  have h2' := contDiff_infty.1 h'.contDiff 2
  refine sub_nonpos.1 (nonpos_of_laplacian_nonneg (h2'.sub h2) ?_ (fun w hw => ?_) z)
  · refine squeeze_zero_norm' ?_
      (by simpa using (h'.tendsto.sub h.tendsto).norm.div_const (4 * ‖m‖))
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with w hw
    rw [le_div_iff₀ (by positivity), norm_eq_abs]
    refine le_trans ?_ (four_mul_mul_abs_sub_le ‖w‖ ‖m‖ (g w) (g' w))
    rw [mul_comm]
    gcongr
    exact le_mul_of_one_le_left hμ.le hw
  · have h3 : Δ (fun w => g' w - g w) w = Δ g' w - Δ g w :=
      h2'.contDiffAt.laplacian_sub h2.contDiffAt
    have h4 := four_mul_mul_sub_le ‖w‖ ‖m‖ (sub_pos.1 hw).le
    have h5 : 0 ≤ 4 * (‖w‖ * ‖m‖) * (g' w - g w) := by positivity
    rw [h3, h'.laplacian_eq, h.laplacian_eq, ← mul_sub]
    exact mul_nonneg hκ.le (by linarith)

/-- **Uniqueness of the potential**. -/
theorem IsPotential.eq (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g)
    (h' : IsPotential κ c m g') : g' = g :=
  funext fun z => (h.le hκ hm h' z).antisymm (h'.le hκ hm h z)

/-- The potential in a multiple of the coordinate. -/
private theorem IsPotential.comp_mul (h : IsPotential κ c m g) {a : ℂ} (ha : a ≠ 0) :
    IsPotential κ (‖a‖ ^ 2 * c) (‖a‖ ^ 3 * m) fun z => g (a * z) + 2 * log ‖a‖ := by
  have h0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h1 (z : ℂ) : ‖z‖ ^ 2 * exp (2 * (g (a * z) + 2 * log ‖a‖)) -
      ‖(‖a‖ ^ 3 * m : ℂ)‖ ^ 2 * exp (-(2 * (g (a * z) + 2 * log ‖a‖))) =
        ‖a‖ ^ 2 * (‖a * z‖ ^ 2 * exp (2 * g (a * z)) - ‖m‖ ^ 2 * exp (-(2 * g (a * z)))) := by
    have h2 : 2 * (g (a * z) + 2 * log ‖a‖) = 2 * g (a * z) + (4 : ℕ) * log ‖a‖ := by
      push_cast
      ring
    rw [h2, neg_add, exp_add, exp_add, exp_neg (_ * log ‖a‖), exp_nat_mul, exp_log h0, norm_mul,
      norm_mul, norm_pow, Complex.norm_real, norm_norm]
    field_simp
  refine ⟨(h.contDiff.comp (contDiff_const.mul contDiff_id)).add contDiff_const, fun z => ?_, ?_⟩
  · have h2 : ContDiff ℝ 2 fun z => g (a * z) :=
      (contDiff_infty.1 h.contDiff 2).comp (contDiff_const.mul contDiff_id)
    have h3 : Δ (fun z => g (a * z) + 2 * log ‖a‖) z = Δ (fun z => g (a * z)) z + 0 :=
      (h2.contDiffAt.laplacian_add contDiffAt_const).trans
        (congrArg _ (congrFun laplacian_const z))
    rw [h3, h1, laplacian_comp_mul (contDiff_infty.1 h.contDiff 2), h.laplacian_eq]
    ring
  · simp_rw [h1]
    exact (h.tendsto.comp
      (Homeomorph.mulLeft₀ a ha).isClosedEmbedding.tendsto_cocompact).const_mul _

/-- The potential depends on the distance from zero only. -/
theorem IsPotential.eq_of_norm_eq (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g) {z w : ℂ}
    (hzw : ‖z‖ = ‖w‖) : g z = g w := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [norm_zero, eq_comm, norm_eq_zero] at hzw
    rw [hzw]
  have hw : w ≠ 0 := norm_ne_zero_iff.1 (hzw ▸ norm_ne_zero_iff.2 hz)
  have h1 : ‖w / z‖ = 1 := by rw [norm_div, hzw, div_self (norm_ne_zero_iff.2 hw)]
  have h2 := h.comp_mul (div_ne_zero hw hz)
  simp only [h1, one_pow, one_mul, log_one, mul_zero, add_zero, Complex.ofReal_one] at h2
  have h3 := congrFun (h.eq hκ hm h2) z
  simpa [hz] using h3.symm

/-- The potential for a multiple of the constants. -/
theorem IsPotential.scale (h : IsPotential κ c m g) {s : ℝ} (hs : 0 < s) :
    IsPotential κ (s ^ 2 * c) (s ^ 3 * m) fun z => g (s * z) + 2 * Real.log s := by
  simpa [abs_of_pos hs] using h.comp_mul (Complex.ofReal_ne_zero.2 hs.ne')

end SeibergWitten.ZeroLine
