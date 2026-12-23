/-
Evaluation of a line integral by the saddles in a band.
-/
import Canon.Lemmas.StateIntegral.Saddles
import Canon.Lemmas.Analysis.QuasiPeriodicLineIntegral
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Evaluation of a line integral by the saddles in a band

Let `s ^ 2 = MN`, `x = exp (2πsw/N)`, `y = exp (2πsw/M)` and let `f` be multiplied by the term of
index `1` of the state sum from the lower edge of the band `h ≤ s Im w ≤ h + 1` to the upper one.
Then `F = f G_{M,N}(x, y) / (1 - g(x ^ N))` satisfies `F(w) - F(w + i/s) = f(w)`, so the integral
of `f` along the lower edge is a sum of residues at the solutions of `g = 1` in the band.

## Main results

* `StateIntegral.exists_pairTerm_eq`: every term of the state sum by two summands of small index.
* `StateIntegral.tendsto_bandSum_zero`, `StateIntegral.exists_bound_bandSum`: the behaviour of
  the state sum at `w = 0` and at both ends of the band.
* `StateIntegral.integral_eq_finsum_saddles`: the evaluation.
-/

noncomputable section

open Complex Filter Topology MeasureTheory

namespace StateIntegral

variable {A B M N : ℕ} {P Q : ℤ} {s h : ℝ} {w : ℂ}

/-- The state sum along the band, at `x = exp (2πsw/N)` and `y = exp (2πsw/M)`. -/
def bandSum (A B M N : ℕ) (P Q : ℤ) (s : ℝ) (w : ℂ) : ℂ :=
  stateSum A B M N P Q (exp (2 * Real.pi * s * w / N)) (exp (2 * Real.pi * s * w / M))

/-- The `N`th power of `exp (2πsw/N)`. -/
theorem bandVar_pow (hN : 0 < N) (w : ℂ) :
    exp (2 * Real.pi * s * w / N) ^ N = exp (2 * Real.pi * s * w) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← exp_nat_mul]
  congr 1
  field_simp

/-- The variable `exp (2πsw/N)` after a translation by `i/s`. -/
theorem bandVar_add (hN : 0 < N) (hPQ : (M : ℤ) * P + N * Q = 1) (hs : s ≠ 0) (w : ℂ) :
    exp (2 * Real.pi * s * (w + I / s) / N) =
      exp (2 * Real.pi * s * w / N) * rootOfUnity M N ^ P := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  have hc : (M : ℂ) * P + N * Q = 1 := by exact_mod_cast hPQ
  rw [rootOfUnity, ← exp_int_mul, ← exp_add]
  refine exp_eq_exp_iff_exists_int.2 ⟨Q, ?_⟩
  field_simp
  linear_combination -I * hc

/-- The value `exp (2πsw)` after a translation by `i/s`. -/
theorem bandExp_add (hs : s ≠ 0) (w : ℂ) :
    exp (2 * Real.pi * s * (w + I / s)) = exp (2 * Real.pi * s * w) := by
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  refine exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
  field_simp
  ring

/-- Composition of the gluing function with a differentiable function avoiding `1`. -/
theorem differentiableAt_gluingFunction_comp {u : ℂ → ℂ} (hu : DifferentiableAt ℂ u w)
    (h1 : u w ≠ 1) : DifferentiableAt ℂ (fun v => gluingFunction A B (u v)) w :=
  (hu.fun_neg.fun_pow A).fun_div (((differentiableAt_const (1 : ℂ)).fun_sub hu).fun_pow B)
    (pow_ne_zero _ (sub_ne_zero.2 h1.symm))

/-- A summand of natural index composed with a differentiable function. -/
theorem differentiableAt_summand_natCast {u : ℂ → ℂ} {q : ℂ} (hu : DifferentiableAt ℂ u w) (n : ℕ)
    (h1 : ∀ j, j < n → u w * q ^ (j + 1) ≠ 1) :
    DifferentiableAt ℂ (fun v => summand A B (u v) q n) w := by
  simp only [summand_natCast]
  exact DifferentiableAt.fun_finsetProd fun j hj =>
    differentiableAt_gluingFunction_comp (hu.mul_const _) (h1 j (Finset.mem_range.1 hj))

/-- A summand composed with a differentiable function, off the `N`th roots of unity. -/
theorem differentiableAt_summand {u : ℂ → ℂ} {q : ℂ} (hq : q ^ N = 1) (hN : 0 < N)
    (hu : DifferentiableAt ℂ u w) (hw0 : u w ≠ 0) (hw : u w ^ N ≠ 1) (n : ℤ) :
    DifferentiableAt ℂ (fun v => summand A B (u v) q n) w := by
  have hne : ∀ j : ℤ, u w * q ^ j ≠ 1 := fun j hj => by
    refine hw ?_
    have := congrArg (· ^ N) hj
    simp only [mul_pow, one_pow, ← zpow_natCast (q ^ j), ← zpow_mul, mul_comm j] at this
    rw [zpow_mul, zpow_natCast q, hq, one_zpow, mul_one] at this
    exact this
  rcases n with k | k
  · exact differentiableAt_summand_natCast hu k fun j _ => by
      simpa [← zpow_natCast] using hne (j + 1 : ℕ)
  · simp only [summand]
    refine (DifferentiableAt.fun_finsetProd fun j _ =>
      differentiableAt_gluingFunction_comp (hu.mul_const _) (hne _)).fun_inv ?_
    exact Finset.prod_ne_zero_iff.2 fun j _ => gluingFunction_orbit_ne_zero hq hN hw0 hw _

/-- The state sum is holomorphic along the band off the zeros of `exp (2πsw) - 1`. -/
theorem differentiableAt_bandSum (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (hw : exp (2 * Real.pi * s * w) ≠ 1) :
    DifferentiableAt ℂ (bandSum A B M N P Q s) w := by
  unfold bandSum stateSum
  refine DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_mul ?_ ?_
  · exact differentiableAt_summand (u := fun v => exp (2 * Real.pi * s * v / N))
      (isPrimitiveRoot_rootOfUnity hN hMN).pow_eq_one hN
      (by fun_prop) (exp_ne_zero _) (by rwa [bandVar_pow hN]) _
  · exact differentiableAt_summand (u := fun v => exp (2 * Real.pi * s * v / M))
      (isPrimitiveRoot_rootOfUnity hM hMN.symm).pow_eq_one hM
      (by fun_prop) (exp_ne_zero _) (by rwa [bandVar_pow hM]) _

/-- For `0 ≤ k < MN` the term of index `k` of the state sum is a product of two summands of index
less than a period, divided by at most one power of `g(z)`. -/
theorem exists_pairTerm_eq (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (hPQ : (M : ℤ) * P + N * Q = 1) {k : ℕ} (hk : k < M * N) :
    ∃ n m e : ℕ, n < N ∧ m < M ∧ e ≤ 1 ∧ M * n + N * m = k + M * N * e ∧
      ∀ x y : ℂ, x ≠ 0 → y ≠ 0 → x ^ N = y ^ M → x ^ N ≠ 1 →
        pairTerm A B M N P Q x y k =
          summand A B x (rootOfUnity M N) n * summand A B y (rootOfUnity N M) m *
            (gluingFunction A B (x ^ N))⁻¹ ^ e := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg ((k : ℤ) * P) hN'.ne')
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg ((k : ℤ) * Q) hM'.ne')
  have hnN : n < N := by exact_mod_cast hn ▸ Int.emod_lt_of_pos _ hN'
  have hmM : m < M := by exact_mod_cast hm ▸ Int.emod_lt_of_pos _ hM'
  set e₁ := (k : ℤ) * P / N
  set e₂ := (k : ℤ) * Q / M
  have h1 : (k : ℤ) * P = n + N * e₁ := by rw [← hn, Int.emod_add_mul_ediv]
  have h2 : (k : ℤ) * Q = m + M * e₂ := by rw [← hm, Int.emod_add_mul_ediv]
  have hsum : (M : ℤ) * n + N * m + M * N * (e₁ + e₂) = k := by
    linear_combination (k : ℤ) * hPQ - (M : ℤ) * h1 - (N : ℤ) * h2
  have hn' : (n : ℤ) < N := by exact_mod_cast hnN
  have hm' : (m : ℤ) < M := by exact_mod_cast hmM
  have hk' : (k : ℤ) < M * N := by exact_mod_cast hk
  have hlo : -2 < e₁ + e₂ := by
    by_contra hcon
    nlinarith [mul_lt_mul_of_pos_left hn' hM', mul_lt_mul_of_pos_left hm' hN',
      mul_le_mul_of_nonneg_left (not_lt.1 hcon) (mul_pos hM' hN').le]
  have hhi : e₁ + e₂ ≤ 0 := by
    by_contra hcon
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ e₁ + e₂ by omega) (mul_pos hM' hN').le]
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hhi)
  have heq : e₁ + e₂ = -(e : ℤ) := by omega
  refine ⟨n, m, e, hnN, hmM, by omega, ?_, fun x y hx hy hz hz1 => ?_⟩
  · have : (M : ℤ) * n + N * m = k + M * N * e := by rw [heq] at hsum; linarith
    exact_mod_cast this
  · have hg : gluingFunction A B (x ^ N) ≠ 0 := gluingFunction_ne_zero (pow_ne_zero _ hx) hz1
    rw [pairTerm, h1, h2, summand_add_mul (isPrimitiveRoot_rootOfUnity hN hMN) hN hx hz1,
      summand_add_mul (isPrimitiveRoot_rootOfUnity hM hMN.symm) hM hy (hz ▸ hz1), ← hz,
      mul_mul_mul_comm, ← zpow_add₀ hg, heq, zpow_neg, zpow_natCast, inv_pow]

/-- At a point of the band other than `0`, away from its edges, `exp (2πsw) ≠ 1`. -/
theorem bandExp_ne_one (hs : s ≠ 0) (hw : w ≠ 0) (him : |s * w.im| < 1) :
    exp (2 * Real.pi * s * w) ≠ 1 := fun he =>
  hw (eq_of_exp_eq_of_abs_im_lt hs (by simp [he]) (by simpa using him))

/-- The state sum has a finite limit at `w = 0`. -/
theorem tendsto_bandSum_zero (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (hPQ : (M : ℤ) * P + N * Q = 1) (hs : s ≠ 0) :
    ∃ L, Tendsto (bandSum A B M N P Q s) (𝓝[≠] 0) (𝓝 L) := by
  choose! n m e hn hm _ _ hR using
    fun k (hk : k ∈ Finset.range (M * N)) =>
      exists_pairTerm_eq (A := A) (B := B) hM hN hMN hPQ (Finset.mem_range.1 hk)
  let T : ℕ → ℂ → ℂ := fun k w =>
    summand A B (exp (2 * Real.pi * s * w / N)) (rootOfUnity M N) (n k) *
      summand A B (exp (2 * Real.pi * s * w / M)) (rootOfUnity N M) (m k) *
        ((1 - exp (2 * Real.pi * s * w)) ^ B / (-exp (2 * Real.pi * s * w)) ^ A) ^ e k
  have hT : ∀ k ∈ Finset.range (M * N), ContinuousAt (T k) 0 := by
    intro k hk
    refine DifferentiableAt.continuousAt (𝕜 := ℂ) (DifferentiableAt.fun_mul (DifferentiableAt.fun_mul
      ?_ ?_) ?_)
    · refine differentiableAt_summand_natCast (u := fun v => exp (2 * Real.pi * s * v / N))
        (by fun_prop) _ fun j hj => ?_
      simpa using (isPrimitiveRoot_rootOfUnity hN hMN).pow_ne_one_of_pos_of_lt j.succ_ne_zero
        (by have := hn k hk; omega)
    · refine differentiableAt_summand_natCast (u := fun v => exp (2 * Real.pi * s * v / M))
        (by fun_prop) _ fun j hj => ?_
      simpa using (isPrimitiveRoot_rootOfUnity hM hMN.symm).pow_ne_one_of_pos_of_lt j.succ_ne_zero
        (by have := hm k hk; omega)
    · exact (DifferentiableAt.fun_div (c := fun v => (1 - exp (2 * Real.pi * s * v)) ^ B)
        (d := fun v => (-exp (2 * Real.pi * s * v)) ^ A) (by fun_prop) (by fun_prop)
        (pow_ne_zero _ (neg_ne_zero.2 (exp_ne_zero _)))).fun_pow _
  refine ⟨∑ k ∈ Finset.range (M * N), T k 0,
    ((tendsto_finsetSum _ fun k hk => (hT k hk).tendsto).mono_left nhdsWithin_le_nhds).congr' ?_⟩
  have hsmall : ∀ᶠ v in 𝓝 (0 : ℂ), |s * v.im| < 1 :=
    (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp))
  filter_upwards [nhdsWithin_le_nhds hsmall, self_mem_nhdsWithin] with v hv hv0
  have hz : exp (2 * Real.pi * s * v / N) ^ N ≠ 1 := by
    rw [bandVar_pow hN]; exact bandExp_ne_one hs hv0 hv
  rw [bandSum, stateSum_eq_sum_pairTerm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hR k hk _ _ (exp_ne_zero _) (exp_ne_zero _) (by rw [bandVar_pow hN, bandVar_pow hM]) hz,
    bandVar_pow hN, gluingFunction, inv_div]

/-- The gluing function and its inverse for small arguments. -/
theorem norm_gluingFunction_le_of_le {ξ : ℂ} (h : ‖ξ‖ ≤ 1 / 2) :
    ‖gluingFunction A B ξ‖ ≤ 2 ^ B * ‖ξ‖ ^ A ∧
      ‖(gluingFunction A B ξ)⁻¹‖ ≤ 2 ^ B / ‖ξ‖ ^ A := by
  have hlo : (1 / 2 : ℝ) ≤ ‖1 - ξ‖ := by
    have := norm_sub_norm_le (1 : ℂ) ξ
    rw [norm_one] at this
    linarith
  have hhi : ‖1 - ξ‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  simp only [gluingFunction, inv_div, norm_div, norm_pow, norm_neg]
  refine ⟨?_, by gcongr⟩
  calc ‖ξ‖ ^ A / ‖1 - ξ‖ ^ B ≤ ‖ξ‖ ^ A / (1 / 2) ^ B := by gcongr
    _ = 2 ^ B * ‖ξ‖ ^ A := by rw [one_div_pow, div_div_eq_mul_div, div_one, mul_comm]

/-- The gluing function and its inverse for large arguments. -/
theorem norm_gluingFunction_le_of_ge (hAB : A ≤ B) {ξ : ℂ} (h : 2 ≤ ‖ξ‖) :
    ‖gluingFunction A B ξ‖ ≤ 2 ^ B * (‖ξ‖⁻¹) ^ (B - A) ∧
      ‖(gluingFunction A B ξ)⁻¹‖ ≤ 2 ^ B / (‖ξ‖⁻¹) ^ (B - A) := by
  have hlo : ‖ξ‖ / 2 ≤ ‖1 - ξ‖ := by
    have := norm_sub_norm_le ξ 1
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hhi : ‖1 - ξ‖ ≤ 2 * ‖ξ‖ := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have h0 : 0 < ‖ξ‖ := by linarith
  have hB : ‖ξ‖ ^ B = ‖ξ‖ ^ A * ‖ξ‖ ^ (B - A) := by rw [← pow_add, Nat.add_sub_cancel' hAB]
  simp only [gluingFunction, inv_div, norm_div, norm_pow, norm_neg, inv_pow]
  constructor
  · calc ‖ξ‖ ^ A / ‖1 - ξ‖ ^ B ≤ ‖ξ‖ ^ A / (‖ξ‖ / 2) ^ B := by gcongr
      _ = 2 ^ B * (‖ξ‖ ^ (B - A))⁻¹ := by rw [div_pow, hB]; field_simp
  · calc ‖1 - ξ‖ ^ B / ‖ξ‖ ^ A ≤ (2 * ‖ξ‖) ^ B / ‖ξ‖ ^ A := by gcongr
      _ = 2 ^ B / (‖ξ‖ ^ (B - A))⁻¹ := by rw [mul_pow, hB]; field_simp

/-- A bound on a term of the state sum from bounds on the gluing function. -/
theorem norm_pairTerm_le (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (hPQ : (M : ℤ) * P + N * Q = 1) {k : ℕ} (hk : k < M * N) {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : x ^ N = y ^ M) (hz1 : x ^ N ≠ 1) {C a : ℝ} (hC : 1 ≤ C) (ha : 0 < a) (ha1 : a ≤ 1)
    (hgx : ∀ ξ : ℂ, ‖ξ‖ = ‖x‖ → ‖gluingFunction A B ξ‖ ≤ C * a ^ M)
    (hgy : ∀ ξ : ℂ, ‖ξ‖ = ‖y‖ → ‖gluingFunction A B ξ‖ ≤ C * a ^ N)
    (hgz : ‖(gluingFunction A B (x ^ N))⁻¹‖ ≤ C / a ^ (M * N)) :
    ‖pairTerm A B M N P Q x y k‖ ≤ C ^ (N + M + 1) := by
  obtain ⟨n, m, e, hn, hm, he, hsum, hR⟩ :=
    exists_pairTerm_eq (A := A) (B := B) hM hN hMN hPQ hk
  have hq₁ := norm_eq_one_of_pow_eq_one (isPrimitiveRoot_rootOfUnity hN hMN).pow_eq_one hN.ne'
  have hq₂ := norm_eq_one_of_pow_eq_one (isPrimitiveRoot_rootOfUnity hM hMN.symm).pow_eq_one
    hM.ne'
  have hn' : ‖summand A B x (rootOfUnity M N) n‖ ≤ (C * a ^ M) ^ n := by
    rw [summand_natCast, norm_prod]
    refine (Finset.prod_le_prod (fun j _ => norm_nonneg _)
      (fun j _ => hgx _ (by rw [norm_mul, norm_pow, hq₁, one_pow, mul_one]))).trans_eq ?_
    simp
  have hm' : ‖summand A B y (rootOfUnity N M) m‖ ≤ (C * a ^ N) ^ m := by
    rw [summand_natCast, norm_prod]
    refine (Finset.prod_le_prod (fun j _ => norm_nonneg _)
      (fun j _ => hgy _ (by rw [norm_mul, norm_pow, hq₂, one_pow, mul_one]))).trans_eq ?_
    simp
  rw [hR x y hx hy hz hz1, norm_mul, norm_mul, norm_pow]
  have hC0 : 0 < C := by linarith
  calc ‖summand A B x (rootOfUnity M N) n‖ * ‖summand A B y (rootOfUnity N M) m‖ *
        ‖(gluingFunction A B (x ^ N))⁻¹‖ ^ e
      ≤ (C * a ^ M) ^ n * (C * a ^ N) ^ m * (C / a ^ (M * N)) ^ e := by gcongr
    _ = C ^ (n + m + e) * (a ^ (M * n + N * m) / a ^ (M * N * e)) := by
      simp only [mul_pow, div_pow, pow_add, ← pow_mul]
      ring
    _ = C ^ (n + m + e) * a ^ k := by
      rw [hsum, pow_add a k, mul_div_cancel_right₀ _ (pow_ne_zero _ ha.ne')]
    _ ≤ C ^ (N + M + 1) * 1 := mul_le_mul (pow_le_pow_right₀ hC (by omega))
      (pow_le_one₀ ha.le ha1) (by positivity) (by positivity)
    _ = C ^ (N + M + 1) := mul_one _

/-- Towards both ends of the band the state sum is bounded and `1 - g` is bounded away from
zero. -/
theorem exists_bound_bandSum (hA : 0 < A) (hAB : A < B) (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) (hPQ : (M : ℤ) * P + N * Q = 1) (hs : 0 < s)
    (hs2 : s ^ 2 = (M : ℝ) * N) :
    ∃ C R : ℝ, ∀ w : ℂ, R ≤ |w.re| → ‖bandSum A B M N P Q s w‖ ≤ C ∧
      1 / 2 ≤ ‖1 - gluingFunction A B (exp (2 * Real.pi * s * w))‖ := by
  set c : ℝ := (2 : ℝ) ^ (B + 1) with hc
  have hc2 : 2 ≤ c := le_self_pow₀ one_le_two (Nat.succ_ne_zero B)
  refine ⟨(M * N : ℕ) * ((2 : ℝ) ^ B) ^ (N + M + 1), s * Real.log c / (2 * Real.pi),
    fun w hw => ?_⟩
  set t : ℂ := exp (2 * Real.pi * w / s) with ht
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hs2' : (s : ℂ) ^ 2 = (M : ℂ) * N := by exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) hs2
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hx : exp (2 * Real.pi * s * w / N) = t ^ M := by
    rw [ht, ← exp_nat_mul]; congr 1; field_simp; linear_combination w * hs2'
  have hy : exp (2 * Real.pi * s * w / M) = t ^ N := by
    rw [ht, ← exp_nat_mul]; congr 1; field_simp; linear_combination w * hs2'
  have hz : exp (2 * Real.pi * s * w) = t ^ (M * N) := by
    rw [pow_mul, ← hx, bandVar_pow hN]
  have hr : ‖t‖ = Real.exp (2 * Real.pi * w.re / s) := by
    rw [ht, norm_exp, div_ofReal_re]
    simp
  have hr0 : 0 < ‖t‖ := norm_pos_iff.2 (exp_ne_zero _)
  have hcpos : 0 < c := by linarith
  have hcases : ‖t‖ ≤ c⁻¹ ∨ c ≤ ‖t‖ := by
    rcases le_total w.re 0 with hwn | hwp
    · left
      rw [abs_of_nonpos hwn, div_le_iff₀ (by positivity)] at hw
      rw [hr, ← Real.exp_log hcpos, ← Real.exp_neg, Real.exp_le_exp, div_le_iff₀ hs]
      linarith
    · right
      rw [abs_of_nonneg hwp, div_le_iff₀ (by positivity)] at hw
      rw [hr, ← Real.exp_log hcpos, Real.exp_le_exp, le_div_iff₀ hs]
      linarith
  have key : ∀ d : ℕ, 0 < d → ∀ a : ℝ, 0 ≤ a → a ≤ c⁻¹ → a ^ d ≤ c⁻¹ := fun d hd a h0 h1 =>
    (pow_le_of_le_one h0 (h1.trans (inv_le_one_of_one_le₀ (by linarith))) hd.ne').trans h1
  have hcinv : c⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos hc2
  obtain ⟨a, ha, hac, hg⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ c⁻¹ ∧ ∀ d : ℕ, 0 < d → ∀ ξ : ℂ,
      ‖ξ‖ = ‖t‖ ^ d → ξ ≠ 1 ∧ ‖gluingFunction A B ξ‖ ≤ 2 ^ B * a ^ d ∧
        ‖(gluingFunction A B ξ)⁻¹‖ ≤ 2 ^ B / a ^ d := by
    rcases hcases with ht' | ht'
    · refine ⟨‖t‖ ^ A, by positivity, key A hA _ hr0.le ht', fun d hd ξ hξ => ?_⟩
      have hsm : ‖ξ‖ ≤ 1 / 2 := hξ ▸ (key d hd _ hr0.le ht').trans hcinv
      refine ⟨fun h1 => by rw [h1, norm_one] at hsm; norm_num at hsm, ?_⟩
      rw [← pow_mul, mul_comm A d, pow_mul, ← hξ]
      exact norm_gluingFunction_le_of_le hsm
    · have ht'' : ‖t‖⁻¹ ≤ c⁻¹ := inv_anti₀ hcpos ht'
      refine ⟨(‖t‖⁻¹) ^ (B - A), by positivity, key _ (by omega) _ (by positivity) ht'',
        fun d hd ξ hξ => ?_⟩
      have hbig : 2 ≤ ‖ξ‖ := by
        rw [hξ]; exact (hc2.trans ht').trans (le_self_pow₀ (by linarith) hd.ne')
      refine ⟨fun h1 => by rw [h1, norm_one] at hbig; norm_num at hbig, ?_⟩
      rw [← pow_mul, mul_comm _ d, pow_mul, inv_pow, ← hξ]
      exact norm_gluingFunction_le_of_ge hAB.le hbig
  have hMN0 : 0 < M * N := Nat.mul_pos hM hN
  obtain ⟨hz1, hzb, hzi⟩ :=
    hg (M * N) hMN0 (exp (2 * Real.pi * s * w)) (by rw [hz, norm_pow])
  constructor
  · rw [bandSum, stateSum_eq_sum_pairTerm]
    refine (norm_sum_le_of_le (Finset.range (M * N))
      (n := fun _ => ((2 : ℝ) ^ B) ^ (N + M + 1)) fun k hk => ?_).trans_eq (by simp)
    refine norm_pairTerm_le hM hN hMN hPQ (Finset.mem_range.1 hk) (exp_ne_zero _) (exp_ne_zero _)
      (by rw [bandVar_pow hN, bandVar_pow hM]) (by rwa [bandVar_pow hN]) (one_le_pow₀ one_le_two)
      ha (hac.trans (hcinv.trans (by norm_num))) (fun ξ hξ => (hg M hM ξ ?_).2.1)
      (fun ξ hξ => (hg N hN ξ ?_).2.1) (by rw [bandVar_pow hN]; exact hzi)
    · rw [hξ, hx, norm_pow]
    · rw [hξ, hy, norm_pow]
  · have h2 : ‖gluingFunction A B (exp (2 * Real.pi * s * w))‖ ≤ 1 / 2 :=
      calc _ ≤ 2 ^ B * a ^ (M * N) := hzb
        _ ≤ 2 ^ B * c⁻¹ := by gcongr; exact key _ hMN0 a ha.le hac
        _ = 1 / 2 := by rw [hc, pow_succ]; field_simp
    have := norm_sub_norm_le (1 : ℂ) (gluingFunction A B (exp (2 * Real.pi * s * w)))
    rw [norm_one] at this
    linarith

/-- **Evaluation by saddles**: a function which is multiplied by the term of index `1` of the
state sum from the lower to the upper edge of the band `h ≤ s Im w ≤ h + 1`, which is holomorphic
in the band except for a pole of order at most `B` at `0` and decays at both ends, has as integral
along the lower edge a finite sum over the saddles. -/
theorem integral_eq_finsum_saddles (hA : 0 < A) (hAB : A < B) (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) (hPQ : (M : ℤ) * P + N * Q = 1) (hs : 0 < s)
    (hs2 : s ^ 2 = (M : ℝ) * N) (hh : -1 < h) (hh' : h < 0)
    (hgen : ∀ w : ℂ, s * w.im = h → gluingFunction A B (exp (2 * Real.pi * s * w)) ≠ 1)
    {f : ℂ → ℂ}
    (hd : ∀ w : ℂ, h ≤ s * w.im → s * w.im ≤ h + 1 → w ≠ 0 → DifferentiableAt ℂ f w)
    (h0 : ∃ L, Tendsto (fun w => w ^ B * f w) (𝓝[≠] 0) (𝓝 L))
    (hq : ∀ w : ℂ, s * w.im = h → f (w + I / s) = f w *
      pairTerm A B M N P Q (exp (2 * Real.pi * s * w / N)) (exp (2 * Real.pi * s * w / M)) 1)
    (hend : ∀ ε > 0, ∃ R, ∀ w : ℂ,
      h ≤ s * w.im → s * w.im ≤ h + 1 → R ≤ |w.re| → ‖f w‖ ≤ ε)
    (hint : Integrable fun t : ℝ => f (t + (h / s : ℝ) * I)) :
    ∫ t : ℝ, f (t + (h / s : ℝ) * I) = (I * (s : ℂ))⁻¹ *
      ∑ᶠ w ∈ saddles A B s h,
        f w * bandSum A B M N P Q s w /
          ((A : ℂ) + B * exp (2 * Real.pi * s * w) / (1 - exp (2 * Real.pi * s * w))) := by
  classical
  have hB : 0 < B := hA.trans hAB
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  set z : ℂ → ℂ := fun w => exp (2 * Real.pi * s * w) with hzdef
  set F : ℂ → ℂ := fun w => f w * bandSum A B M N P Q s w / (1 - gluingFunction A B (z w))
  have hne1 : ∀ w : ℂ, h ≤ s * w.im → s * w.im ≤ h + 1 → w ≠ 0 → z w ≠ 1 :=
    fun w h1 h2 hw => bandExp_ne_one hs.ne' hw (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hedge : ∀ w : ℂ, s * w.im = h + 1 → gluingFunction A B (z w) ≠ 1 := by
    intro w hw
    have := hgen (w - I / s) (by simp [div_ofReal_im]; field_simp; linarith)
    rwa [← bandExp_add hs.ne', sub_add_cancel] at this
  set S₀ : Finset ℂ := (finite_saddles (h := h) hA hAB hs.ne').toFinset with hS₀
  set r : ℂ → ℂ := fun w => if w = 0 then 0 else
    f w * bandSum A B M N P Q s w /
      -(2 * Real.pi * s * ((A : ℂ) + B * z w / (1 - z w))) with hrdef
  have h0S : (0 : ℂ) ∉ S₀ := fun hmem => by
    rw [hS₀, Set.Finite.mem_toFinset] at hmem
    exact ne_one_of_gluingFunction_eq_one hB hmem.1 (by simp)
  have hlo : ∀ w : ℂ, h / s ≤ w.im → h ≤ s * w.im := fun w hw => by
    rw [div_le_iff₀ hs] at hw; linarith
  have hhi : ∀ w : ℂ, w.im ≤ (h + 1) / s → s * w.im ≤ h + 1 := fun w hw => by
    rw [le_div_iff₀ hs] at hw; linarith
  have hS : ∀ c ∈ insert 0 S₀, h / s < c.im ∧ c.im < (h + 1) / s := by
    intro c hc
    rw [div_lt_iff₀ hs, lt_div_iff₀ hs]
    rcases Finset.mem_insert.1 hc with rfl | hc
    · simp; constructor <;> linarith
    · rw [hS₀, Set.Finite.mem_toFinset] at hc
      constructor <;> linarith [hc.2.1, hc.2.2]
  have hd' : ∀ w : ℂ, h / s ≤ w.im → w.im ≤ (h + 1) / s → w ∉ insert 0 S₀ →
      DifferentiableAt ℂ F w := by
    intro w h1 h2 hw
    rw [Finset.mem_insert, not_or, hS₀, Set.Finite.mem_toFinset] at hw
    have hz1 := hne1 w (hlo w h1) (hhi w h2) hw.1
    refine ((hd w (hlo w h1) (hhi w h2) hw.1).fun_mul
      (differentiableAt_bandSum hM hN hMN hz1)).fun_div
      ((differentiableAt_const _).fun_sub (hasDerivAt_gluingFunction_exp hz1).differentiableAt)
      (sub_ne_zero.2 fun hg => ?_)
    rcases (hlo w h1).lt_or_eq with hl | hl
    · rcases (hhi w h2).lt_or_eq with hu | hu
      · exact hw.2 ⟨hg.symm, by linarith, by linarith⟩
      · exact hedge w hu hg.symm
    · exact hgen w hl.symm hg.symm
  have hr : ∀ c ∈ insert 0 S₀, Tendsto (fun w => (w - c) * F w) (𝓝[≠] c) (𝓝 (r c)) := by
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · obtain ⟨L, hL⟩ := h0
      obtain ⟨G, hG⟩ := tendsto_bandSum_zero (A := A) (B := B) hM hN hMN hPQ hs.ne'
      have hz0 : z 0 = 1 := by simp [hzdef]
      have hzc : ContinuousAt z 0 := by simp only [hzdef]; fun_prop
      have hslope : Tendsto (fun w : ℂ => (1 - z w) / w) (𝓝[≠] 0)
          (𝓝 (-(2 * Real.pi * s))) := by
        have hd0 : HasDerivAt (fun w : ℂ => 1 - z w) (-(2 * Real.pi * s)) 0 := by
          simpa [hzdef] using
            (((hasDerivAt_id (0 : ℂ)).const_mul (2 * Real.pi * s : ℂ)).cexp.const_sub 1)
        refine hd0.tendsto_slope.congr fun w => ?_
        simp [slope_def_field, hz0]
      have hden : Tendsto (fun w => (1 - z w) ^ B - (-z w) ^ A) (𝓝[≠] 0)
          (𝓝 (-(-1) ^ A)) := by
        have hc0 : ContinuousAt (fun w => (1 - z w) ^ B - (-z w) ^ A) 0 := by fun_prop
        simpa [hz0, zero_pow hB.ne'] using hc0.tendsto.mono_left nhdsWithin_le_nhds
      have hlim : Tendsto F (𝓝[≠] 0)
          (𝓝 (L * (-(2 * Real.pi * s)) ^ B * G / -(-1) ^ A)) := by
        refine (((hL.mul (hslope.pow B)).mul hG).div hden (by simp)).congr' ?_
        have hsmall : ∀ᶠ v in 𝓝 (0 : ℂ), |s * v.im| < 1 :=
          ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)
        filter_upwards [nhdsWithin_le_nhds hsmall, self_mem_nhdsWithin] with v hv hv0
        have hv1 : (1 - z v) ^ B ≠ 0 :=
          pow_ne_zero _ (sub_ne_zero.2 (bandExp_ne_one hs.ne' hv0 hv).symm)
        have hv0' : v ^ B ≠ 0 := pow_ne_zero _ hv0
        simp only [Pi.div_apply, F, gluingFunction, div_pow, one_sub_div hv1]
        field_simp
      simpa [hrdef] using tendsto_sub_mul_zero_of_tendsto hlim
    · have hc0 : c ≠ 0 := fun h0 => h0S (h0 ▸ hc)
      rw [hS₀, Set.Finite.mem_toFinset] at hc
      have hg1 : gluingFunction A B (z c) = 1 := hc.1
      have hz1 := hne1 c (by linarith [hc.2.1]) (by linarith [hc.2.2]) hc0
      have hD := (hasDerivAt_gluingFunction_exp (A := A) (B := B) hz1).const_sub 1
      rw [hg1, one_mul] at hD
      have hv : -(2 * Real.pi * s * ((A : ℂ) + B * z c / (1 - z c))) ≠ 0 := by
        simp [Real.pi_ne_zero, hs.ne', saddle_denom_ne_zero hA hAB hg1]
      have hcont : ContinuousAt (fun w => f w * bandSum A B M N P Q s w) c :=
        (hd c (by linarith [hc.2.1]) (by linarith [hc.2.2]) hc0).continuousAt.mul
          (differentiableAt_bandSum hM hN hMN hz1).continuousAt
      simpa [hrdef, hc0] using
        tendsto_sub_mul_div_of_simple_zero hcont hD (by rw [hg1, sub_self]) hv
  have hend' : ∀ ε > 0, ∃ R, ∀ w : ℂ,
      h / s ≤ w.im → w.im ≤ (h + 1) / s → R ≤ |w.re| → ‖F w‖ ≤ ε := by
    intro ε hε
    obtain ⟨C, R₀, hC⟩ := exists_bound_bandSum (A := A) (B := B) hA hAB hM hN hMN hPQ hs hs2
    obtain ⟨R, hR⟩ := hend (ε / (2 * (|C| + 1))) (by positivity)
    refine ⟨max R R₀, fun w h1 h2 hw => ?_⟩
    obtain ⟨hC1, hC2⟩ := hC w ((le_max_right _ _).trans hw)
    have hf := hR w (hlo w h1) (hhi w h2) ((le_max_left _ _).trans hw)
    calc ‖F w‖ = ‖f w‖ * ‖bandSum A B M N P Q s w‖ / ‖1 - gluingFunction A B (z w)‖ := by
          simp only [F, norm_div, norm_mul]
      _ ≤ ε / (2 * (|C| + 1)) * (|C| + 1) / (1 / 2) := by
          gcongr
          exact hC1.trans ((le_abs_self C).trans (by linarith))
      _ = ε := by field_simp
  have hline : ∀ x : ℝ,
      F (x + (h / s : ℝ) * I) - F (x + ((h + 1) / s : ℝ) * I) = f (x + (h / s : ℝ) * I) := by
    intro x
    set w : ℂ := x + (h / s : ℝ) * I with hw
    have hwim : s * w.im = h := by simp [hw]; field_simp
    have hw0 : w ≠ 0 := fun h0 => by rw [h0] at hwim; simp at hwim; linarith
    have hz1 := hne1 w (by linarith) (by linarith) hw0
    have hwu : (x : ℂ) + ((h + 1) / s : ℝ) * I = w + I / s := by
      rw [hw]; push_cast; field_simp; ring
    have hshift := stateSum_shift (A := A) (B := B) hM hN hMN hPQ
      (x := exp (2 * Real.pi * s * w / N)) (y := exp (2 * Real.pi * s * w / M)) (exp_ne_zero _)
      (exp_ne_zero _) (by rw [bandVar_pow hN, bandVar_pow hM]) (by rwa [bandVar_pow hN])
    rw [bandVar_pow hN] at hshift
    have hgz : 1 - gluingFunction A B (z w) ≠ 0 := sub_ne_zero.2 (hgen w hwim).symm
    have hPQ' : (N : ℤ) * Q + M * P = 1 := by linarith
    simp only [F, hwu, hzdef, bandExp_add hs.ne', bandSum, hq w hwim, bandVar_add hN hPQ hs.ne',
      bandVar_add hM hPQ' hs.ne', mul_assoc (f w), hshift]
    simp only [hzdef] at hgz
    field_simp
    ring
  have hres := integral_sub_eq_sum_residues (F := F) (a := h / s) (b := (h + 1) / s)
    (by gcongr; linarith) _ r hS hd' hr hend' (by simpa only [hline] using hint)
  simp only [hline] at hres
  rw [hres, Finset.sum_insert h0S, show r 0 = 0 by simp [hrdef], zero_add,
    finsum_mem_eq_finite_toFinset_sum _ (finite_saddles hA hAB hs.ne'), Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [show r w = _ from if_neg (show w ≠ 0 from fun e => h0S (e ▸ hw))]
  have hwS := hw
  rw [Set.Finite.mem_toFinset] at hwS
  have hd0 := saddle_denom_ne_zero hA hAB hwS.1
  simp only [hzdef]
  generalize (A : ℂ) + B * exp (2 * Real.pi * s * w) / (1 - exp (2 * Real.pi * s * w)) = D at hd0 ⊢
  field_simp
  linear_combination -(f w * bandSum A B M N P Q s w) * I_sq

end StateIntegral
