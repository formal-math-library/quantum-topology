import Canon.Other.Proofs.Lemmas.KnotPolynomial.Kashaev.RootSums
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Laplace
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.RootOfUnity

/-!
# Growth of Kashaev's sum for `5₂`

The double sum over `0 ≤ k ≤ l < N` of `(q)_l² / (q̄)_k * q ^ (-k (l + 1))` at `q = exp (2π i / N)`
is dominated by the neighbourhood of one saddle of its interpolation, so it is non-zero for large
`N` and its logarithm grows like `N` times the real part of the saddle value.

## Main results

* `Canon.FiveTwo.eventually_ne_zero_and_tendsto_log_kashaevSum`
-/

noncomputable section

open Complex Finset Filter Topology

namespace Canon.FiveTwo

open QuantumDilog

/-- A summand of Kashaev's sum for `5₂`. -/
def summand (N k l : ℕ) : ℂ :=
  qPochhammer (root N) l ^ 2 / qPochhammer (root N)⁻¹ k * (root N ^ (k * (l + 1)))⁻¹

/-- Kashaev's sum for `5₂`. -/
def kashaevSum (N : ℕ) : ℂ := ∑ l ∈ range N, ∑ k ∈ range (l + 1), summand N k l

/-- The factor between the summand and the interpolation. -/
def prefactor (N : ℕ) : ℂ :=
  -exp (Real.pi * I / (2 * N)) / N * exp (3 * (qdilog N (1 / (2 * N)) - N * dilog (1 / 2)))

variable {N : ℕ}

/-- The summand is the interpolation at half-integral points. -/
theorem summand_eq {k l : ℕ} (hk : k < N) (hl : l < N) :
    summand N k l =
      prefactor N * exp (levelExponent N ((2 * k + 1) / (2 * N)) ((2 * l + 1) / (2 * N))) := by
  have : NeZero N := ⟨by omega⟩
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hne : qPochhammer (root N)⁻¹ k ≠ 0 := by
    intro h
    have := Kashaev.qPochhammer_mul_inv hq hk
    rw [h, mul_zero] at this
    exact hN this.symm
  have hinv : (qPochhammer (root N)⁻¹ k)⁻¹ = qPochhammer (root N) (N - 1 - k) / N := by
    rw [eq_div_iff hN, inv_mul_eq_iff_eq_mul₀ hne, mul_comm]
    exact (Kashaev.qPochhammer_mul_inv hq hk).symm
  have hp : ∀ m, m < N → qPochhammer (root N) m =
      exp (qdilog N (1 / (2 * N)) - qdilog N ((2 * m + 1) / (2 * N))) :=
    fun m hm => prod_one_sub_eq hm
  have harg : (2 * ((N - 1 - k : ℕ) : ℂ) + 1) / (2 * N) = 1 - (2 * k + 1) / (2 * N) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    field_simp
    ring
  have hpi : exp ((-(2 * (k : ℤ) + 1) : ℤ) * (Real.pi * I)) = -1 := by
    rw [show ((-(2 * (k : ℤ) + 1) : ℤ) : ℂ) * (Real.pi * I) =
      ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) + -(Real.pi * I) by push_cast; ring, exp_add,
      exp_int_mul_two_pi_mul_I, exp_neg, exp_pi_mul_I]
    norm_num
  rw [summand, div_eq_mul_inv (qPochhammer (root N) l ^ 2), hinv, hp l hl,
    hp (N - 1 - k) (by omega), harg, root, ← exp_nat_mul, ← exp_nat_mul, ← exp_neg, prefactor,
    levelExponent]
  have key : ∀ a b c d e f g : ℂ, exp g = -1 →
      exp a * exp b * exp c = exp g * (exp d * exp e * exp f) →
      exp a * (exp b / N) * exp c = -exp d / N * exp e * exp f := by
    intro a b c d e f g hg h
    rw [hg] at h
    field_simp
    linear_combination h
  refine key _ _ _ _ _ _ _ hpi ?_
  rw [← exp_add, ← exp_add, ← exp_add, ← exp_add, ← exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- The real part of the interpolated exponent at `0` differs from that at `1/2` by `O(log N)`. -/
theorem exists_abs_re_qdilog_zero_sub_le : ∃ C : ℝ, ∀ N : ℕ, 30 ≤ N →
    |(qdilog N (1 / (2 * N))).re - N * (dilog (1 / 2)).re| ≤ Real.log N + C := by
  obtain ⟨C, hC⟩ := norm_qdilog_sub_le (show (0 : ℝ) < 1 / 5 by norm_num) 0
  refine ⟨|C| + 6, fun N hN => ?_⟩
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN30 : (30 : ℝ) ≤ N := Nat.ofNat_le_cast.2 hN
  set m := N / 2
  set x : ℝ := (2 * m + 1) / (2 * N) with hx
  have hm1 : (N : ℝ) ≤ 2 * m + 1 := by exact_mod_cast (show N ≤ 2 * m + 1 by omega)
  have hm2 : 2 * (m : ℝ) ≤ N := by exact_mod_cast (show 2 * m ≤ N by omega)
  have hlo : 2 / 5 ≤ (m : ℝ) / N := by rw [le_div_iff₀ hN']; linarith
  have hhi : x ≤ 3 / 5 := by rw [hx, div_le_iff₀ (by positivity)]; linarith
  have hmx : (m : ℝ) / N ≤ x := by
    rw [hx, div_le_div_iff₀ hN' (by positivity)]; nlinarith
  have hxd : x - (m : ℝ) / N ≤ 1 / N := by
    rw [hx, div_sub_div _ _ (by positivity) hN'.ne', div_le_div_iff₀ (by positivity) hN']
    nlinarith
  have hprod := abs_log_norm_qPochhammer_add_le (m := m) (show 6 ≤ N by omega) (by omega)
  rw [qPochhammer, prod_one_sub_eq (show m < N by omega), norm_exp, Real.log_exp, sub_re,
    show (2 * (m : ℂ) + 1) / (2 * N) = (x : ℂ) by rw [hx]; push_cast; rfl] at hprod
  have hd := (Complex.abs_re_le_norm _).trans (hC N (by omega) x
    (by simp; linarith) (by simp; linarith) (by simp))
  rw [sub_re, show ((N : ℂ) * dilog x).re = N * (dilog x).re by simp] at hd
  have hw := re_dilog_real (x := x) (by linarith) (by linarith)
  have hlip : |lobachevsky (Real.pi * x) - lobachevsky (Real.pi * ((m : ℝ) / N))| ≤
      Real.pi * (1 / N) := by
    have h := (convex_Icc (2 / 5 : ℝ) (3 / 5)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y => lobachevsky (Real.pi * y))
      (f' := fun y => -Real.log |2 * Real.sin (Real.pi * y)| * Real.pi) (C := Real.pi)
      (x := (m : ℝ) / N) (y := x) (fun y hy => ?_) (fun y hy => ?_) ⟨hlo, by linarith⟩
      ⟨by linarith, hhi⟩
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by
          linarith : 0 ≤ x - (m : ℝ) / N)] at h
      exact h.trans (mul_le_mul_of_nonneg_left hxd Real.pi_pos.le)
    · have hs : 0 < Real.sin (Real.pi * y) := Real.sin_pos_of_pos_of_lt_pi
        (mul_pos Real.pi_pos (by linarith [hy.1])) (by nlinarith [Real.pi_pos, hy.2])
      exact ((hasDerivAt_lobachevsky_of_sin_ne_zero hs.ne').comp y
        (by simpa using (hasDerivAt_id y).const_mul Real.pi)).hasDerivWithinAt
    · have hs : 1 / 2 ≤ Real.sin (Real.pi * y) := by
        rcases le_or_gt y (1 / 2) with h | h
        · rw [← Real.sin_pi_div_six]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
            (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hy.1])
        · rw [← Real.sin_pi_div_six, ← Real.sin_pi_sub (Real.pi * y)]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
            (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hy.2])
      have h1 := log_abs_two_mul_sin_le_log_two (Real.pi * y)
      have h2 : 0 ≤ Real.log |2 * Real.sin (Real.pi * y)| :=
        Real.log_nonneg (by rw [abs_of_pos] <;> linarith)
      have h3 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg h2, abs_of_pos Real.pi_pos]
      exact mul_le_of_le_one_left Real.pi_pos.le (h1.trans h3)
  have hlip' := mul_le_mul_of_nonneg_left hlip (div_nonneg hN'.le Real.pi_pos.le)
  rw [show (N : ℝ) / Real.pi * (Real.pi * (1 / N)) = 1 by field_simp,
    ← abs_of_nonneg (div_nonneg hN'.le Real.pi_pos.le), ← abs_mul] at hlip'
  have hCN : C / (N : ℝ) ≤ |C| := (div_le_div_of_nonneg_right (le_abs_self C) hN'.le).trans
    (div_le_self (abs_nonneg C) (by linarith))
  have hwN : (N : ℝ) * (dilog x).re - N * (dilog (1 / 2)).re =
      N / Real.pi * lobachevsky (Real.pi * x) := by
    linear_combination (N : ℝ) * hw
  rw [abs_le] at hprod hd hlip' ⊢
  rw [mul_div_assoc] at hprod
  constructor <;> linarith [hprod.1, hprod.2, hd.1, hd.2, hlip'.1, hlip'.2,
    show (N : ℝ) / Real.pi * lobachevsky (Real.pi * ((m : ℝ) / N)) =
      N * (lobachevsky (Real.pi * ((m : ℝ) / N)) / Real.pi) by ring]

/-- The logarithm of the modulus of the prefactor is `O(log N)`. -/
theorem exists_abs_log_norm_prefactor_le :
    ∃ C : ℝ, ∀ N : ℕ, 30 ≤ N → |Real.log ‖prefactor N‖| ≤ 4 * Real.log N + C := by
  obtain ⟨C, hC⟩ := exists_abs_re_qdilog_zero_sub_le
  refine ⟨3 * C, fun N hN => ?_⟩
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h := abs_le.1 (hC N hN)
  have e : Real.log ‖prefactor N‖ = -Real.log N +
      3 * ((qdilog N (1 / (2 * N))).re - N * (dilog (1 / 2)).re) := by
    rw [prefactor, norm_mul, norm_div, norm_neg, norm_exp, norm_exp, Complex.norm_natCast,
      show (Real.pi * I / (2 * N) : ℂ).re = 0 by simp [Complex.div_re], Real.exp_zero,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, one_div (N : ℝ),
          Real.log_inv]
    simp
  have hl := Real.log_natCast_nonneg N
  rw [e]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The summands outside the rectangle are exponentially smaller than the saddle value. -/
theorem norm_summand_le {t₀ u₀ : ℂ} (hs : IsSaddle t₀ u₀) (hN : 600 ≤ N) {k l : ℕ}
    (hkl : k ≤ l) (hl : l < N)
    (hout : ¬ ((leftEnd N ≤ k ∧ k < rightEnd N) ∧ (N - rightEnd N ≤ l ∧ l < N - leftEnd N))) :
    ‖summand N k l‖ ≤ Real.exp (N * ((potential t₀ u₀).re - 1 / 1000) + 3 * (Real.log N + 4)) := by
  obtain ⟨hle, hle', ha, hb⟩ := rectEnds hN
  have : NeZero N := ⟨by omega⟩
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hpos : ∀ m, m < N → 0 < ‖qPochhammer (root N) m‖ := fun m hm =>
    norm_pos_iff.2 (Kashaev.qPochhammer_ne_zero hq hm)
  have hconj : ‖qPochhammer (root N)⁻¹ k‖ = ‖qPochhammer (root N) k‖ := by
    rw [Kashaev.qPochhammer_inv (hq.ne_zero (NeZero.ne N)), norm_mul, norm_mul, norm_pow, norm_inv,
      norm_pow, norm_neg, norm_one, hq.norm'_eq_one (NeZero.ne N)]
    simp
  have hk : k < N := by omega
  rw [summand, norm_mul, norm_div, norm_inv, norm_pow, norm_pow, hconj,
    hq.norm'_eq_one (NeZero.ne N), one_pow, inv_one, mul_one,
    ← Real.exp_log (div_pos (pow_pos (hpos l hl) 2) (hpos k hk)), Real.exp_le_exp,
    Real.log_div (pow_ne_zero 2 (hpos l hl).ne') (hpos k hk).ne', Real.log_pow]
  have h1 := abs_le.1 (abs_log_norm_qPochhammer_add_le (show 6 ≤ N by omega) hl)
  have h2 := abs_le.1 (abs_log_norm_qPochhammer_add_le (show 6 ≤ N by omega) hk)
  have hx : ∀ {j : ℕ}, j < N → (j : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := fun hj =>
    ⟨by positivity, (div_le_one hN').2 (Nat.cast_le.2 hj.le)⟩
  have hcases : ((k : ℝ) / N ≤ 1 / 24 ∨ 1 / 3 ≤ (k : ℝ) / N) ∨
      (1 - (l : ℝ) / N ≤ 1 / 24 ∨ 1 / 3 ≤ 1 - (l : ℝ) / N) := by
    have hd : ∀ {i j : ℕ}, i ≤ j → (i : ℝ) / N ≤ (j : ℝ) / N := fun h =>
      div_le_div_of_nonneg_right (Nat.cast_le.2 h) hN'.le
    have hsub : ∀ {j : ℕ}, j ≤ N → 1 - ((j : ℕ) : ℝ) / N = ((N - j : ℕ) : ℝ) / N := fun h => by
      rw [Nat.cast_sub h, sub_div, div_self hN'.ne']
    rcases not_and_or.1 hout with h | h <;> rcases not_and_or.1 h with h | h
    · exact Or.inl (Or.inl ((hd (Nat.le_of_lt (Nat.not_le.1 h))).trans ha.2))
    · exact Or.inl (Or.inr (hb.1.trans (hd (Nat.le_of_not_lt h))))
    · exact Or.inr (Or.inr (by rw [hsub hl.le]; exact hb.1.trans (hd (by omega))))
    · exact Or.inr (Or.inl (by rw [hsub hl.le]; exact (hd (by omega)).trans ha.2))
  have h3 := re_potential_real_edge_le (x := (k : ℝ) / N) (u := 1 - (l : ℝ) / N) (hx hk).1 (hx hk).2
    (by linarith [(hx hl).2]) (by linarith [(hx hl).1]) hcases
  rw [show Real.pi * (1 - (l : ℝ) / N) = Real.pi - Real.pi * ((l : ℝ) / N) by ring,
    lobachevsky_pi_sub] at h3
  have h4 := realPeak_sub_le hs
  have h5 := mul_le_mul_of_nonneg_left (h3.trans (show _ ≤ (potential t₀ u₀).re - 1 / 1000 by
    linarith)) hN'.le
  simp only [root] at h1 h2 ⊢
  push_cast
  linarith [show (N : ℝ) * ((lobachevsky (Real.pi * ((k : ℝ) / N)) +
      2 * -lobachevsky (Real.pi * ((l : ℝ) / N))) / Real.pi) =
    N * lobachevsky (Real.pi * ((k : ℝ) / N)) / Real.pi -
      2 * (N * lobachevsky (Real.pi * ((l : ℝ) / N)) / Real.pi) by ring]

/-- The sum splits into the rectangle and a small rest. -/
theorem norm_kashaevSum_sub_le {t₀ u₀ : ℂ} (hs : IsSaddle t₀ u₀) (hN : 600 ≤ N) :
    ‖kashaevSum N - prefactor N * rectangleSum N‖ ≤
      N * N * Real.exp (N * ((potential t₀ u₀).re - 1 / 1000) + 3 * (Real.log N + 4)) := by
  obtain ⟨hle, hle', ha, hb⟩ := rectEnds hN
  set T := (range N ×ˢ range N).filter fun p : ℕ × ℕ => p.1 ≤ p.2
  set R := Ico (leftEnd N) (rightEnd N) ×ˢ Ico (N - rightEnd N) (N - leftEnd N)
  have hsub : R ⊆ T := fun p hp => by
    simp only [R, mem_product, mem_Ico] at hp
    simp only [T, mem_filter, mem_product, mem_range]
    have : 2 * rightEnd N ≤ N := by simp only [rightEnd]; omega
    omega
  have e1 : kashaevSum N = ∑ p ∈ T, summand N p.1 p.2 := by
    rw [kashaevSum, sum_filter, sum_product_right]
    refine sum_congr rfl fun l hl => ?_
    rw [← sum_filter]
    refine sum_congr (ext fun k => ?_) fun _ _ => rfl
    simp only [mem_range, mem_filter] at hl ⊢
    omega
  have e2 : prefactor N * rectangleSum N = ∑ p ∈ R, summand N p.1 p.2 := by
    rw [rectangleSum, mul_sum, sum_product]
    refine sum_congr rfl fun k hk => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l hl => ?_
    rw [mem_Ico] at hk hl
    exact (summand_eq (by omega) (by omega)).symm
  rw [e1, e2, ← sum_sdiff hsub, add_sub_cancel_right]
  refine (norm_sum_le_of_le _ (n := fun _ =>
      Real.exp (N * ((potential t₀ u₀).re - 1 / 1000) + 3 * (Real.log N + 4)))
    fun p hp => ?_).trans ?_
  · simp only [Finset.mem_sdiff, T, R, mem_filter, mem_product, mem_range, mem_Ico] at hp
    exact norm_summand_le hs hN hp.1.2 hp.1.1.2 hp.2
  · rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h := card_le_card (sdiff_subset.trans (filter_subset _ _) : T \ R ⊆ range N ×ˢ range N)
    rw [card_product, card_range] at h
    exact_mod_cast h

/-- For a saddle, Kashaev's sum of `5₂` is eventually non-zero and its logarithm grows like `N`
times the real part of the saddle value. -/
theorem eventually_ne_zero_and_tendsto_log_kashaevSum {t₀ u₀ : ℂ} (hs : IsSaddle t₀ u₀) :
    (∀ᶠ N : ℕ in atTop, kashaevSum N ≠ 0) ∧
      Tendsto (fun N : ℕ => Real.log ‖kashaevSum N‖ / N) atTop (𝓝 (potential t₀ u₀).re) := by
  obtain ⟨G, hG, hlim⟩ := exists_tendsto_rectangleIntegral hs
  obtain ⟨C, hC⟩ := exists_abs_log_norm_prefactor_le
  set v := (potential t₀ u₀).re
  set Z : ℕ → ℂ := fun N => prefactor N * N * exp (N * potential t₀ u₀)
  have hZn : ∀ N : ℕ, 0 < N → ‖Z N‖ = ‖prefactor N‖ * N * Real.exp (N * v) := fun N _ => by
    simp [Z, norm_exp, v]
  have hpre : ∀ N : ℕ, 0 < N → prefactor N ≠ 0 := fun N hN => by
    simp [prefactor, Nat.cast_ne_zero.2 hN.ne']
  have hratio : Tendsto (fun N : ℕ => kashaevSum N / Z N) atTop (𝓝 G) := by
    have hpow : ∀ p : ℕ, ∀ c : ℝ, 0 < c →
        Tendsto (fun N : ℕ => (N : ℝ) ^ p * Real.exp (-c * N)) atTop (𝓝 0) := fun p c hc => by
      have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p c hc).comp tendsto_natCast_atTop_atTop
      simpa [Function.comp_def, Real.rpow_natCast] using this
    have h1 : Tendsto (fun N : ℕ => (kashaevSum N - prefactor N * rectangleSum N) / Z N) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using
        (hpow 10 (1 / 1000) (by norm_num)).const_mul (Real.exp (12 + C)) : Tendsto
          (fun N : ℕ => Real.exp (12 + C) * ((N : ℝ) ^ 10 * Real.exp (-(1 / 1000) * N))) atTop (𝓝
              0))
      filter_upwards [eventually_ge_atTop 600] with N hN
      have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
      have hp := hpre N (by omega)
      rw [norm_div, hZn N (by omega), div_le_iff₀ (by positivity)]
      refine (norm_kashaevSum_sub_le hs hN).trans ?_
      have hlow : Real.exp (-(4 * Real.log N + C)) ≤ ‖prefactor N‖ := by
        rw [← Real.exp_log (norm_pos_iff.2 hp), Real.exp_le_exp]
        linarith [(abs_le.1 (hC N (by omega))).1]
      have hNlog : ∀ p : ℕ, (N : ℝ) ^ p = Real.exp (p * Real.log N) := fun p => by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
      calc (N : ℝ) * N * Real.exp (N * (v - 1 / 1000) + 3 * (Real.log N + 4))
          = Real.exp (12 + C) * (N ^ 10 * Real.exp (-(1 / 1000) * N)) *
              (Real.exp (-(4 * Real.log N + C)) * N * Real.exp (N * v)) / N ^ 2 := by
            rw [eq_div_iff (by positivity), hNlog 10, ← sq, ← mul_assoc, hNlog 2,
              show (N : ℝ) = Real.exp ((1 : ℕ) * Real.log N) by rw [← hNlog, pow_one]]
            simp only [← Real.exp_add, Real.log_exp]
            push_cast
            ring_nf
        _ ≤ Real.exp (12 + C) * (N ^ 10 * Real.exp (-(1 / 1000) * N)) *
              (‖prefactor N‖ * N * Real.exp (N * v)) := by
            refine (div_le_self (by positivity) ?_).trans ?_
            · exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ N by omega))
            · gcongr
    have h2 : Tendsto (fun N : ℕ => (rectangleSum N - N ^ 2 * rectangleIntegral N t₀.im u₀.im) /
        (N * exp (N * potential t₀ u₀))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using
        (hpow 1 (1 / 2000) (by norm_num)).const_mul (20 * Real.exp 2) : Tendsto
          (fun N : ℕ => 20 * Real.exp 2 * ((N : ℝ) ^ 1 * Real.exp (-(1 / 2000) * N))) atTop (𝓝 0))
      filter_upwards [eventually_norm_sum_sub_integral_le hs, eventually_gt_atTop 0] with N hN hN0
      have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
      rw [norm_div, norm_mul, norm_exp, Complex.norm_natCast, mul_re, natCast_re, natCast_im,
        zero_mul, sub_zero, div_le_iff₀ (by positivity)]
      refine hN.trans (le_of_eq ?_)
      rw [show (N : ℝ) * (v - 1 / 2000) + 2 = 2 + -(1 / 2000) * N + N * v by ring, Real.exp_add,
        Real.exp_add, pow_one]
      ring
    have := (h1.add h2).add hlim
    rw [zero_add, zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have := hpre N hN
    have := exp_ne_zero ((N : ℂ) * potential t₀ u₀)
    simp only [Z]
    field_simp
    ring
  have hne : ∀ᶠ N : ℕ in atTop, kashaevSum N / Z N ≠ 0 := hratio.eventually_ne hG
  refine ⟨hne.mono fun N hN h => hN (by rw [h, zero_div]), ?_⟩
  have hlogN : Tendsto (fun N : ℕ => Real.log N / N) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h1
  have h3 : Tendsto (fun N : ℕ => Real.log ‖prefactor N‖ / N) atTop (𝓝 0) := by
    have hCN : Tendsto (fun N : ℕ => C / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm' ?_ (by simpa using (hlogN.const_mul 4).add hCN :
      Tendsto (fun N : ℕ => 4 * (Real.log N / N) + C / N) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop 30] with N hN
    rw [norm_div, Real.norm_eq_abs, Real.norm_natCast, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (hC N hN) (Nat.cast_nonneg N)
  have h4 : Tendsto (fun N : ℕ => Real.log ‖kashaevSum N / Z N‖ / N) atTop (𝓝 0) :=
    ((hratio.norm.log (norm_ne_zero_iff.2 hG)).div_atTop tendsto_natCast_atTop_atTop)
  have := ((h3.add hlogN).add h4).add_const v
  rw [add_zero, add_zero, zero_add] at this
  refine this.congr' ?_
  filter_upwards [hne, eventually_gt_atTop 0] with N hN hN0
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hp := norm_pos_iff.2 (hpre N hN0)
  have hk : kashaevSum N ≠ 0 := fun h => hN (by rw [h, zero_div])
  rw [norm_div, hZn N hN0, Real.log_div (norm_ne_zero_iff.2 hk) (by positivity),
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hp.ne' hN'.ne', Real.log_exp]
  field_simp
  ring

end Canon.FiveTwo

end
