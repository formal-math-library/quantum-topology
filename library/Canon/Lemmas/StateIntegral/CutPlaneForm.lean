import Canon.Lemmas.StateIntegral.Band
import Canon.Lemmas.StateIntegral.RootSums

/-!
# The closed form of the continued integrand on the cut plane

The closed form of the continued integrand for `Re X < 0` is holomorphic wherever `exp X` avoids
the ray `[1, ∞)`. On this set it agrees with the continued integrand inside the band and keeps
the functional equation under `X ↦ X + 2πi`.

## Main results

* `StateIntegral.bandIntegrand_eq_leftIntegrand`: agreement inside the band.
* `StateIntegral.leftIntegrand_add_two_pi_I_of_mem_slitPlane`: the functional equation.
* `StateIntegral.sum_log_one_sub_exp_mul_pow`: the logarithms of the factors over one period.
* `StateIntegral.exp_leftExponent_eq`: the closed form through the full cyclic dilogarithms.
-/

noncomputable section

open Complex Filter Topology Finset

namespace StateIntegral

variable {A B M N K L : ℕ} {P Q : ℤ} {X : ℂ}

/-- Outside the horizontal lines `Im X ∈ 2πℤ` and to the left of the imaginary axis, `1 - exp X`
lies in the slit plane. -/
theorem one_sub_exp_mem_slitPlane_of_lt {k : ℤ}
    (h : X.re < 0 ∨ (k : ℝ) * (2 * Real.pi) < X.im ∧ X.im < ((k : ℝ) + 1) * (2 * Real.pi)) :
    1 - exp X ∈ slitPlane := by
  rcases h with h | ⟨h1, h2⟩
  · exact one_sub_mem_slitPlane_of_norm_lt_one (by rwa [norm_exp, Real.exp_lt_one_iff])
  · by_contra hc
    simp only [mem_slitPlane_iff, not_or, not_lt, not_ne_iff, sub_re, sub_im, one_re, one_im,
      zero_sub, neg_eq_zero] at hc
    have hpos : 0 < (exp X).re := by linarith [hc.1]
    have he : exp (Real.log (exp X).re : ℂ) = exp X := by
      rw [← ofReal_exp, Real.exp_log hpos]
      exact Complex.ext (by simp) (by simp [hc.2])
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 he.symm
    have him : X.im = n * (2 * Real.pi) := by
      rw [hn]
      simp
    rw [him] at h1 h2
    have h1' : (k : ℝ) < n := lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
    have h2' : (n : ℝ) < k + 1 := lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
    norm_cast at h1' h2'
    omega

/-- A point where `1 - exp X` lies in the slit plane is on the left, or strictly between two of
the lines `Im X ∈ 2πℤ`. -/
theorem re_neg_or_exists_strip (hX : 1 - exp X ∈ slitPlane) :
    X.re < 0 ∨
      ∃ k : ℤ, (k : ℝ) * (2 * Real.pi) < X.im ∧ X.im < ((k : ℝ) + 1) * (2 * Real.pi) := by
  set k : ℤ := ⌊X.im / (2 * Real.pi)⌋
  have h1 : (k : ℝ) * (2 * Real.pi) ≤ X.im :=
    (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le _)
  have h2 : X.im < ((k : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one _)
  rcases h1.lt_or_eq with h | h
  · exact Or.inr ⟨k, h, h2⟩
  · left
    by_contra hre
    have he : exp X = (Real.exp X.re : ℂ) := by
      refine Complex.ext ?_ ?_
      · simp [exp_re, ← h, Real.cos_int_mul_two_pi k]
      · rw [exp_im, ← h, show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by
          push_cast; ring, Real.sin_int_mul_pi, mul_zero, ofReal_im]
    rw [he, mem_slitPlane_iff] at hX
    simp only [sub_re, one_re, ofReal_re, sub_im, one_im, ofReal_im, sub_self, ne_eq,
      not_true, or_false] at hX
    linarith [Real.one_le_exp (not_lt.1 hre)]

/-- Two holomorphic functions on a horizontal strip that agree on its left half agree. -/
theorem eq_of_eq_on_left_of_strip {a b : ℝ} {f g : ℂ → ℂ}
    (hf : ∀ Z : ℂ, a < Z.im → Z.im < b → DifferentiableAt ℂ f Z)
    (hg : ∀ Z : ℂ, a < Z.im → Z.im < b → DifferentiableAt ℂ g Z)
    (heq : ∀ Z : ℂ, a < Z.im → Z.im < b → Z.re < 0 → f Z = g Z) (h1 : a < X.im)
    (h2 : X.im < b) : f X = g X := by
  set S : Set ℂ := {Z | Z.im ∈ Set.Ioo a b} with hS
  have hopen : IsOpen S := isOpen_Ioo.preimage continuous_im
  have hconv : Convex ℝ S := (convex_Ioo a b).linear_preimage imLm
  have hmem : (-1 + X.im * I : ℂ) ∈ S := by
    simp only [hS, Set.mem_ofPred_eq, Set.mem_Ioo]
    simp [h1, h2]
  refine (DifferentiableOn.analyticOnNhd
      (fun Z hZ => (hf Z hZ.1 hZ.2).differentiableWithinAt) hopen).eqOn_of_preconnected_of_eventuallyEq
    (DifferentiableOn.analyticOnNhd
      (fun Z hZ => (hg Z hZ.1 hZ.2).differentiableWithinAt) hopen)
    hconv.isPreconnected hmem ?_ ⟨h1, h2⟩
  filter_upwards [hopen.mem_nhds hmem,
    (isOpen_lt continuous_re continuous_const).mem_nhds
      (show (-1 + X.im * I : ℂ).re < 0 by simp)] with Z hZ hZre
  exact heq Z hZ.1 hZ.2 hZre

/-- If a power of `u` is `v` and `1 - v` lies in the slit plane, so does `1 - u`. -/
theorem one_sub_mem_slitPlane_of_pow {u v : ℂ} {n : ℕ} (huv : u ^ n = v)
    (hv : 1 - v ∈ slitPlane) : 1 - u ∈ slitPlane := by
  by_contra hc
  simp only [mem_slitPlane_iff, not_or, not_lt, not_ne_iff, sub_re, sub_im, one_re, one_im,
    zero_sub, neg_eq_zero] at hc
  have hu : u = (u.re : ℂ) := Complex.ext (by simp) (by simp [hc.2])
  rw [← huv, hu, ← ofReal_pow, mem_slitPlane_iff] at hv
  simp only [sub_re, one_re, ofReal_re, sub_im, one_im, ofReal_im, sub_self, ne_eq, not_true,
    or_false] at hv
  linarith [one_le_pow₀ (show 1 ≤ u.re by linarith [hc.1]) (n := n)]

/-- The factors of the cyclic dilogarithm at `exp (X / K)` stay off the cut. -/
theorem one_sub_exp_div_mul_pow_mem_slitPlane (hK : 0 < K) (hKL : K.Coprime L)
    (hX : 1 - exp X ∈ slitPlane) (i : ℕ) :
    1 - exp (X / K) * rootOfUnity L K ^ i ∈ slitPlane := by
  refine one_sub_mem_slitPlane_of_pow (n := K) ?_ hX
  rw [mul_pow, ← pow_mul, mul_comm i K, pow_mul,
    (isPrimitiveRoot_rootOfUnity hK hKL.symm).pow_eq_one, one_pow, mul_one, ← exp_nat_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hK.ne')]

/-- The factors `1 - exp (X / K) q ^ i` over a period multiply to `1 - exp X`. -/
theorem prod_one_sub_exp_div_mul_pow (hK : 0 < K) (hKL : K.Coprime L) (X : ℂ) :
    ∏ i ∈ Icc 1 K, (1 - exp (X / K) * rootOfUnity L K ^ i) = 1 - exp X := by
  have hq := isPrimitiveRoot_rootOfUnity hK hKL.symm
  have h := prod_one_sub_pow_mul hq hK (exp (X / K) * rootOfUnity L K)
  rw [mul_pow, hq.pow_eq_one, mul_one, ← exp_nat_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hK.ne')] at h
  rw [← h, ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
  simp only [Nat.add_sub_cancel]
  exact Finset.prod_congr rfl fun i _ => by rw [add_comm 1 i, pow_succ]; ring

/-- The principal logarithms of the factors over a period add up to the principal logarithm of
`1 - exp X`, wherever the latter is off its cut. -/
theorem sum_log_one_sub_exp_mul_pow (hK : 0 < K) (hKL : K.Coprime L)
    (hX : 1 - exp X ∈ slitPlane) :
    ∑ i ∈ Icc 1 K, log (1 - exp (X / K) * rootOfUnity L K ^ i) = log (1 - exp X) := by
  set G : ℂ → ℂ := fun Z =>
    ∑ i ∈ Icc 1 K, log (1 - exp (Z / K) * rootOfUnity L K ^ i) - log (1 - exp Z) with hG
  have hd : ∀ Z : ℂ, 1 - exp Z ∈ slitPlane → DifferentiableAt ℂ G Z := fun Z hZ =>
    (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.clog (by fun_prop)
      (one_sub_exp_div_mul_pow_mem_slitPlane hK hKL hZ i)).sub
        (DifferentiableAt.clog (by fun_prop) hZ)
  have hexp : ∀ Z : ℂ, 1 - exp Z ∈ slitPlane → exp (G Z) = 1 := fun Z hZ => by
    simp only [hG]
    rw [exp_sub, exp_sum, Finset.prod_congr rfl fun i _ =>
      exp_log (slitPlane_ne_zero (one_sub_exp_div_mul_pow_mem_slitPlane hK hKL hZ i)),
      prod_one_sub_exp_div_mul_pow hK hKL, exp_log (slitPlane_ne_zero hZ),
      div_self (slitPlane_ne_zero hZ)]
  have hopen : IsOpen {z : ℂ | z.re < 0} := isOpen_lt continuous_re continuous_const
  have hleft : ∀ Z : ℂ, Z.re < 0 → 1 - exp Z ∈ slitPlane := fun Z hZ =>
    one_sub_exp_mem_slitPlane_of_lt (k := 0) (Or.inl hZ)
  have hder : ∀ Z : ℂ, Z.re < 0 → HasDerivAt G 0 Z := fun Z hZ => by
    have h := (hd Z (hleft Z hZ)).hasDerivAt
    have h0 : HasDerivAt (fun z => exp (G z)) 0 Z := by
      refine (hasDerivAt_const Z (1 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hZ] with z hz using hexp z (hleft z hz)
    have he := h.cexp.unique h0
    rwa [(mul_eq_zero.1 he).resolve_left (exp_ne_zero _)] at h
  have hconst : ∀ Z Z' : ℂ, Z.re < 0 → Z'.re < 0 → G Z = G Z' := fun Z Z' hZ hZ' =>
    (convex_halfSpace_re_lt 0).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (fun z hz => (hder z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_of_isOpen hopen hz]
        exact ((hder z hz).hasFDerivAt.fderiv).trans (by ext; simp))
      hZ hZ'
  have hzero : ∀ Z : ℂ, Z.re < 0 → G Z = 0 := fun Z hZ => by
    have hlim : ∀ (n : ℕ), 0 < n → ∀ c : ℂ,
        Tendsto (fun r : ℝ => log (1 - exp (-(r : ℂ) / n) * c)) atTop (𝓝 0) := fun n hn c => by
      have h0 : Tendsto (fun r : ℝ => exp (-(r : ℂ) / n)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [norm_exp, div_natCast_re, neg_re, ofReal_re]
        exact Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.atBot_div_const (Nat.cast_pos.2 hn : (0 : ℝ) < n))
      have h1 : Tendsto (fun r : ℝ => 1 - exp (-(r : ℂ) / n) * c) atTop (𝓝 1) := by
        simpa using (h0.mul_const c).const_sub 1
      simpa [Function.comp_def] using (continuousAt_clog one_mem_slitPlane).tendsto.comp h1
    have hG0 : Tendsto (fun r : ℝ => G (-(r : ℂ))) atTop (𝓝 0) := by
      have h2 := hlim 1 one_pos 1
      simp only [Nat.cast_one, div_one, mul_one] at h2
      simpa [hG] using (tendsto_finsetSum (Icc 1 K) fun i _ =>
        hlim K hK (rootOfUnity L K ^ i)).sub h2
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hG0
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact hconst Z _ hZ (by simpa using hr)
  refine sub_eq_zero.1 (show G X = 0 from ?_)
  rcases re_neg_or_exists_strip hX with h | ⟨k, h1, h2⟩
  · exact hzero X h
  · exact eq_of_eq_on_left_of_strip (g := fun _ => 0)
      (fun Z a b => hd Z (one_sub_exp_mem_slitPlane_of_lt (Or.inr ⟨a, b⟩)))
      (fun Z _ _ => differentiableAt_const _) (fun Z _ _ hZ => hzero Z hZ) h1 h2

/-- At the reflected variable the rotated root variable is a rotation of `exp (X / M)`. -/
theorem rootOfUnity_pow_mul_rootVar_neg_bandArg (hM : 0 < M) (X : ℂ) (j : ℕ) :
    rootOfUnity N M ^ j * rootVar M N (-bandArg M N X) =
      exp (X / M) * rootOfUnity N M ^ (j + 1) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have e : rootVar M N (-bandArg M N X) = exp (X / M) * rootOfUnity N M := by
    rw [rootVar, bandArg, rootOfUnity, ← exp_add, neg_mul, ← exp_add, ← neg_one_mul,
      ← exp_pi_mul_I, ← exp_add]
    refine exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
    push_cast
    field_simp
    ring
  rw [e, pow_succ]
  ring

/-- The left exponent is holomorphic wherever `exp X` is off the ray `[1, ∞)`. -/
theorem differentiableAt_leftExponent_of_mem_slitPlane (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) (hX : 1 - exp X ∈ slitPlane) :
    DifferentiableAt ℂ (leftExponent M N) X := by
  have hsum : ∀ {K L : ℕ}, 0 < K → K.Coprime L → DifferentiableAt ℂ (fun Z =>
      ∑ j ∈ Ico 1 K, log (1 - rootOfUnity L K ^ j * rootVar K L (-bandArg K L Z)) *
        ((j : ℂ) / K)) X := fun {K L} hK hKL =>
    DifferentiableAt.fun_sum fun j _ => DifferentiableAt.mul_const (DifferentiableAt.clog
      (by unfold rootVar bandArg; fun_prop) (rootOfUnity_pow_mul_rootVar_neg_bandArg hK X j ▸
        one_sub_exp_div_mul_pow_mem_slitPlane hK hKL hX (j + 1))) _
  have hlog : DifferentiableAt ℂ (fun Z => log (1 - dualVar M N (-bandArg M N Z))) X := by
    refine DifferentiableAt.clog (by unfold dualVar bandArg; fun_prop) ?_
    rwa [dualVar_neg_bandArg]
  have hli : DifferentiableAt ℂ (fun Z => dilog (dualVar M N (-bandArg M N Z))) X := by
    refine (differentiableAt_dilog ?_).comp X (by unfold dualVar bandArg; fun_prop)
    rwa [dualVar_neg_bandArg]
  have hsum' : DifferentiableAt ℂ (fun Z =>
      ∑ j ∈ Ico 1 N, log (1 - rootOfUnity M N ^ j * rootVar N M (-bandArg M N Z)) *
        ((j : ℂ) / N)) X := by
    simpa only [bandArg, add_comm (N : ℂ) M] using hsum hN hMN.symm
  have h1 : DifferentiableAt ℂ (fun Z => phiQuadratic M N (bandArg M N Z)) X := by
    unfold phiQuadratic bandArg; fun_prop
  have h2 : DifferentiableAt ℂ (fun Z : ℂ =>
      Real.pi * I * ((M : ℂ) ^ 2 + (N : ℂ) ^ 2) / (12 * M * N) +
        I * (-bandArg M N Z) ^ 2 / (4 * Real.pi * M * N)) X := by unfold bandArg; fun_prop
  have hb : DifferentiableAt ℂ (fun Z => -bandArg M N Z) X := by unfold bandArg; fun_prop
  unfold leftExponent closedExponent
  exact h1.sub ((((h2.add (((hb.mul hlog).sub hli).const_mul _)).add (hlog.mul_const _)).add
    (hsum hM hMN)).add hsum')

/-- The left integrand is holomorphic wherever `exp X` is off the ray `[1, ∞)`. -/
theorem differentiableAt_leftIntegrand (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (hX : 1 - exp X ∈ slitPlane) : DifferentiableAt ℂ (leftIntegrand A B M N) X :=
  (((differentiableAt_leftExponent_of_mem_slitPlane hM hN hMN hX).const_mul _).sub
    (by unfold bandArg; fun_prop)).cexp

/-- Inside the band the continued integrand is the left closed form, off the cuts. -/
theorem bandIntegrand_eq_leftIntegrand (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (hX : 1 - exp X ∈ slitPlane) (hi : |X.im| < 2 * Real.pi) :
    bandIntegrand A B M N X = leftIntegrand A B M N X := by
  have hleft : ∀ Z : ℂ, Z.re ≤ 0 → |Z.im| < 2 * Real.pi → Z ≠ 0 →
      bandIntegrand A B M N Z = leftIntegrand A B M N Z := fun Z h1 h2 h3 =>
    bandIntegrand_eq_of_re_nonpos hM hN hMN h1 h2 h3
  rcases re_neg_or_exists_strip hX with h | ⟨k, h1, h2⟩
  · exact hleft X h.le hi (by rintro rfl; simp at h)
  · have hbd : ∀ Z : ℂ, (k : ℝ) * (2 * Real.pi) < Z.im →
        Z.im < ((k : ℝ) + 1) * (2 * Real.pi) → |Z.im| < 2 * Real.pi ∧ Z ≠ 0 := by
      obtain ⟨hi1, hi2⟩ := abs_lt.1 hi
      have hk1 : (-2 : ℝ) < k := by nlinarith [Real.pi_pos]
      have hk2 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
      norm_cast at hk1 hk2
      intro Z ha hb
      obtain rfl | rfl : k = 0 ∨ k = -1 := by omega
      · push_cast at ha hb
        refine ⟨abs_lt.2 ⟨by linarith [Real.pi_pos], by linarith⟩, fun e => ?_⟩
        rw [e, zero_im] at ha; linarith
      · push_cast at ha hb
        refine ⟨abs_lt.2 ⟨by linarith, by linarith [Real.pi_pos]⟩, fun e => ?_⟩
        rw [e, zero_im] at hb; linarith
    exact eq_of_eq_on_left_of_strip
      (fun Z a b => differentiableAt_bandIntegrand hM hN (hbd Z a b).1 (hbd Z a b).2)
      (fun Z a b => differentiableAt_leftIntegrand hM hN hMN
        (one_sub_exp_mem_slitPlane_of_lt (Or.inr ⟨a, b⟩)))
      (fun Z a b hZ => hleft Z hZ.le (hbd Z a b).1 (hbd Z a b).2) h1 h2

/-- The functional equation of the left closed form, off the cuts. -/
theorem leftIntegrand_add_two_pi_I_of_mem_slitPlane (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) (hPQ : (M : ℤ) * P + N * Q = 1) (hX : 1 - exp X ∈ slitPlane) :
    leftIntegrand A B M N (X + 2 * Real.pi * I) =
      pairTerm A B M N P Q (exp (X / N)) (exp (X / M)) 1 * leftIntegrand A B M N X := by
  rcases re_neg_or_exists_strip hX with h | ⟨k, h1, h2⟩
  · exact leftIntegrand_add_two_pi_I hM hN hMN hPQ h
  · have hmem : ∀ Z : ℂ, (k : ℝ) * (2 * Real.pi) < Z.im →
        Z.im < ((k : ℝ) + 1) * (2 * Real.pi) → 1 - exp Z ∈ slitPlane := fun Z a b =>
      one_sub_exp_mem_slitPlane_of_lt (Or.inr ⟨a, b⟩)
    refine eq_of_eq_on_left_of_strip (f := fun Z => leftIntegrand A B M N (Z + 2 * Real.pi * I))
      (g := fun Z => pairTerm A B M N P Q (exp (Z / N)) (exp (Z / M)) 1 *
        leftIntegrand A B M N Z)
      (fun Z a b => DifferentiableAt.comp (g := leftIntegrand A B M N) Z
        (differentiableAt_leftIntegrand hM hN hMN (by
          rw [exp_add, exp_two_pi_mul_I, mul_one]; exact hmem Z a b)) (by fun_prop))
      (fun Z a b => ?_) (fun Z _ _ hZ => leftIntegrand_add_two_pi_I hM hN hMN hPQ hZ) h1 h2
    have hne : exp Z ≠ 1 := fun e => slitPlane_ne_zero (hmem Z a b) (by rw [e, sub_self])
    refine (DifferentiableAt.fun_mul ?_ ?_).fun_mul
      (differentiableAt_leftIntegrand hM hN hMN (hmem Z a b))
    · exact differentiableAt_summand (u := fun Z : ℂ => exp (Z / N))
        (isPrimitiveRoot_rootOfUnity hN hMN).pow_eq_one hN (by fun_prop) (exp_ne_zero _)
        (by rwa [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN.ne')]) _
    · exact differentiableAt_summand (u := fun Z : ℂ => exp (Z / M))
        (isPrimitiveRoot_rootOfUnity hM hMN.symm).pow_eq_one hM (by fun_prop) (exp_ne_zero _)
        (by rwa [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hM.ne')]) _

/-- The sum in the closed exponent at the reflected variable through the full cyclic
dilogarithm. -/
theorem exp_rootVar_sum_neg_bandArg (hM : 0 < M) (hMN : M.Coprime N)
    (hX : 1 - exp X ∈ slitPlane) :
    exp (∑ j ∈ Ico 1 M,
        log (1 - rootOfUnity N M ^ j * rootVar M N (-bandArg M N X)) * ((j : ℂ) / M)) =
      cyclicDilogFull M (exp (X / M)) (rootOfUnity N M) *
        exp (-(log (1 - exp X) / M)) := by
  rw [cyclicDilogFull_eq_exp fun j =>
      slitPlane_ne_zero (one_sub_exp_div_mul_pow_mem_slitPlane hM hMN hX j), ← exp_add,
    ← sum_log_one_sub_exp_mul_pow hM hMN hX]
  simp only [rootOfUnity_pow_mul_rootVar_neg_bandArg hM]
  congr 1
  set F : ℕ → ℂ := fun i => log (1 - exp (X / M) * rootOfUnity N M ^ i) with hF
  have e : ∑ i ∈ Icc 1 M, (((i : ℂ) / M) * F i - F i / M) =
      ∑ j ∈ Ico 1 M, F (j + 1) * ((j : ℂ) / M) := by
    rw [← Finset.Ico_add_one_right_eq_Icc,
      ← Finset.sum_Ico_add' (fun i : ℕ => ((i : ℂ) / M) * F i - F i / M) 0 M 1,
      Finset.sum_eq_sum_Ico_succ_bot hM]
    simp only [zero_add, Nat.cast_one, one_div]
    rw [add_eq_right.2 (by ring)]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  simp only [hF] at e
  rw [← e, Finset.sum_sub_distrib, ← Finset.sum_div]
  ring

/-- The exponential of the left exponent through the two full cyclic dilogarithms. -/
theorem exp_leftExponent_eq (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (hX : 1 - exp X ∈ slitPlane) :
    exp (leftExponent M N X) =
      exp (I / (2 * Real.pi * M * N) * (X * log (1 - exp X) + dilog (exp X)) +
          log (1 - exp X)) /
        (cyclicDilogFull N (exp (X / N)) (rootOfUnity M N) *
          cyclicDilogFull M (exp (X / M)) (rootOfUnity N M)) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have eM := exp_rootVar_sum_neg_bandArg hM hMN hX
  have eN := exp_rootVar_sum_neg_bandArg hN hMN.symm hX
  rw [show bandArg N M X = bandArg M N X by rw [bandArg, bandArg, add_comm (N : ℂ) M]] at eN
  have hne : ∀ {K L : ℕ}, 0 < K → K.Coprime L →
      cyclicDilogFull K (exp (X / K)) (rootOfUnity L K) ≠ 0 := fun {K L} hK hKL => by
    rw [cyclicDilogFull_eq_exp fun j =>
      slitPlane_ne_zero (one_sub_exp_div_mul_pow_mem_slitPlane hK hKL hX j)]
    exact exp_ne_zero _
  rw [leftExponent, closedExponent, phiQuadratic, dualVar_neg_bandArg, eq_div_iff
    (mul_ne_zero (hne hN hMN.symm) (hne hM hMN))]
  generalize hsm : ∑ j ∈ Ico 1 M,
    log (1 - rootOfUnity N M ^ j * rootVar M N (-bandArg M N X)) * ((j : ℂ) / M) = SM at eM ⊢
  generalize hsn : ∑ j ∈ Ico 1 N,
    log (1 - rootOfUnity M N ^ j * rootVar N M (-bandArg M N X)) * ((j : ℂ) / N) = SN at eN ⊢
  set l := log (1 - exp X) with hl
  rw [show cyclicDilogFull M (exp (X / M)) (rootOfUnity N M) = exp (SM + l / M) by
      rw [exp_add, eM, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one],
    show cyclicDilogFull N (exp (X / N)) (rootOfUnity M N) = exp (SN + l / N) by
      rw [exp_add, eN, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one],
    ← exp_add, ← exp_add]
  congr 1
  rw [bandArg]
  field_simp
  linear_combination (48 * (Real.pi : ℂ) * l * ((M : ℂ) + N)) * I_sq

end StateIntegral

end
