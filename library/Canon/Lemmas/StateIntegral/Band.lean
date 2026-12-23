import Canon.Lemmas.StateIntegral.PhiContinuation
import Canon.Lemmas.StateIntegral.BandEvaluation
import Canon.Lemmas.StateIntegral.Growth

/-!
# The state integral at a rational point as a sum over saddles

With `X = 2πsw` and `x = X + iπ(M + N)` the integrand of `I_{A,B}(b)` at `b ^ 2 = M / N` continues
to the band `|Im X| < 2π`, where it is multiplied by the term of index `1` of the state sum under
`X ↦ X + 2πi` and decays at both ends. So the evaluation by saddles applies to it.

## Main results

* `StateIntegral.bandIntegrand_eq_of_re_pos`, `StateIntegral.bandIntegrand_eq_of_re_nonpos`: the
  closed forms of the continued integrand.
* `StateIntegral.bandIntegrand_add_two_pi_I`: its functional equation.
* `StateIntegral.value_eq_value`: the state integral does not depend on the height of the line.
* `StateIntegral.value_eq_finsum_saddles`: the state integral as a sum over saddles.
-/

noncomputable section

open Complex Filter Topology MeasureTheory

namespace StateIntegral

variable {A B M N : ℕ} {P Q : ℤ} {X : ℂ}

/-- The integrand of the state integral in the coordinate `X`, continued to the band. -/
def bandIntegrand (A B M N : ℕ) (X : ℂ) : ℂ :=
  bandPhi M N X ^ B * exp (-(A : ℂ) * I * bandArg M N X ^ 2 / (4 * Real.pi * M * N))

/-- The closed form of the integrand for `Re X ≤ 0`. -/
def leftIntegrand (A B M N : ℕ) (X : ℂ) : ℂ :=
  exp ((B : ℂ) * leftExponent M N X - A * I * bandArg M N X ^ 2 / (4 * Real.pi * M * N))

/-- The continued integrand is differentiable in the strip away from zero. -/
theorem differentiableAt_bandIntegrand (hM : 0 < M) (hN : 0 < N) (hX : |X.im| < 2 * Real.pi)
    (h0 : X ≠ 0) : DifferentiableAt ℂ (bandIntegrand A B M N) X :=
  ((differentiableAt_bandPhi hM hN hX h0).pow B).mul (by unfold bandArg; fun_prop)

/-- The closed form of the continued integrand to the right. -/
theorem bandIntegrand_eq_of_re_pos (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) (hX : 0 < X.re)
    (hi : |X.im| < 2 * Real.pi) :
    bandIntegrand A B M N X = exp ((B : ℂ) * closedExponent M N (bandArg M N X) -
      A * I * bandArg M N X ^ 2 / (4 * Real.pi * M * N)) := by
  rw [bandIntegrand, bandPhi_eq_exp_closedExponent hM hN hMN hX hi, ← exp_nat_mul, ← exp_add]
  congr 1
  ring

/-- The closed form of the continued integrand to the left. -/
theorem bandIntegrand_eq_of_re_nonpos (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (hX : X.re ≤ 0) (hi : |X.im| < 2 * Real.pi) (h0 : X ≠ 0) :
    bandIntegrand A B M N X = exp ((B : ℂ) * leftExponent M N X -
      A * I * bandArg M N X ^ 2 / (4 * Real.pi * M * N)) := by
  rw [bandIntegrand, bandPhi_eq_exp_leftExponent hM hN hMN hX hi h0, ← exp_nat_mul, ← exp_add]
  congr 1
  ring

/-- The left integrand is symmetric in its last two parameters. -/
theorem leftIntegrand_comm (A B M N : ℕ) : leftIntegrand A B M N = leftIntegrand A B N M := by
  funext X
  simp only [leftIntegrand, leftExponent_comm M N, bandArg, add_comm (M : ℂ) N]
  ring_nf

/-- The closed form is multiplied by a value of the gluing function under `X ↦ X + 2πiM`. -/
theorem leftIntegrand_add_shift (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) (hX : X.re < 0) :
    leftIntegrand A B M N (X + 2 * Real.pi * I * M) =
      gluingFunction A B (exp (X / N) * rootOfUnity M N) * leftIntegrand A B M N X := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hE := exp_leftExponent_add_shift hM hN hMN hX
  set w : ℂ := exp (X / N) * rootOfUnity M N with hw
  set x : ℂ := bandArg M N X with hx
  have hgauss : exp (-((A : ℂ) * I * bandArg M N (X + 2 * Real.pi * I * M) ^ 2 /
      (4 * Real.pi * M * N))) =
      (-w) ^ A * exp (-((A : ℂ) * I * x ^ 2 / (4 * Real.pi * M * N))) := by
    have hneg : -w = exp (X / N + 2 * Real.pi * I * M / N + Real.pi * I) := by
      rw [exp_add, exp_add, exp_pi_mul_I, hw, rootOfUnity]; ring
    rw [hneg, ← exp_nat_mul, ← exp_add, hx, bandArg, bandArg]
    congr 1
    field_simp
    linear_combination (-4 * (Real.pi : ℂ) * (A : ℂ) * (M : ℂ) *
      (X + 2 * Real.pi * I * M + Real.pi * I * N)) * I_sq
  have hw1 : 1 - w ≠ 0 := fun h => exp_ne_zero (leftExponent M N X) (by rw [← hE, h, mul_zero])
  have key : exp ((B : ℂ) * leftExponent M N (X + 2 * Real.pi * I * M)) * (1 - w) ^ B =
      exp ((B : ℂ) * leftExponent M N X) := by
    rw [exp_nat_mul, exp_nat_mul, ← mul_pow, hE]
  rw [leftIntegrand, leftIntegrand, sub_eq_add_neg, exp_add, sub_eq_add_neg, exp_add, hgauss,
    ← hx, ← key, gluingFunction]
  field_simp [pow_ne_zero B hw1]

/-- The closed form under `X ↦ X + 2πiMn` for an integer `n`. -/
theorem leftIntegrand_add_int_shift (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) (hX : X.re < 0)
    (n : ℤ) :
    leftIntegrand A B M N (X + 2 * Real.pi * I * M * n) =
      summand A B (exp (X / N)) (rootOfUnity M N) n * leftIntegrand A B M N X := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  set q : ℂ := rootOfUnity M N with hq
  have hq0 : q ≠ 0 := exp_ne_zero _
  have hg : ∀ j : ℤ, gluingFunction A B (exp (X / N) * q ^ j) ≠ 0 :=
    gluingFunction_orbit_ne_zero (isPrimitiveRoot_rootOfUnity hN hMN).pow_eq_one hN (exp_ne_zero _)
      (by rw [← exp_nat_mul, mul_div_cancel₀ _ hN']; exact exp_ne_one_of_re_neg hX)
  have step : ∀ k : ℤ, leftIntegrand A B M N (X + 2 * Real.pi * I * M * ((k + 1 : ℤ) : ℂ)) =
      gluingFunction A B (exp (X / N) * q ^ (k + 1)) *
        leftIntegrand A B M N (X + 2 * Real.pi * I * M * (k : ℂ)) := by
    intro k
    have h := leftIntegrand_add_shift (A := A) (B := B) hM hN hMN
      (X := X + 2 * Real.pi * I * M * (k : ℂ)) (by simpa using hX)
    rw [show X + 2 * Real.pi * I * M * (k : ℂ) + 2 * Real.pi * I * M =
      X + 2 * Real.pi * I * M * ((k + 1 : ℤ) : ℂ) by push_cast; ring] at h
    rw [h, zpow_add_one₀ hq0, hq, rootOfUnity, ← exp_int_mul, ← mul_assoc (exp (X / N)),
      ← exp_add]
    congr 4
    rw [← exp_add, ← exp_add]
    congr 1
    field_simp
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => rw [step, ih, summand_add_one hg]; ring
  | pred i ih =>
    have h1 := step (-(i : ℤ) - 1)
    have h2 := summand_add_one hg (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h1 h2
    rw [ih, h2] at h1
    refine mul_left_cancel₀ (hg (-(i : ℤ))) ?_
    linear_combination -h1

/-- The functional equation of the closed form under `X ↦ X + 2πi`. -/
theorem leftIntegrand_add_two_pi_I (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (hPQ : (M : ℤ) * P + N * Q = 1) (hX : X.re < 0) :
    leftIntegrand A B M N (X + 2 * Real.pi * I) =
      pairTerm A B M N P Q (exp (X / N)) (exp (X / M)) 1 * leftIntegrand A B M N X := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hc : (M : ℂ) * P + N * Q = 1 := by exact_mod_cast hPQ
  have h1 := leftIntegrand_add_int_shift (A := A) (B := B) hM hN hMN hX P
  have h2 := leftIntegrand_add_int_shift (A := A) (B := B) hN hM hMN.symm
    (X := X + 2 * Real.pi * I * M * P) (by simpa using hX) Q
  rw [← leftIntegrand_comm A B M N, h1] at h2
  have he : exp ((X + 2 * Real.pi * I * M * P) / M) = exp (X / M) := by
    refine exp_eq_exp_iff_exists_int.2 ⟨P, ?_⟩
    field_simp
  rw [show X + 2 * Real.pi * I * M * P + 2 * Real.pi * I * N * Q = X + 2 * Real.pi * I by
    linear_combination (2 * (Real.pi : ℂ) * I) * hc, he] at h2
  rw [h2, pairTerm, one_mul, one_mul]
  ring

/-- The exponential is not one anywhere in the lower band. -/
theorem exp_ne_one_of_mem_lowerBand (hX : X ∈ lowerBand) : exp X ≠ 1 := by
  intro h
  obtain ⟨k, hk⟩ := exp_eq_one_iff.1 h
  have him : X.im = k * (2 * Real.pi) := by rw [hk]; simp
  obtain ⟨h1, h2⟩ := hX
  rw [him] at h1 h2
  have hk0 : k < 0 := by
    by_contra h0
    have : (0 : ℝ) ≤ k := by exact_mod_cast not_lt.1 h0
    nlinarith [Real.two_pi_pos]
  have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
  nlinarith [Real.two_pi_pos]

/-- **The functional equation** of the continued integrand. -/
theorem bandIntegrand_add_two_pi_I (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (hPQ : (M : ℤ) * P + N * Q = 1) (hX : X ∈ lowerBand) :
    bandIntegrand A B M N (X + 2 * Real.pi * I) =
      pairTerm A B M N P Q (exp (X / N)) (exp (X / M)) 1 * bandIntegrand A B M N X := by
  have hup : ∀ Z ∈ lowerBand, |(Z + 2 * Real.pi * I).im| < 2 * Real.pi ∧
      Z + 2 * Real.pi * I ≠ 0 := by
    intro Z hZ
    obtain ⟨h1, h2⟩ := hZ
    have him : (Z + 2 * Real.pi * I).im = Z.im + 2 * Real.pi := by simp
    refine ⟨?_, fun h => ?_⟩
    · rw [him, abs_lt]; constructor <;> linarith [Real.pi_pos]
    · rw [h, zero_im] at him; linarith
  have hne : ∀ Z ∈ lowerBand, Z ≠ 0 := fun Z hZ h => by simpa [h] using hZ.2
  have hd1 : DifferentiableOn ℂ (fun Z => bandIntegrand A B M N (Z + 2 * Real.pi * I)) lowerBand :=
    fun Z hZ => ((differentiableAt_bandIntegrand hM hN (hup Z hZ).1 (hup Z hZ).2).comp Z
      (differentiableAt_id.add_const _)).differentiableWithinAt
  have hd2 : DifferentiableOn ℂ (fun Z => pairTerm A B M N P Q (exp (Z / N)) (exp (Z / M)) 1 *
      bandIntegrand A B M N Z) lowerBand := by
    intro Z hZ
    refine (DifferentiableAt.fun_mul (DifferentiableAt.fun_mul ?_ ?_)
      (differentiableAt_bandIntegrand hM hN (lowerBand_subset hZ)
        (hne Z hZ))).differentiableWithinAt
    · refine differentiableAt_summand (u := fun Z => exp (Z / N))
        (isPrimitiveRoot_rootOfUnity hN hMN).pow_eq_one hN (by fun_prop) (exp_ne_zero _) ?_ _
      rw [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN.ne')]
      exact exp_ne_one_of_mem_lowerBand hZ
    · refine differentiableAt_summand (u := fun Z => exp (Z / M))
        (isPrimitiveRoot_rootOfUnity hM hMN.symm).pow_eq_one hM (by fun_prop) (exp_ne_zero _) ?_ _
      rw [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hM.ne')]
      exact exp_ne_one_of_mem_lowerBand hZ
  have hmem : (-1 - Real.pi * I : ℂ) ∈ lowerBand := by
    simp [lowerBand, Set.mem_Ioo, Real.pi_pos]
  refine (hd1.analyticOnNhd isOpen_lowerBand).eqOn_of_preconnected_of_eventuallyEq
    (hd2.analyticOnNhd isOpen_lowerBand) convex_lowerBand.isPreconnected hmem ?_ hX
  filter_upwards [isOpen_lowerBand.mem_nhds hmem,
    (isOpen_lt continuous_re continuous_const).mem_nhds
      (show (-1 - Real.pi * I : ℂ).re < 0 by simp)] with Z hZ hZre
  rw [bandIntegrand_eq_of_re_nonpos hM hN hMN (le_of_lt (by simpa using hZre)) (hup Z hZ).1
      (hup Z hZ).2,
    bandIntegrand_eq_of_re_nonpos hM hN hMN (le_of_lt hZre) (lowerBand_subset hZ) (hne Z hZ)]
  exact leftIntegrand_add_two_pi_I hM hN hMN hPQ hZre

/-- The decay of a product `u ^ B G` with the norms of the integrand of a state integral. -/
theorem norm_pow_mul_le (hA : 0 < A) (hAB : A < B) {u G : ℂ} {K x y a : ℝ} (hK : 0 ≤ K)
    (ha : 0 ≤ a) (hy : a ≤ y) (hu : ‖u‖ ≤ K * Real.exp (-(max x 0 * y)))
    (hG : ‖G‖ = Real.exp (A * x * y)) : ‖u ^ B * G‖ ≤ K ^ B * Real.exp (-(a * |x|)) := by
  have hA' : (1 : ℝ) ≤ A := Nat.one_le_cast.2 hA
  have hB' : (A : ℝ) + 1 ≤ B := by exact_mod_cast hAB
  rw [norm_mul, norm_pow, hG]
  calc ‖u‖ ^ B * Real.exp (A * x * y)
      ≤ (K * Real.exp (-(max x 0 * y))) ^ B * Real.exp (A * x * y) := by gcongr
    _ = K ^ B * Real.exp ((A * x - B * max x 0) * y) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      ring_nf
    _ ≤ K ^ B * Real.exp (-(a * |x|)) := by
      gcongr
      rcases le_total x 0 with h | h
      · rw [max_eq_right h, abs_of_nonpos h]
        nlinarith [mul_nonneg (sub_nonneg.2 hA') (neg_nonneg.2 h)]
      · rw [max_eq_left h, abs_of_nonneg h]
        nlinarith [mul_le_mul_of_nonneg_right hB' h]

/-- The state integral does not depend on the height of the line in the upper half of the
strip. -/
theorem value_eq_value {b ε ε' : ℝ} (hA : 0 < A) (hAB : A < B) (hb : 0 < b) (h0 : 0 < ε)
    (h1 : ε < (b + b⁻¹) / 2) (h0' : 0 < ε') (h1' : ε' < (b + b⁻¹) / 2) :
    value A B b ε = value A B b ε' := by
  wlog hle : ε ≤ ε' generalizing ε ε'
  · exact (this h0' h1' h0 h1 (le_of_not_ge hle)).symm
  set F : ℂ → ℂ := fun z => faddeevPhi b z ^ B * exp (-(A : ℂ) * Real.pi * I * z ^ 2) with hF
  obtain ⟨K, hK0, hK⟩ := exists_bound_faddeevPhi_of_re_nonpos hb h1'
  obtain ⟨K', hK0', hK'⟩ := exists_bound_faddeevPhi_of_re_nonneg hb h1'
  have hd : ∀ z : ℂ, ε ≤ z.im → z.im ≤ ε' → z ∉ (∅ : Finset ℂ) → DifferentiableAt ℂ F z :=
    fun z h2 h3 _ => ((differentiableAt_faddeevPhi hb
      (by rw [abs_of_pos (h0.trans_le h2)]; linarith)).pow B).mul (by fun_prop)
  have hbound : ∀ z : ℂ, ε ≤ z.im → z.im ≤ ε' →
      ‖F z‖ ≤ max K K' ^ B * Real.exp (-(ε * |2 * Real.pi * z.re|)) := by
    intro z h2 h3
    have him : |z.im| ≤ ε' := by rwa [abs_of_pos (h0.trans_le h2)]
    refine norm_pow_mul_le hA hAB (K := max K K') (x := 2 * Real.pi * z.re)
      (hK0.le.trans (le_max_left _ _)) h0.le h2 ?_ ?_
    · rcases le_total z.re 0 with h | h
      · rw [max_eq_right (show 2 * Real.pi * z.re ≤ 0 by nlinarith [Real.pi_pos]), zero_mul,
          neg_zero, Real.exp_zero, mul_one]
        exact (hK z h him).2.trans (le_max_left _ _)
      · rw [max_eq_left (show 0 ≤ 2 * Real.pi * z.re by positivity)]
        refine (hK' z h him).2.trans ?_
        gcongr
        exact le_max_right _ _
    · rw [norm_exp]
      congr 1
      simp [pow_two]
      ring
  have hend : ∀ η > 0, ∃ R, ∀ z : ℂ, ε ≤ z.im → z.im ≤ ε' → R ≤ |z.re| → ‖F z‖ ≤ η := by
    intro η hη
    have ht : Tendsto (fun R => max K K' ^ B * Real.exp (-(ε * (2 * Real.pi) * R)))
        atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (show 0 < ε * (2 * Real.pi) by positivity)))).const_mul
          (max K K' ^ B)
    obtain ⟨R, hR⟩ := eventually_atTop.1 (ht.eventually (eventually_le_nhds hη))
    refine ⟨R, fun z h2 h3 h4 => (hbound z h2 h3).trans (le_trans (le_of_eq ?_) (hR _ h4))⟩
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    ring_nf
  have hi := integrable_integrand (A := A) (B := B) hA hAB hb h0 h1
  have hi' := integrable_integrand (A := A) (B := B) hA hAB hb h0' h1'
  have h := integral_sub_eq_sum_residues (F := F) (a := ε) (b := ε') hle ∅ (fun _ => 0) (by simp)
    hd (by simp) hend (hi.sub hi')
  rw [Finset.sum_empty, mul_zero] at h
  exact sub_eq_zero.1 ((integral_sub hi hi').symm.trans h)

/-- At both ends of the band the continued integrand decays exponentially. -/
theorem exists_bound_bandIntegrand (hA : 0 < A) (hAB : A < B) (hM : 0 < M) (hN : 0 < N)
    {a c : ℝ} (ha : -(2 * Real.pi) < a) (hc : c < 2 * Real.pi) :
    ∃ C δ R : ℝ, 0 < δ ∧ ∀ X : ℂ, a ≤ X.im → X.im ≤ c → R ≤ |X.re| →
      ‖bandIntegrand A B M N X‖ ≤ C * Real.exp (-(δ * |X.re|)) := by
  have hb := ratB_pos hM hN
  have hs := ratS_pos hM hN
  have hM' : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM
  have hN' : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hπ := Real.pi_pos
  set Y : ℝ := max |a + Real.pi * (N - M)| |c + Real.pi * (N - M)| / (2 * Real.pi * ratS M N)
  by_cases hac : a ≤ c
  swap
  · exact ⟨0, 1, 0, one_pos, fun X h1 h2 _ => absurd (h1.trans h2) hac⟩
  have hY : Y < (ratB M N + (ratB M N)⁻¹) / 2 := by
    rw [ratB_inv_eq_div hM hN, ratB_eq_div hM hN, ← add_div, div_div,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : |a + Real.pi * (N - M)| < Real.pi * (M + N) := by
      rw [abs_lt]; constructor <;> nlinarith
    have h2 : |c + Real.pi * (N - M)| < Real.pi * (M + N) := by
      rw [abs_lt]; constructor <;> nlinarith
    nlinarith [mul_lt_mul_of_pos_right (max_lt h1 h2) hs]
  obtain ⟨K, hK0, hK⟩ := exists_bound_faddeevPhi_of_re_nonpos hb hY
  obtain ⟨K', hK0', hK'⟩ := exists_bound_faddeevPhi_of_re_nonneg hb hY
  have hden : 0 < 2 * Real.pi * M * N := by positivity
  refine ⟨(2 * max K K') ^ B, (a + Real.pi * (M + N)) / (2 * Real.pi * M * N), N * Real.log 2,
    div_pos (by nlinarith) hden, fun X h1 h2 hR => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc, show |X.re| / (2 * Real.pi * M * N) =
    |X.re / (2 * Real.pi * M * N)| by rw [abs_div, abs_of_pos hden]]
  refine norm_pow_mul_le hA hAB (y := X.im + Real.pi * (M + N)) (by positivity) (by nlinarith)
    (by linarith) ?_ ?_
  · set z := ratPoint M N (bandArg M N (X - 2 * Real.pi * I * M)) with hz
    have hzre : z.re = X.re / (2 * Real.pi * ratS M N) := by
      simp [hz, ratPoint_re, bandArg_re]
    have hzim : z.im = (X.im + Real.pi * (N - M)) / (2 * Real.pi * ratS M N) := by
      rw [hz, ratPoint_im, bandArg_im]
      simp
      ring
    have hzY : |z.im| ≤ Y := by
      rw [hzim, abs_div, abs_of_pos (show 0 < 2 * Real.pi * ratS M N by positivity)]
      refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (by positivity)
      · have := (neg_le_neg (le_max_left _ |c + Real.pi * (N - M)|)).trans
          (neg_abs_le (a + Real.pi * (N - M)))
        linarith
      · exact le_trans (by linarith) ((le_abs_self _).trans (le_max_right _ _))
    have hlog : Real.log 2 ≤ |X.re| / N := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hexp : ‖exp (X / N)‖ = Real.exp (X.re / N) := by rw [norm_exp, div_natCast_re]
    rcases le_total X.re 0 with h | h
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h hden.le), zero_mul, neg_zero,
        Real.exp_zero, mul_one, bandPhi, norm_div, shiftedPhi, ← hz]
      have hsmall : ‖exp (X / N)‖ ≤ 1 / 2 := by
        rw [hexp, one_div, ← Real.exp_log two_pos, ← Real.exp_neg, Real.exp_le_exp]
        rw [abs_of_nonpos h, neg_div] at hlog
        linarith
      have hden2 : 1 / 2 ≤ ‖1 - exp (X / N)‖ := by
        have := norm_sub_norm_le (1 : ℂ) (exp (X / N))
        rw [norm_one] at this
        linarith
      calc ‖faddeevPhi (ratB M N) z‖ / ‖1 - exp (X / N)‖
          ≤ max K K' / (1 / 2) := by
            gcongr
            exact (hK z (hzre ▸ div_nonpos_of_nonpos_of_nonneg h (by positivity)) hzY).2.trans
              (le_max_left _ _)
        _ = 2 * max K K' := by ring
    · rw [max_eq_left (div_nonneg h hden.le), bandPhi, norm_div, shiftedPhi, ← hz]
      have hbig : 2 ≤ Real.exp (X.re / N) := by
        rw [← Real.exp_log two_pos, Real.exp_le_exp]
        rwa [abs_of_nonneg h] at hlog
      have hden2 : Real.exp (X.re / N) / 2 ≤ ‖1 - exp (X / N)‖ := by
        have := norm_sub_norm_le (exp (X / N)) 1
        rw [norm_one, norm_sub_rev, hexp] at this
        linarith
      calc ‖faddeevPhi (ratB M N) z‖ / ‖1 - exp (X / N)‖
          ≤ max K K' * Real.exp (-(2 * Real.pi * z.re * z.im)) / (Real.exp (X.re / N) / 2) := by
            gcongr
            exact (hK' z (hzre ▸ div_nonneg h (by positivity)) hzY).2.trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
        _ = 2 * max K K' *
            Real.exp (-(X.re / (2 * Real.pi * M * N) * (X.im + Real.pi * (M + N)))) := by
            have hsq := ratS_mul_self M N
            rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.exp_neg, mul_comm _ (2 : ℝ),
              ← mul_assoc 2, mul_assoc _ (Real.exp _), ← Real.exp_add, hzre, hzim]
            congr 2
            field_simp
            linear_combination (X.re * (X.im + Real.pi * N - Real.pi * M)) * hsq
  · rw [norm_exp, show -(A : ℂ) * I * bandArg M N X ^ 2 / (4 * Real.pi * M * N) =
      -(A : ℂ) * I * bandArg M N X ^ 2 / ((4 * Real.pi * M * N : ℝ) : ℂ) by push_cast; rfl,
      div_ofReal_re]
    congr 1
    simp [pow_two, bandArg_re, bandArg_im]
    field_simp
    ring

/-- At the origin the continued integrand has a pole of order at most `B`. -/
theorem tendsto_pow_mul_bandIntegrand (hM : 0 < M) (hN : 0 < N) {c : ℂ} (hc : c ≠ 0) :
    ∃ L, Tendsto (fun w => w ^ B * bandIntegrand A B M N (c * w)) (𝓝[≠] 0) (𝓝 L) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  obtain ⟨hlo, hhi⟩ := sub_shift_im_mem hM hN (X := 0) (by simp [Real.pi_pos])
  have hd0 : HasDerivAt (fun w : ℂ => 1 - exp (c * w / N)) (-(c / N)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).const_mul c).div_const (N : ℂ)).cexp.const_sub 1
  have hslope : Tendsto (fun w : ℂ => (1 - exp (c * w / N)) / w) (𝓝[≠] 0) (𝓝 (-(c / N))) := by
    refine hd0.tendsto_slope.congr fun w => ?_
    simp [slope_def_field]
  have hphi : ContinuousAt (fun w => shiftedPhi M N (c * w - 2 * Real.pi * I * M)) 0 :=
    ContinuousAt.comp (g := shiftedPhi M N)
      (by simpa using (differentiableAt_shiftedPhi hM hN hlo hhi).continuousAt) (by fun_prop)
  have hg : ContinuousAt (fun w => exp (-(A : ℂ) * I * bandArg M N (c * w) ^ 2 /
      (4 * Real.pi * M * N))) 0 := by unfold bandArg; fun_prop
  refine ⟨_, ((((hphi.tendsto.mono_left nhdsWithin_le_nhds).div hslope
    (by simp [hc, hN'])).pow B).mul (hg.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw0 : w ≠ 0 := hw
  simp only [Pi.div_apply, bandIntegrand, bandPhi, div_pow, div_div_eq_mul_div, mul_pow]
  ring

/-- On a line below the band the continued integrand is the integrand of the state integral. -/
theorem bandIntegrand_line (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) {h : ℝ} (hh : -1 < h)
    (hh' : h < 0) (t : ℝ) :
    bandIntegrand A B M N (2 * Real.pi * ratS M N * (t + (h / ratS M N : ℝ) * I)) =
      integrand A B (ratB M N) ((M + N + 2 * h) / (2 * ratS M N)) t := by
  have hs := ratS_pos hM hN
  have hs' : (ratS M N : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have him : (2 * Real.pi * ratS M N * ((t : ℂ) + (h / ratS M N : ℝ) * I)).im =
      2 * Real.pi * h := by
    simp
    field_simp
  have hlow : (2 * Real.pi * ratS M N * ((t : ℂ) + (h / ratS M N : ℝ) * I)) ∈ lowerBand := by
    simp only [lowerBand, Set.mem_ofPred_eq, him, Set.mem_Ioo]
    constructor <;> nlinarith [Real.pi_pos]
  set z : ℂ := (t : ℂ) + (((M + N + 2 * h) / (2 * ratS M N) : ℝ) : ℂ) * I with hz
  have hx : bandArg M N (2 * Real.pi * ratS M N * ((t : ℂ) + (h / ratS M N : ℝ) * I)) =
      2 * Real.pi * ratS M N * z := by
    rw [hz, bandArg]
    push_cast
    field_simp
    ring
  rw [bandIntegrand, integrand, bandPhi_eq_shiftedPhi hM hN hMN hlow, shiftedPhi, hx, ← hz,
    ratPoint, mul_div_cancel_left₀ _ (by simp [hπ, hs.ne'])]
  congr 2
  have hsq : (ratS M N : ℂ) ^ 2 = (M : ℂ) * N := by
    rw [sq, ← ofReal_mul, ratS_mul_self]; push_cast; ring
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [mul_pow, mul_pow, mul_pow, hsq]
  field_simp
  ring

/-- **The state integral at a rational point** is a finite sum over saddles. -/
theorem value_eq_finsum_saddles (hA : 0 < A) (hAB : A < B) (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) (hPQ : (M : ℤ) * P + N * Q = 1) {h : ℝ} (hh : -1 < h) (hh' : h < 0)
    (hgen : ∀ w : ℂ, ratS M N * w.im = h →
      gluingFunction A B (exp (2 * Real.pi * ratS M N * w)) ≠ 1)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < (ratB M N + (ratB M N)⁻¹) / 2) :
    value A B (ratB M N) ε = (I * (ratS M N : ℂ))⁻¹ *
      ∑ᶠ w ∈ saddles A B (ratS M N) h,
        bandIntegrand A B M N (2 * Real.pi * ratS M N * w) *
            bandSum A B M N P Q (ratS M N) w /
          ((A : ℂ) + B * exp (2 * Real.pi * ratS M N * w) /
            (1 - exp (2 * Real.pi * ratS M N * w))) := by
  have hb := ratB_pos hM hN
  have hs := ratS_pos hM hN
  have hπ := Real.pi_pos
  set s := ratS M N with hsdef
  have hc : (2 * (Real.pi : ℂ) * s) ≠ 0 := by simp [Real.pi_ne_zero, hs.ne']
  have hM' : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM
  have hN' : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hεh : 0 < (M + N + 2 * h) / (2 * s) := div_pos (by linarith) (by positivity)
  have hεh' : (M + N + 2 * h) / (2 * s) < (ratB M N + (ratB M N)⁻¹) / 2 := by
    rw [ratB_inv_eq_div hM hN, ratB_eq_div hM hN, ← add_div, div_div, mul_comm _ (2 : ℝ)]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have him : ∀ w : ℂ, (2 * Real.pi * s * w).im = 2 * Real.pi * (s * w.im) := fun w => by
    simp; ring
  have hre : ∀ w : ℂ, (2 * Real.pi * s * w).re = 2 * Real.pi * s * w.re := fun w => by simp
  rw [value_eq_value hA hAB hb hε hε' hεh hεh', value]
  refine (integral_congr_ae (Eventually.of_forall fun t =>
    (bandIntegrand_line hM hN hMN hh hh' t).symm)).trans ?_
  refine integral_eq_finsum_saddles hA hAB hM hN hMN hPQ hs (by rw [sq, hsdef, ratS_mul_self])
    hh hh' hgen (f := fun w => bandIntegrand A B M N (2 * Real.pi * s * w)) ?_
    (tendsto_pow_mul_bandIntegrand hM hN hc) ?_ ?_ ?_
  · intro w h1 h2 hw
    refine (differentiableAt_bandIntegrand hM hN ?_ (mul_ne_zero hc hw)).comp w (by fun_prop)
    rw [him, abs_lt]
    constructor <;> nlinarith
  · intro w hw
    have hX : 2 * (Real.pi : ℂ) * s * w ∈ lowerBand := by
      simp only [lowerBand, Set.mem_ofPred_eq, him, hw, Set.mem_Ioo]
      constructor <;> nlinarith
    simp only [show 2 * (Real.pi : ℂ) * s * (w + I / s) =
      2 * Real.pi * s * w + 2 * Real.pi * I by
        field_simp [ofReal_ne_zero.2 hs.ne']]
    rw [bandIntegrand_add_two_pi_I hM hN hMN hPQ hX]
    ring
  · intro η hη
    obtain ⟨C, δ, R, hδ, hC⟩ := exists_bound_bandIntegrand (A := A) (B := B) hA hAB hM hN
      (a := 2 * Real.pi * h) (c := 2 * Real.pi * (h + 1)) (by nlinarith) (by nlinarith)
    have ht : Tendsto (fun r => C * Real.exp (-(δ * (2 * Real.pi * s) * r))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (show 0 < δ * (2 * Real.pi * s) by positivity)))).const_mul C
    obtain ⟨R', hR'⟩ := eventually_atTop.1 (ht.eventually (eventually_le_nhds hη))
    refine ⟨max R' (R / (2 * Real.pi * s)), fun w h1 h2 h3 => ?_⟩
    have habs : |(2 * Real.pi * s * w).re| = 2 * Real.pi * s * |w.re| := by
      rw [hre, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * s)]
    have hR : R ≤ |(2 * Real.pi * s * w).re| := by
      rw [habs, ← div_le_iff₀' (by positivity)]
      exact (le_max_right _ _).trans h3
    refine (hC _ (by rw [him]; nlinarith) (by rw [him]; nlinarith) hR).trans (le_trans
      (le_of_eq ?_) (hR' _ ((le_max_left _ _).trans h3)))
    rw [habs]
    ring_nf
  · exact (integrable_integrand hA hAB hb hεh hεh').congr
      (Eventually.of_forall fun t => (bandIntegrand_line hM hN hMN hh hh' t).symm)

end StateIntegral

end
