import Canon.NumberTheory.ModularForms.CM.Lacunary
import Canon.NumberTheory.ModularForms.CM.Period
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime

open Complex Filter Topology MvPolynomial BinaryQuadraticForm
open scoped Real UpperHalfPlane

namespace LacunarySanity

/-- The coefficients of `[a, b, c]` are `a`, `b`, `c`. -/
theorem coeffs_mk (a b c : ℤ) :
    (mk a b c).coeffA = a ∧ (mk a b c).coeffB = b ∧ (mk a b c).coeffC = c := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [coeffA, coeffB, coeffC, QuadraticMap.polar]
  ring

/-- A nonzero vector of `ℤ²` has a nonzero coordinate. -/
theorem ne_zero_or_ne_zero {v : Fin 2 → ℤ} (hv : v ≠ 0) : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
  by_contra h
  push Not at h
  exact hv (funext fun i => by fin_cases i <;> simp [h.1, h.2])

/-- `x² + y²` is positive definite on `ℤ²`. -/
theorem posDef_mk_one_zero_one : QuadraticMap.PosDef (mk (1 : ℤ) 0 1) := by
  intro v hv
  simp only [mk_apply]
  rcases ne_zero_or_ne_zero hv with h | h
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (v 1)]
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (v 0)]

/-- `x² + xy + y²` is positive definite on `ℤ²`. -/
theorem posDef_mk_one_one_one : QuadraticMap.PosDef (mk (1 : ℤ) 1 1) := by
  intro v hv
  simp only [mk_apply]
  rcases ne_zero_or_ne_zero hv with h | h
  · nlinarith [mul_self_pos.2 h, sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
  · nlinarith [mul_self_pos.2 h, sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]

/-- `(a + ib)^d` is spherical of degree `d` for `a² + b²` (Gram matrix `!![2, 0; 0, 2]`). -/
theorem isSpherical_gaussian (d : ℕ) :
    Matrix.IsSpherical !![2 * (mk (1 : ℤ) 0 1).coeffA, (mk (1 : ℤ) 0 1).coeffB;
      (mk (1 : ℤ) 0 1).coeffB, 2 * (mk (1 : ℤ) 0 1).coeffC] d
      ((X 0 + C I * X 1 : MvPolynomial (Fin 2) ℂ) ^ d) := by
  obtain ⟨ha, hb, hc⟩ := coeffs_mk 1 0 1
  rw [ha, hb, hc]
  refine ⟨by simpa using ((isHomogeneous_X ℂ 0).add (isHomogeneous_C_mul_X I 1)).pow d, ?_⟩
  have hI : (C I : MvPolynomial (Fin 2) ℂ) * C I = -1 := by
    rw [← map_mul, I_mul_I, map_neg, map_one]
  have hL0 : pderiv 0 (X 0 + C I * X 1 : MvPolynomial (Fin 2) ℂ) = C 1 := by
    simp [pderiv_X]
  have hL1 : pderiv 1 (X 0 + C I * X 1 : MvPolynomial (Fin 2) ℂ) = C I := by
    simp [pderiv_X]
  have hpow : ∀ (i : Fin 2) (a : ℂ) (n : ℕ),
      pderiv i (X 0 + C I * X 1 : MvPolynomial (Fin 2) ℂ) = C a →
      pderiv i ((X 0 + C I * X 1 : MvPolynomial (Fin 2) ℂ) ^ (n + 1)) =
        C (((n : ℂ) + 1) * a) * (X 0 + C I * X 1) ^ n := by
    intro i a n h
    rw [Derivation.leibniz_pow, h, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, map_mul,
      map_add, map_natCast, map_one]
    push_cast
    ring
  rcases d with _ | _ | d
  · simp [Matrix.adjugate_fin_two_of]
  · simp [Fin.sum_univ_two, Matrix.adjugate_fin_two_of, pderiv_X, Pi.single_apply]
  · simp only [Fin.sum_univ_two]
    rw [hpow 0 1 (d + 1) hL0, hpow 1 I (d + 1) hL1]
    simp only [pderiv_C_mul]
    rw [hpow 0 1 d hL0, hpow 1 I d hL1]
    simp [Matrix.adjugate_fin_two_of, MvPolynomial.smul_eq_C_mul]
    linear_combination (C 2 * ((d : MvPolynomial (Fin 2) ℂ) + 2) *
      ((d : MvPolynomial (Fin 2) ℂ) + 1) * (X 0 + C I * X 1) ^ d) * hI

/-- `2x² + 2xy − y²` is spherical of degree `2` for `x² + xy + y²` (Gram matrix
`!![2, 1; 1, 2]`): it is the real part of `2(x + ωy)²`, `ω = e^{πi/3}`. -/
theorem isSpherical_eisenstein :
    Matrix.IsSpherical !![2 * (mk (1 : ℤ) 1 1).coeffA, (mk (1 : ℤ) 1 1).coeffB;
      (mk (1 : ℤ) 1 1).coeffB, 2 * (mk (1 : ℤ) 1 1).coeffC] 2
      (C 2 * X 0 ^ 2 + C 2 * (X 0 * X 1) - X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) := by
  obtain ⟨ha, hb, hc⟩ := coeffs_mk 1 1 1
  rw [ha, hb, hc]
  refine ⟨((isHomogeneous_C_mul_X_pow (2 : ℂ) 0 2).add
    (((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1)).C_mul 2)).sub (isHomogeneous_X_pow 1 2), ?_⟩
  have h2 : ∀ i : Fin 2, pderiv i (2 : MvPolynomial (Fin 2) ℂ) = 0 := fun i => by
    rw [← map_ofNat C 2, pderiv_C]
  have hC2 : (C 2 : MvPolynomial (Fin 2) ℂ) = 2 := map_ofNat C 2
  norm_num [Fin.sum_univ_two, Matrix.adjugate_fin_two_of, Derivation.leibniz_pow,
    Derivation.leibniz, pderiv_X, pderiv_C, Pi.single_apply, MvPolynomial.smul_eq_C_mul, h2, hC2]

/-- Test (Zagier (107)): a modular form of weight `d + 1` whose function is
`θ_{ψ_d}(z) = Σ_{a ≡ 1 (4), b ≡ 0 (2)} (a + ib)^d q^{a² + b²}` is a CM modular form. -/
theorem isCM_of_eq_cmTheta (d : ℕ) {Γ : Subgroup (GL (Fin 2) ℝ)}
    (f : ModularForm Γ ((d : ℤ) + 1))
    (hf : ∀ z : ℍ, f z = ∑' x : Fin 2 → ℤ,
      (if x 0 % 4 = 1 ∧ x 1 % 2 = 0 then ((x 0 : ℂ) + I * x 1) ^ d else 0) *
        cexp (2 * π * I * ((x 0 ^ 2 + x 1 ^ 2 : ℤ) : ℂ) * z)) :
    f.IsCM := by
  refine ⟨d, 1, 4, 1, fun _ => mk 1 0 1, fun _ => (X 0 + C I * X 1) ^ d,
    fun _ => {v | v 0 = ((1 : ℤ) : ZMod 4) ∧ (v 1 = ((0 : ℤ) : ZMod 4) ∨
      v 1 = ((2 : ℤ) : ZMod 4))}, rfl, by norm_num, by norm_num,
    fun _ => posDef_mk_one_zero_one, fun _ => isSpherical_gaussian d, fun z => ?_⟩
  rw [hf z]
  simp only [Fin.sum_univ_one, mk_apply, Nat.cast_one, div_one, Set.mem_ofPred_eq,
    ZMod.intCast_eq_intCast_iff']
  refine tsum_congr fun x => ?_
  congr 1
  · split_ifs with h1 h2 h2
    · simp
    · exfalso; omega
    · exfalso; omega
    · rfl
  · congr 1; push_cast; ring

/-- A CM form with a non-diagonal form: a modular form of weight `3` whose function is the theta
series `Σ_{(x,y) ∈ ℤ²} (2x² + 2xy − y²) q^{x² + xy + y²}` is CM. -/
theorem isCM_of_eq_theta_eisenstein {Γ : Subgroup (GL (Fin 2) ℝ)} (f : ModularForm Γ 3)
    (hf : ∀ z : ℍ, f z = ∑' x : Fin 2 → ℤ,
      ((2 * x 0 ^ 2 + 2 * x 0 * x 1 - x 1 ^ 2 : ℤ) : ℂ) *
        cexp (2 * π * I * ((x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 : ℤ) : ℂ) * z)) :
    f.IsCM := by
  refine ⟨2, 1, 1, 1, fun _ => mk 1 1 1,
    fun _ => C 2 * X 0 ^ 2 + C 2 * (X 0 * X 1) - X 1 ^ 2, fun _ => Set.univ, by norm_num,
    one_pos, one_pos, fun _ => posDef_mk_one_one_one, fun _ => isSpherical_eisenstein,
    fun z => ?_⟩
  rw [hf z]
  simp only [Fin.sum_univ_one, mk_apply, Nat.cast_one, div_one, Set.mem_univ, if_true]
  refine tsum_congr fun x => ?_
  congr 1
  · simp
    ring
  · congr 1; push_cast; ring

/-- Degenerate case: no modular form of weight `0` (not even `0`) is CM. -/
theorem not_isCM_weight_zero {Γ : Subgroup (GL (Fin 2) ℝ)} (f : ModularForm Γ 0) :
    ¬ f.IsCM := by
  rintro ⟨d, -, -, -, -, -, -, hk, -⟩
  omega

/-- Degenerate case: the zero form is lacunary. -/
theorem isLacunary_zero {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} :
    (0 : ModularForm Γ k).IsLacunary := by
  unfold ModularForm.IsLacunary
  simp [UpperHalfPlane.qExpansion_zero]

/-- At most `√n + 1` of the numbers `< n` are squares. -/
theorem card_filter_isSquare_le (P : ℕ → Prop) [DecidablePred P] (hP : ∀ m, P m → IsSquare m)
    (n : ℕ) : ((Finset.range n).filter P).card ≤ Nat.sqrt n + 1 := by
  calc _ ≤ ((Finset.range (Nat.sqrt n + 1)).image fun r => r * r).card := by
        apply Finset.card_le_card
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm
        obtain ⟨r, rfl⟩ := hP _ hm.2
        simp only [Finset.mem_image, Finset.mem_range]
        exact ⟨r, Nat.lt_succ_of_le (Nat.le_sqrt.2 hm.1.le), rfl⟩
    _ ≤ _ := Finset.card_image_le.trans (by simp)

open Classical in
/-- Characterisation, easiest instance (the shape of `θ(z) = Σ q^{n²}`): a form whose nonzero
coefficients all sit at squares is lacunary, although it may have infinitely many of them. -/
theorem isLacunary_of_coeff_isSquare {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (f : ModularForm Γ k)
    (hf : ∀ n, (UpperHalfPlane.qExpansion Γ.strictWidthInfty f).coeff n ≠ 0 → IsSquare n) :
    f.IsLacunary := by
  unfold ModularForm.IsLacunary
  have hg : Tendsto (fun n : ℕ => 2 * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 2)
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) hg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (Nat.sqrt n : ℝ) ≤ √(n : ℝ) := Real.nat_sqrt_le_real_sqrt
  have h1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hc : ((((Finset.range n).filter fun m =>
      (UpperHalfPlane.qExpansion Γ.strictWidthInfty f).coeff m ≠ 0).card : ℕ) : ℝ) ≤
        Nat.sqrt n + 1 := by
    exact_mod_cast card_filter_isSquare_le
      (fun m => (UpperHalfPlane.qExpansion Γ.strictWidthInfty f).coeff m ≠ 0) hf n
  have key : 2 * (√(n : ℝ))⁻¹ * n = 2 * √(n : ℝ) := by
    rw [mul_assoc, inv_mul_eq_div, Real.div_sqrt]
  rw [div_le_iff₀ hn', key]
  linarith

open Classical in
/-- Non-instance: a form with `aₙ ≠ 0` for every odd `n` is not lacunary (its support has
lower density `≥ 1/2`), whatever its even coefficients. -/
theorem not_isLacunary_of_coeff_odd_ne_zero {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (f : ModularForm Γ k)
    (hf : ∀ n, Odd n → (UpperHalfPlane.qExpansion Γ.strictWidthInfty f).coeff n ≠ 0) :
    ¬ f.IsLacunary := by
  intro h
  unfold ModularForm.IsLacunary at h
  obtain ⟨n, hn1, hn2⟩ :=
    ((h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num))).and
      (eventually_ge_atTop 3)).exists
  set c := ((Finset.range n).filter fun m =>
    (UpperHalfPlane.qExpansion Γ.strictWidthInfty f).coeff m ≠ 0).card with hc
  have hcard : n / 2 ≤ c :=
    calc n / 2 = ((Finset.range (n / 2)).image fun i => 2 * i + 1).card := by
          rw [Finset.card_image_of_injective _ (fun a b hab => by omega)]
          simp
      _ ≤ _ := Finset.card_le_card (by
          intro m hm
          simp only [Finset.mem_image, Finset.mem_range] at hm
          obtain ⟨i, hi, rfl⟩ := hm
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, hf _ ⟨i, rfl⟩⟩)
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h3 : (n : ℝ) ≤ 3 * (c : ℝ) := by
    exact_mod_cast (show n ≤ 3 * c by omega)
  rw [div_lt_iff₀ hpos] at hn1
  linarith

open Classical in
/-- Test (Zagier p. 94): `f_E = θ_{ψ₁}` of (106) is lacunary. A form of weight `2` whose
coefficients are `aₙ = GaussianInt.cmThetaCoeff 1 n` has `aₙ ≠ 0` only for `n = a² + b²`, so it
is lacunary once the sums of two squares have natural density zero (Landau's theorem, taken here
as a hypothesis). -/
theorem isLacunary_of_coeff_eq_cmThetaCoeff_one {Γ : Subgroup (GL (Fin 2) ℝ)}
    (f : ModularForm Γ 2)
    (hf : ∀ n, (UpperHalfPlane.qExpansion Γ.strictWidthInfty f).coeff n =
      GaussianInt.cmThetaCoeff 1 n)
    (hdens : Tendsto (fun n : ℕ => ((((Finset.range n).filter fun m =>
      ∃ a b : ℕ, m = a ^ 2 + b ^ 2).card : ℕ) : ℝ) / n) atTop (𝓝 0)) :
    f.IsLacunary := by
  have hsupp : ∀ m, (UpperHalfPlane.qExpansion Γ.strictWidthInfty f).coeff m ≠ 0 →
      ∃ a b : ℕ, m = a ^ 2 + b ^ 2 := by
    intro m hm
    rw [hf] at hm
    by_contra hne
    apply hm
    have h : ∀ l : GaussianInt,
        ¬ (l.norm = (m : ℤ) ∧ l.re % 4 = 1 ∧ l.im % 2 = 0) := by
      rintro l ⟨hn, -, -⟩
      apply hne
      refine ⟨l.re.natAbs, l.im.natAbs, ?_⟩
      rw [Zsqrtd.norm_def] at hn
      zify
      rw [sq_abs, sq_abs]
      linarith
    unfold GaussianInt.cmThetaCoeff
    simp only [h, finsum_false, finsum_zero]
  unfold ModularForm.IsLacunary
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) hdens
  gcongr
  exact hsupp _

/-- Test (Zagier p. 94): in `f_E = θ_{ψ₁}` of (106) the coefficient of `q²` vanishes, as `2`
is not `a² + b²` with `a ≡ 1 (mod 4)`, `b` even. -/
theorem cmThetaCoeff_one_two : GaussianInt.cmThetaCoeff 1 2 = 0 := by
  have h : ∀ l : GaussianInt,
      ¬ (l.norm = ((2 : ℕ) : ℤ) ∧ l.re % 4 = 1 ∧ l.im % 2 = 0) := by
    rintro l ⟨hn, hr, hi⟩
    rw [Zsqrtd.norm_def] at hn
    push_cast at hn
    have him : l.im = 0 := by
      have : l.im * l.im ≤ 2 := by nlinarith [mul_self_nonneg l.re]
      have : -1 ≤ l.im := by nlinarith
      have : l.im ≤ 1 := by nlinarith
      omega
    rw [him] at hn
    have : -1 ≤ l.re := by nlinarith
    have : l.re ≤ 1 := by nlinarith
    interval_cases h : l.re <;> omega
  unfold GaussianInt.cmThetaCoeff
  simp only [h, finsum_false, finsum_zero]

end LacunarySanity

namespace LacunarySanity

/-- Values: `3* = −3`, `5* = 5`, `7* = −7` (so `ℚ(√−3)`, `ℚ(√5)`, `ℚ(√−7)`). -/
theorem signedPrime_three_five_seven :
    Nat.signedPrime 3 = -3 ∧ Nat.signedPrime 5 = 5 ∧ Nat.signedPrime 7 = -7 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [Nat.signedPrime]

/-- Characterisation: `p* ≡ 1 (mod 4)` for every odd prime `p`. -/
theorem signedPrime_emod_four {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    Nat.signedPrime p % 4 = 1 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two h2)
  obtain ⟨m, rfl | rfl⟩ : ∃ m, p = 4 * m + 1 ∨ p = 4 * m + 3 := ⟨p / 4, by omega⟩
  · rw [Nat.signedPrime, show (4 * m + 1 - 1) / 2 = 2 * m by omega, pow_mul]
    norm_num
  · rw [Nat.signedPrime, show (4 * m + 3 - 1) / 2 = 2 * m + 1 by omega, pow_succ, pow_mul]
    norm_num

/-- Characterisation: for `m = 4`, `S = {2}` and `H = {1}` (index `2` in `(ℤ/4)ˣ`), `p(H)` is
the set of primes `p ≡ 1 (mod 4)`. -/
theorem mem_primesIn_four_bot (p : ℕ) :
    p ∈ ZMod.primesIn {2} (⊥ : Subgroup (ZMod 4)ˣ) ↔ p.Prime ∧ p % 4 = 1 := by
  have key : ((1 : ZMod 4) = (p : ZMod 4)) ↔ p % 4 = 1 := by
    rw [show (1 : ZMod 4) = ((1 : ℕ) : ZMod 4) from Nat.cast_one.symm,
      ZMod.natCast_eq_natCast_iff']
    omega
  simp only [ZMod.primesIn, Set.mem_ofPred_eq, Subgroup.mem_bot, exists_eq_left, Units.val_one,
    Finset.mem_singleton, key]
  constructor
  · rintro ⟨hp, -, h⟩
    exact ⟨hp, h⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, by omega, h⟩

/-- The exceptional set is excluded: with `S = {2, 5}`, `5 ≡ 1 (mod 4)` is not in `p({1})`, while
`13` is. -/
theorem primesIn_excludes_S :
    5 ∉ ZMod.primesIn {2, 5} (⊥ : Subgroup (ZMod 4)ˣ) ∧
      13 ∈ ZMod.primesIn {2, 5} (⊥ : Subgroup (ZMod 4)ˣ) :=
  ⟨fun h => h.2.1 (by simp), by norm_num, by decide, 1, Subgroup.one_mem _, by decide⟩

/-- `2` and `3` are not represented by `x² + xy + 6y²` (`4(x² + xy + 6y²) = (2x + y)² + 23y²`). -/
theorem not_rep_one_one_six (n : ℤ) (hn : n = 2 ∨ n = 3) : ¬ ∃ v, mk (1 : ℤ) 1 6 v = n := by
  rintro ⟨v, hv⟩
  simp only [mk_apply] at hv
  have h1 : v 1 = 0 := by
    have : v 1 * v 1 < 1 := by rcases hn with rfl | rfl <;> nlinarith [sq_nonneg (2 * v 0 + v 1)]
    exact mul_self_eq_zero.1 (le_antisymm (by omega) (mul_self_nonneg _))
  rw [h1] at hv
  have : -2 ≤ v 0 := by rcases hn with rfl | rfl <;> nlinarith
  have : v 0 ≤ 2 := by rcases hn with rfl | rfl <;> nlinarith
  rcases hn with rfl | rfl <;> interval_cases h : v 0 <;> omega

/-- Test (Proposition 14: `aₚ` is the `qᵖ`-coefficient of
`η(z)η(23z) = q − q² − q³ + q⁶ + …`): `a₂ = a₃ = −1`. -/
theorem splittingInvariantNeg23_two_three :
    splittingInvariantNeg23 2 = -1 ∧ splittingInvariantNeg23 3 = -1 := by
  constructor
  · rw [splittingInvariantNeg23, if_neg (not_not.2 Nat.prime_two), if_neg (by norm_num),
      if_neg (by norm_num), if_neg (not_rep_one_one_six _ (Or.inl (by norm_num))),
      if_pos ⟨![1, 0], by simp⟩]
  · rw [splittingInvariantNeg23, if_neg (not_not.2 Nat.prime_three), if_neg (by norm_num),
      if_neg (by norm_num), if_neg (not_rep_one_one_six _ (Or.inr (by norm_num))),
      if_pos ⟨![0, 1], by simp⟩]

/-- The remaining cases of (47): `a₂₃ = 1`, `a₅ = 0` (`(5/23) = −1`) and `a₅₉ = 2`
(`59 = 5² + 5·2 + 6·2²`, `(59/23) = 1`). -/
theorem splittingInvariantNeg23_cases :
    splittingInvariantNeg23 23 = 1 ∧ splittingInvariantNeg23 5 = 0 ∧
      splittingInvariantNeg23 59 = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [splittingInvariantNeg23, if_neg (not_not.2 (by norm_num)), if_pos rfl]
  · rw [splittingInvariantNeg23, if_neg (not_not.2 (by norm_num)), if_neg (by norm_num),
      if_pos (by norm_num)]
  · rw [splittingInvariantNeg23, if_neg (not_not.2 (by norm_num)), if_neg (by norm_num),
      if_neg (by norm_num), if_pos ⟨![5, 2], by simp⟩]

/-- Degenerate case: off the primes the invariant is `0`; `4 = 2² + 2·0 + 6·0²` and
`(4/23) = 1`, so `4` would otherwise get the value `2`. -/
theorem splittingInvariantNeg23_four : splittingInvariantNeg23 4 = 0 := by
  rw [splittingInvariantNeg23, if_pos (by norm_num)]

end LacunarySanity
