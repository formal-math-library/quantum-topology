import Canon.Lemmas.ComplementaryLemmas.CharacterModFour
import Canon.NumberTheory.LSeries.DirichletValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.MulChar.Duality
import Canon.Aliases.RingA

noncomputable section

open Filter Topology Polynomial Complex DirichletCharacter NumberField

namespace DirichletValueSanity

/-- `χ₄` with values in `ℂ`. -/
def chi4C : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

lemma chi4C_two : chi4C 2 = 0 := ComplementaryLemmas.chiModFour_two

lemma chi4C_three : chi4C 3 = -1 := ComplementaryLemmas.chiModFour_three

lemma chi4C_inv : chi4C⁻¹ = chi4C := ComplementaryLemmas.chiModFour_inv

lemma chi4C_ne_one : chi4C ≠ 1 := ComplementaryLemmas.chiModFour_ne_one

lemma orderOf_chi4C : orderOf chi4C = 2 := ComplementaryLemmas.orderOf_chiModFour

lemma conductor_chi4C : chi4C.conductor = 4 := ComplementaryLemmas.conductor_chiModFour

lemma stdGaussSum_chi4C : stdGaussSum chi4C = 2 * I := ComplementaryLemmas.stdGaussSum_chiModFour

lemma stdGaussSum_one_levelOne : stdGaussSum (1 : DirichletCharacter ℂ 1) = 1 := by
  rw [stdGaussSum, gaussSum, Fintype.sum_subsingleton _ 0,
    MulChar.one_apply (isUnit_of_subsingleton _), AddChar.map_zero_eq_one, one_mul]

lemma four_div_two_I : (4 : ℂ) / (2 * I) = -2 * I := by
  rw [div_eq_iff (mul_ne_zero two_ne_zero I_ne_zero)]
  linear_combination 4 * I_sq

lemma bernoulliLValueFactor_chi4C_three : chi4C.bernoulliLValueFactor 3 = 96 * I := by
  rw [bernoulliLValueFactor, conductor_chi4C, show ((3 : ℕ) : ℤ) - 1 = 2 by norm_num,
    Nat.cast_ofNat, four_div_two_I]
  simp only [Nat.factorial]
  norm_num
  linear_combination (-96 * I) * I_sq

lemma bernoulliLValueFactor_two_of_conductor_one {N : ℕ} (χ : DirichletCharacter ℂ N)
    (h : χ.conductor = 1) : χ.bernoulliLValueFactor 2 = 1 := by
  rw [bernoulliLValueFactor, h, show ((2 : ℕ) : ℤ) - 1 = 1 by norm_num, zpow_one,
    Nat.factorial_two, Nat.cast_one, div_pow, mul_pow, I_sq]
  norm_num

/-- The real interval `(0, ∞)` near `0` maps into `(1, ∞)` near `1` under `t ↦ 1 + t`. -/
lemma tendsto_one_add_nhdsGT :
    Tendsto (fun t : ℝ => 1 + t) (𝓝[>] 0) (𝓝[>] 1) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa only [id_eq, add_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_id).mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact show (1 : ℝ) < 1 + t by linarith [Set.mem_Ioi.mp ht]

lemma tendsto_ofReal_nhdsGT : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [ofReal_zero] using
    (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))

lemma tendsto_one_add_ofReal_nhdsGT :
    Tendsto (fun t : ℝ => (1 : ℂ) + t) (𝓝[>] 0) (𝓝 1) := by
  simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add tendsto_ofReal_nhdsGT

/-- Every integral ideal of `ℤ` of norm `n ≠ 0` is `(n)`: one ideal of each norm. -/
lemma card_ideal_rat {n : ℕ} (hn : n ≠ 0) :
    Nat.card {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} = 1 := by
  have hJ : Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨_, hJ⟩, fun ⟨I, hI⟩ => Subtype.ext ?_⟩
  have hle : Ideal.span {(n : 𝓞 ℚ)} ≤ I := hI ▸ Ideal.span_singleton_absNorm_le I
  obtain ⟨M, hM⟩ := Ideal.dvd_iff_le.mpr hle
  have hMn : Ideal.absNorm M = 1 := by
    have := congrArg Ideal.absNorm hM
    rw [map_mul, hJ, hI] at this
    exact (Nat.mul_eq_left hn).mp this.symm
  rw [Ideal.absNorm_eq_one_iff] at hMn
  change I = Ideal.span {(n : 𝓞 ℚ)}
  rw [hM, hMn, Ideal.mul_top]

lemma dedekindZeta_rat {s : ℂ} (hs : 1 < s.re) : dedekindZeta ℚ s = riemannZeta s := by
  rw [dedekindZeta, ← LSeries_one_eq_riemannZeta hs]
  refine LSeries_congr (fun {n} hn => ?_) s
  rw [card_ideal_rat hn, Nat.cast_one, Pi.one_apply]

/-- `L(1+t, 1_ℚ) = Λ(1+t) = Λ₀(1+t) - 1/(1+t) + 1/t` for `t > 0`. -/
lemma trivialCharLFunction_rat {t : ℝ} (ht : 0 < t) :
    trivialCharLFunction ℚ (1 + t) = completedRiemannZeta₀ (1 + t) - 1 / (1 + t) + 1 / t := by
  have hre : 0 < ((1 : ℂ) + t).re := by simp only [add_re, one_re, ofReal_re]; linarith
  have h0 : (1 : ℂ) + t ≠ 0 := fun h => by simp only [h, zero_re, lt_self_iff_false] at hre
  rw [trivialCharLFunction,
    InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ),
    InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ),
    pow_one, pow_zero, mul_one,
    dedekindZeta_rat (by simp only [add_re, one_re, ofReal_re, lt_add_iff_pos_right]; linarith),
    riemannZeta_def_of_ne_zero h0, mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hre),
    completedRiemannZeta_eq, show (1 : ℂ) - (1 + t) = -t by ring, one_div_neg_eq_neg_one_div]
  ring

lemma trivialCharLaurentCoeffNegOne_rat_aux : trivialCharLaurentCoeffNegOne ℚ = 1 := by
  refine Tendsto.limUnder_eq ?_
  have hlim := ((tendsto_ofReal_nhdsGT.mul
    ((differentiable_completedZeta₀.continuous.tendsto 1).comp tendsto_one_add_ofReal_nhdsGT)).sub
    (tendsto_ofReal_nhdsGT.div tendsto_one_add_ofReal_nhdsGT one_ne_zero)).add
    (tendsto_const_nhds (x := (1 : ℂ)))
  simp only [zero_mul, zero_div, sub_zero, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
  rw [Function.comp_apply, trivialCharLFunction_rat ht, mul_add, mul_sub, mul_one_div_cancel ht',
    mul_one_div]
  simp only [Pi.div_apply]

/-- `216/(7π³) ≈ 0.995` rounds to `1`. -/
lemma round_neg_approx : round (-(216 / (7 * Real.pi ^ 3))) = -1 := by
  have hlo : (3.14 : ℝ) ^ 3 < Real.pi ^ 3 :=
    pow_lt_pow_left₀ Real.pi_gt_d2 (by norm_num) (by norm_num)
  have hhi : Real.pi ^ 3 < (3.15 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by norm_num)
  have hpos : 0 < 7 * Real.pi ^ 3 := by positivity
  have hle : 216 / (7 * Real.pi ^ 3) ≤ 3 / 2 := by
    rw [div_le_iff₀ hpos]; norm_num at hlo ⊢; linarith
  have hlt : 1 / 2 < 216 / (7 * Real.pi ^ 3) := by
    rw [lt_div_iff₀ hpos]; norm_num at hhi ⊢; linarith
  rw [round_eq_iff, Set.mem_Ico]
  push_cast
  constructor <;> linarith

lemma nearestComplexRoot_of_roots {Q : ℤ[X]} {a r : ℂ}
    (h : (Q.map (Int.castRingHom ℂ)).roots.toFinset = {r}) : Q.nearestComplexRoot a = r := by
  have hne : (Q.map (Int.castRingHom ℂ)).roots.toFinset.Nonempty := by
    rw [h]; exact Finset.singleton_nonempty r
  have hall : ∀ x ∈ (Q.map (Int.castRingHom ℂ)).roots.toFinset, x = r := fun x hx => by
    rw [h] at hx; exact Finset.mem_singleton.mp hx
  rw [Polynomial.nearestComplexRoot, dif_pos hne]
  exact hall _ (Finset.exists_min_image _ (fun r' => ‖r' - a‖) hne).choose_spec.1

/-- For `q ≠ 1` and real `σ > 1`, the Euler factor `(1 - q^{-σ})⁻¹` is a real number `≥ 1`
(`q^{-σ} ∈ [0, 1)`, with `0^{-σ} = 0`). -/
lemma eulerFactor_real_one_le {q : ℕ} (hq : q ≠ 1) {σ : ℝ} (hσ : 1 < σ) :
    ((1 - (q : ℂ) ^ (-(σ : ℂ)))⁻¹).im = 0 ∧ 1 ≤ ((1 - (q : ℂ) ^ (-(σ : ℂ)))⁻¹).re := by
  have hr0 : 0 ≤ (q : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg q) _
  have hr1 : (q : ℝ) ^ (-σ) < 1 := by
    rcases Nat.lt_or_gt_of_ne hq with h | h
    · rw [Nat.lt_one_iff.mp h, Nat.cast_zero, Real.zero_rpow (by linarith)]
      exact one_pos
    · exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h) (by linarith)
  have heq : (1 - (q : ℂ) ^ (-(σ : ℂ)))⁻¹ = (((1 - (q : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ) := by
    rw [ofReal_inv, ofReal_sub, ofReal_one, ofReal_cpow (Nat.cast_nonneg q), ofReal_neg,
      ofReal_natCast]
  rw [heq, ofReal_im, ofReal_re]
  exact ⟨rfl, (one_le_inv₀ (by linarith)).mpr (by linarith)⟩

/-- A character `χ ≠ 1` mod a prime `p` has conductor `p`. -/
lemma conductor_of_prime {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p} (h1 : χ ≠ 1) :
    χ.conductor = p :=
  ((Fact.out : p.Prime).eq_one_or_self_of_dvd _ (conductor_dvd_level χ)).resolve_left
    fun h => h1 (eq_one_iff_conductor_eq_one.mpr h)

/-- `τ(χ̄) τ(χ) = χ(-1) p` for `χ ≠ 1` mod a prime `p` (Mathlib's `gaussSum_mul_gaussSum_eq_card`
with `ψ⁻¹ = ψ(-·)`). -/
lemma stdGaussSum_inv_mul {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p} (h1 : χ ≠ 1) :
    χ⁻¹.stdGaussSum * χ.stdGaussSum = χ (-1) * p := by
  have hψ := ZMod.isPrimitive_stdAddChar p
  have h := gaussSum_mul_gaussSum_eq_card h1 hψ
  rw [AddChar.inv_mulShift, ← Units.coe_neg_one, gaussSum_mulShift_eq, inv_inv,
    ZMod.card] at h
  have hu : χ ((-1 : (ZMod p)ˣ) : ZMod p) * χ ((-1 : (ZMod p)ˣ) : ZMod p) = 1 := by
    rw [← map_mul, ← Units.val_mul, neg_one_mul, neg_neg, Units.val_one, map_one]
  rw [stdGaussSum, stdGaussSum, Units.coe_neg_one] at *
  linear_combination (χ (-1)) * h - gaussSum χ⁻¹ ZMod.stdAddChar * gaussSum χ ZMod.stdAddChar * hu

/-- For every number field `K`,
`λ₋₁ = Γ_ℝ(1)^{r₁} Γ_ℂ(1)^{r₂} Res_{s=1} ζ_K = 2^{r₁+r₂} h R/(w √|d|)`.
Catalogue: nt-def-laurent-coefficients-of-l-1-s-1-f-at-s-0. -/
theorem trivialCharLaurentCoeffNegOne_eq (K : Type*) [Field K] [NumberField K] :
    trivialCharLaurentCoeffNegOne K =
      ((2 ^ (InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K) *
        Units.regulator K * classNumber K /
        (Units.torsionOrder K * Real.sqrt |discr K|) : ℝ) : ℂ) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hζ := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp tendsto_one_add_nhdsGT
  have hR : Tendsto (fun t : ℝ => Gammaℝ (1 + t)) (𝓝[>] 0) (𝓝 (Gammaℝ 1)) :=
    hasDerivAt_Gammaℝ_one.continuousAt.tendsto.comp tendsto_one_add_ofReal_nhdsGT
  have hC : Tendsto (fun t : ℝ => Gammaℂ (1 + t)) (𝓝[>] 0) (𝓝 (Gammaℂ 1)) :=
    hasDerivAt_Gammaℂ_one.continuousAt.tendsto.comp tendsto_one_add_ofReal_nhdsGT
  have hlim := ((hR.pow (InfinitePlace.nrRealPlaces K)).mul
    (hC.pow (InfinitePlace.nrComplexPlaces K))).mul hζ
  rw [trivialCharLaurentCoeffNegOne, Complex.rightLaurentCoeffNegOne]
  refine Tendsto.limUnder_eq (hlim.congr (fun t => ?_) |>.trans_eq ?_)
  · simp only [Function.comp_apply, trivialCharLFunction]
    push_cast
    ring
  · congr 1
    rw [Gammaℝ_one, Gammaℂ_one, dedekindZeta_residue_def]
    push_cast
    simp only [one_div, inv_pow, one_pow, one_mul, mul_pow, pow_add]
    field_simp

/-- `λ₀(ℚ) = (γ - log 4π)/2`: the constant term at `s = 1` of `Γ_ℝ(s)ζ(s)`, the archimedean factor
included (without it the value would be Euler's `γ`).
Catalogue: nt-def-laurent-coefficients-of-l-1-s-1-f-at-s-0. -/
theorem trivialCharLaurentCoeffZero_rat :
    trivialCharLaurentCoeffZero ℚ =
      ((Real.eulerMascheroniConstant : ℂ) - Complex.log (4 * (Real.pi : ℂ))) / 2 := by
  refine (Tendsto.limUnder_eq ?_).trans completedRiemannZeta_one
  have hval : completedRiemannZeta 1 = completedRiemannZeta₀ 1 - 1 / 1 := by
    rw [completedRiemannZeta_eq, sub_self, div_zero, sub_zero]
  rw [hval]
  have hlim := ((differentiable_completedZeta₀.continuous.tendsto 1).comp
    tendsto_one_add_ofReal_nhdsGT).sub ((tendsto_const_nhds (x := (1 : ℂ))).div
    tendsto_one_add_ofReal_nhdsGT one_ne_zero)
  have hneg : Complex.rightLaurentCoeffNegOne (trivialCharLFunction ℚ) 1 = 1 :=
    trivialCharLaurentCoeffNegOne_rat_aux
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Function.comp_apply, hneg, trivialCharLFunction_rat ht]
  simp only [Pi.div_apply]
  ring

/-- For every function field `F/𝔽_q` and real `σ > 1`, `L(σ, 1_F)` is a real number `≥ 1`: each
Euler factor `(1 - q_v^{-σ})⁻¹` is (`q_v ≥ 2`, or `q_v = 0` for an infinite residue field), so is
every finite product and their limit; a non-multipliable product is `1`.
Catalogue: nt-def-laurent-coefficients-of-l-1-s-1-f-at-s-0. -/
theorem functionField_trivialCharLFunction_real_one_le (Fq F : Type*) [Field Fq] [Fintype Fq]
    [Field F] [Algebra (RatFunc Fq) F] [FunctionField Fq F] {σ : ℝ} (hσ : 1 < σ) :
    (FunctionField.trivialCharLFunction Fq F σ).im = 0 ∧
      1 ≤ (FunctionField.trivialCharLFunction Fq F σ).re := by
  let S : Set ℂ := {z | z.im = 0 ∧ 1 ≤ z.re}
  have hS : IsClosed S :=
    (isClosed_eq continuous_im continuous_const).inter (isClosed_le continuous_const continuous_re)
  have hmul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by rw [mul_im, ha, hb, zero_mul, mul_zero, add_zero], ?_⟩
    rw [mul_re, ha, hb, mul_zero, sub_zero]
    nlinarith
  have hone : (1 : ℂ) ∈ S := ⟨one_im, one_re.ge⟩
  have hf : ∀ v : {A : ValuationSubring F // A ≠ ⊤},
      (1 - (Nat.card (IsLocalRing.ResidueField v.1) : ℂ) ^ (-(σ : ℂ)))⁻¹ ∈ S := fun v =>
    eulerFactor_real_one_le (fun h => not_subsingleton _ (Nat.card_eq_one_iff_unique.mp h).1) hσ
  change FunctionField.trivialCharLFunction Fq F σ ∈ S
  rw [FunctionField.trivialCharLFunction]
  by_cases hm : Multipliable fun v : {A : ValuationSubring F // A ≠ ⊤} =>
      (1 - (Nat.card (IsLocalRing.ResidueField v.1) : ℂ) ^ (-(σ : ℂ)))⁻¹
  · exact hS.mem_of_tendsto hm.hasProd
      (Eventually.of_forall fun s => Finset.prod_induction _ (· ∈ S) hmul hone fun v _ => hf v)
  · rw [tprod_eq_one_of_not_multipliable hm]
    exact hone

/-- `K_{2,1} ζ(2)/(π² τ(1)) = B₂ = 1/6` for the trivial character mod `1` (formula (5.2.3)).
Catalogue: nt-def-the-algebraic-quantity-k-n-used-to-compute-b-n-exactly. -/
theorem bernoulliLValueFactor_two_levelOne :
    (1 : DirichletCharacter ℂ 1).bernoulliLValueFactor 2 * riemannZeta 2 /
        ((Real.pi : ℂ) ^ 2 * stdGaussSum (1 : DirichletCharacter ℂ 1)) = (bernoulli 2 : ℂ) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [bernoulliLValueFactor_two_of_conductor_one _ (conductor_one (n := 1)),
    stdGaussSum_one_levelOne, riemannZeta_two, bernoulli_two]
  push_cast
  field_simp

/-- `K_{1,χ₄} = (-1)⁰ · 2 · 1! · (4/(2i)) = -4i`.
Catalogue: nt-def-the-algebraic-quantity-k-n-used-to-compute-b-n-exactly. -/
theorem bernoulliLValueFactor_chi4C_one : chi4C.bernoulliLValueFactor 1 = -4 * I := by
  rw [bernoulliLValueFactor, conductor_chi4C, show ((1 : ℕ) : ℤ) - 1 = 0 by norm_num, zpow_zero,
    Nat.factorial_one, pow_one, Nat.cast_one, Nat.cast_ofNat, four_div_two_I]
  ring

/-- `K_{2,χ} = 1` for the trivial character mod `2`: `K` sees the conductor `1`, not the modulus `2`
(which would give `4`).
Catalogue: nt-def-the-algebraic-quantity-k-n-used-to-compute-b-n-exactly. -/
theorem bernoulliLValueFactor_two_levelTwo :
    (1 : DirichletCharacter ℂ 2).bernoulliLValueFactor 2 = 1 :=
  bernoulliLValueFactor_two_of_conductor_one _ conductor_one

/-- `∏_{p ≤ 2} (1 - p^{-2})⁻¹ = (1 - 1/4)⁻¹ = 4/3` for the trivial character mod `1`.
Catalogue: nt-con-procedure-to-compute-the-algebraic-integer-d-n-1-b-n-exactly. -/
theorem eulerProductUpTo_one_two :
    (1 : DirichletCharacter ℂ 1).eulerProductUpTo ((2 : ℕ) : ℂ) 2 = 4 / 3 := by
  rw [eulerProductUpTo, show (Finset.range (2 + 1)).filter Nat.Prime = {2} by decide,
    Finset.prod_singleton, MulChar.one_apply (isUnit_of_subsingleton _), cpow_neg, cpow_natCast]
  norm_num

/-- Carlitz's `d` for `χ₄` (conductor `4`) is `2`.
Catalogue: nt-con-procedure-to-compute-the-algebraic-integer-d-n-1-b-n-exactly. -/
theorem carlitzDenominator_chi4C (n : ℕ) : chi4C.carlitzDenominator n = 2 := by
  have hpf : (Nat.primeFactors 4).card = 1 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.primeFactors_prime_pow two_ne_zero Nat.prime_two,
      Finset.card_singleton]
  simp only [carlitzDenominator, conductor_chi4C, hpf, Nat.not_ofNat_le_one, ↓reduceIte]

/-- Carlitz's `d` in the odd-prime branch: `d = n p` for every `χ ≠ 1` mod an odd prime `p`
(e.g. `d = 3` for the quadratic character mod `3` and `n = 1`).
Catalogue: nt-con-procedure-to-compute-the-algebraic-integer-d-n-1-b-n-exactly. -/
theorem carlitzDenominator_of_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {χ : DirichletCharacter ℂ p} (h1 : χ ≠ 1) (n : ℕ) : χ.carlitzDenominator n = n * p := by
  have hpp : p.Prime := Fact.out
  have h4 : p ≠ 4 := fun h => by rw [h] at hpp; exact absurd hpp (by decide)
  have h21 : ¬ (p = 2 ∨ p = 1) := by
    rintro (h | h)
    · exact hp h
    · exact hpp.one_lt.ne' h
  have hc := conductor_of_prime h1
  rw [carlitzDenominator, if_neg (by rw [hc, hpp.primeFactors, Finset.card_singleton]; norm_num),
    if_neg (by rw [hc]; exact h4), if_neg (by rw [hc, hpp.minFac_eq]; exact h21),
    if_pos (by rw [hc]; exact hpp), hc]

/-- Carlitz's `d` in the prime-power branch, as Stein's Theorem 5.7 prints it: for conductor
`p^µ`, `p` an odd prime, `µ > 1`, `d(χ) = 1 - χ(1 + p)` (`χ(1+p)` of the primitive character).
Under `p/(1 - χ(1+p))` this fails for every such `χ`.
Catalogue: nt-con-procedure-to-compute-the-algebraic-integer-d-n-1-b-n-exactly. -/
theorem carlitzDenominator_primePow_source {N : ℕ} (χ : DirichletCharacter ℂ N) {p μ : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hμ : 1 < μ) (hf : χ.conductor = p ^ μ) (n : ℕ) :
    χ.carlitzDenominator n = 1 - χ.primitiveCharacter (1 + p) := by
  have hμ0 : μ ≠ 0 := by omega
  have h1 : p ^ μ ≠ 1 := (Nat.one_lt_pow hμ0 hp.one_lt).ne'
  have hm : χ.conductor.minFac = p := by
    rw [hf]
    exact (Nat.prime_dvd_prime_iff_eq (Nat.minFac_prime h1) hp).mp
      ((Nat.minFac_prime h1).dvd_of_dvd_pow (Nat.minFac_dvd _))
  have h4 : p ^ μ ≠ 4 := fun h => by
    have hd : p ∣ 2 ^ 2 := by
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num, ← h]
      exact dvd_pow_self p hμ0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))
  have hnp : ¬ (p ^ μ).Prime := fun h => by
    have := ((Nat.Prime.pow_eq_iff h).mp rfl).2
    omega
  rw [carlitzDenominator,
    if_neg (by rw [hf, Nat.primeFactors_prime_pow hμ0 hp, Finset.card_singleton]; norm_num),
    if_neg (by rw [hf]; exact h4), if_neg (by rw [hm, hf]; exact fun h => h.elim hp2 h1),
    if_neg (by rw [hf]; exact hnp), hm]

/-- `approxBernoulli` divides by `τ(χ̄)`, not `τ(χ)`: for `χ ≠ 1` mod a prime `p`,
`τ(χ̄) τ(χ) = χ(-1) p`, so `approxBernoulli χ n L · χ(-1) p = d n⁻¹ K_{n,χ} L τ(χ)/π^n`. Under the
printed (5.2.3) (`τ(χ)` in the denominator) the right side would carry `τ(χ̄)`, which differs at
the quartic character mod `5`.
Catalogue: nt-con-procedure-to-compute-the-algebraic-integer-d-n-1-b-n-exactly. -/
theorem approxBernoulli_mul_prime {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p} {n : ℕ}
    (h : ComplementaryLemmas.IsPrimitiveOfParity χ n) (L : ℂ) :
    χ.approxBernoulli n h L * (χ (-1) * p) =
      χ.carlitzDenominator n / n * (χ.bernoulliLValueFactor n * L * χ.stdGaussSum /
        (Real.pi : ℂ) ^ n) := by
  have h1 := h.ne_one
  have hK : χ⁻¹.bernoulliLValueFactor n = χ.bernoulliLValueFactor n := by
    rw [bernoulliLValueFactor, bernoulliLValueFactor, conductor_of_prime h1,
      conductor_of_prime (inv_ne_one.mpr h1)]
  have hτ := stdGaussSum_inv_mul h1
  have hp : χ (-1) * p ≠ 0 := mul_ne_zero (isUnit_neg_one.map χ).ne_zero
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hτ0 : χ⁻¹.stdGaussSum ≠ 0 := fun h => hp (by rw [← hτ, h, zero_mul])
  have hπ : (Real.pi : ℂ) ^ n ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [approxBernoulli, hK, ← hτ]
  field_simp

/-- `(χ₄, n)` is in the setting of (5.2.3) exactly for odd `n`.
Catalogue: nt-con-procedure-to-compute-the-algebraic-integer-d-n-1-b-n-exactly. -/
theorem isPrimitiveOfParity_chi4C_iff {n : ℕ} :
    ComplementaryLemmas.IsPrimitiveOfParity chi4C n ↔ Odd n := by
  have h3 : chi4C (-1) = -1 := by rw [show (-1 : ZMod 4) = 3 by decide, chi4C_three]
  refine ⟨fun h ↦ ?_, fun hn ↦
    ⟨conductor_chi4C, chi4C_ne_one, hn.pos, by rw [h3, hn.neg_one_pow]⟩⟩
  exact (neg_one_pow_eq_neg_one_iff_odd (by norm_num)).mp (h.map_neg_one.symm.trans h3)

/-- The character mod `8` induced by `χ₄` is not primitive, hence outside the setting of (5.2.3).
Catalogue: nt-con-procedure-to-compute-the-algebraic-integer-d-n-1-b-n-exactly. -/
theorem not_isPrimitiveOfParity_chi4C_levelEight (n : ℕ) :
    ¬ ComplementaryLemmas.IsPrimitiveOfParity (changeLevel (by norm_num : 4 ∣ 8) chi4C) n := by
  intro h
  have h4 : conductor (changeLevel (by norm_num : 4 ∣ 8) chi4C) ≤ 4 :=
    Nat.sInf_le (changeLevel_factorsThrough chi4C _)
  rw [h.isPrimitive] at h4
  norm_num at h4

/-- From the exact value `L(1, χ₄) = π/4` one gets the exact `d B_{1,χ₄} = 2 · (-1/2) = -1`.
Catalogue: nt-con-procedure-to-compute-the-algebraic-integer-d-n-1-b-n-exactly. -/
theorem approxBernoulli_chi4C_one (h : ComplementaryLemmas.IsPrimitiveOfParity chi4C 1) :
    chi4C.approxBernoulli 1 h (Real.pi / 4) = -1 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [approxBernoulli, chi4C_inv, bernoulliLValueFactor_chi4C_one, stdGaussSum_chi4C,
    carlitzDenominator_chi4C]
  push_cast
  field_simp

/-- From the exact value `L(3, χ₄) = π³/32` one gets the exact `d B_{3,χ₄}/3 = 2 · (3/2)/3 = 1`.
Catalogue: nt-con-procedure-to-compute-the-algebraic-integer-d-n-1-b-n-exactly. -/
theorem approxBernoulli_chi4C_three (h : ComplementaryLemmas.IsPrimitiveOfParity chi4C 3) :
    chi4C.approxBernoulli 3 h (Real.pi ^ 3 / 32) = 1 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [approxBernoulli, chi4C_inv, bernoulliLValueFactor_chi4C_three, stdGaussSum_chi4C,
    carlitzDenominator_chi4C]
  push_cast
  field_simp
  norm_num

/-- The conjugates `χ^a`, `a ∈ (ℤ/ord χ)^×`, are `φ(ord χ)` distinct characters (the degree of
`ℚ(χ)/ℚ`), so the polynomial of the procedure has the degree of a characteristic polynomial.
Catalogue: nt-con-procedure-to-compute-the-algebraic-integer-d-n-1-b-n-exactly. -/
theorem card_galoisConjugates {N : ℕ} (χ : DirichletCharacter ℂ N) :
    χ.galoisConjugates.card = (orderOf χ).totient := by
  classical
  rw [galoisConjugates, Finset.card_image_of_injOn, Nat.totient]
  · exact congrArg Finset.card (Finset.filter_congr fun a _ => Nat.coprime_comm)
  · intro a ha b hb hab
    exact pow_injOn_Iio_orderOf (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) hab

/-- The conjugates are the output of Stein's Algorithm 4.30 (`galoisOrbitByPowers` of
`Canon.NumberTheory.DirichletCharacter.GaloisOrbit`) for any `ζ` of the order of `χ`.
Catalogue: nt-con-procedure-to-compute-the-algebraic-integer-d-n-1-b-n-exactly. -/
theorem galoisConjugates_eq_galoisOrbitByPowers {N : ℕ} (χ : DirichletCharacter ℂ N) (ζ : ℂˣ)
    (hζ : orderOf ζ = orderOf χ) :
    χ.galoisConjugates = galoisOrbitByPowers ζ χ := by
  classical
  have : Finite (ZMod N)ˣ := by
    cases N
    · exact (inferInstance : Finite ℤˣ)
    · infer_instance
  have hpos : 0 < orderOf χ := orderOf_pos χ
  ext ψ
  rw [galoisConjugates, galoisOrbitByPowers, if_pos ringChar.eq_zero, hζ]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
    Finset.mem_Ico]
  constructor
  · rintro ⟨a, ⟨ha, hc⟩, rfl⟩
    rcases Nat.lt_or_ge a 2 with h2 | h2
    · left
      interval_cases a
      · rw [Nat.coprime_zero_left, orderOf_eq_one_iff] at hc
        rw [hc, pow_zero]
      · exact pow_one χ
    · exact Or.inr ⟨a, ⟨⟨h2, ha⟩, hc⟩, rfl⟩
  · rintro (rfl | ⟨a, ⟨⟨_, ha⟩, hc⟩, rfl⟩)
    · rcases Nat.lt_or_ge 1 (orderOf ψ) with h | h
      · exact ⟨1, ⟨h, Nat.coprime_one_left _⟩, pow_one ψ⟩
      · have h1 : orderOf ψ = 1 := by omega
        refine ⟨0, ⟨hpos, by rw [h1]; exact Nat.coprime_zero_left 1 |>.mpr rfl⟩, ?_⟩
        rw [pow_zero, (orderOf_eq_one_iff.mp h1)]
    · exact ⟨a, ⟨ha, hc⟩, rfl⟩

/-- Coefficients are recognised by rounding to the nearest integer: `2/3 ↦ 1` (not `⌊2/3⌋ = 0`).
Catalogue: nt-con-procedure-to-compute-the-algebraic-integer-d-n-1-b-n-exactly. -/
theorem roundCoeffs_C_two_thirds : (C (((2 / 3 : ℝ)) : ℂ)).roundCoeffs = C 1 := by
  rw [Polynomial.roundCoeffs, natDegree_C, zero_add, Finset.sum_range_one, coeff_C_zero,
    ofReal_re, monomial_zero_left, show round (2 / 3 : ℝ) = 1 by
      rw [round_eq_iff, Set.mem_Ico]; norm_num]

/-- For `χ₄`, `n = 3` and the Euler factors at `p ≤ 3` only, the procedure returns `1`, which is
`d B_{3,χ₄}/3 = 2 · (3/2)/3`: the approximation is `(2/3) · 96i · (27/28)/(π³ · 2i) = 216/(7π³)`.
Catalogue: nt-con-procedure-to-compute-the-algebraic-integer-d-n-1-b-n-exactly. -/
theorem scaledBernoulliViaEulerProduct_chi4C (h : ComplementaryLemmas.IsPrimitiveOfParity chi4C 3) :
    chi4C.scaledBernoulliViaEulerProduct 3 h 3 = 1 := by
  classical
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hconj : chi4C.galoisConjugates = {chi4C} := by
    rw [galoisConjugates, orderOf_chi4C,
      show (Finset.range 2).filter (·.Coprime 2) = {1} by decide, Finset.image_singleton, pow_one]
  have hE : chi4C.eulerProductUpTo (3 : ℂ) 3 = 27 / 28 := by
    rw [eulerProductUpTo, show (Finset.range (3 + 1)).filter Nat.Prime = {2, 3} by decide,
      Finset.prod_pair (by norm_num)]
    simp only [Nat.cast_ofNat, chi4C_two, chi4C_three, cpow_neg]
    norm_num
  have hv (h : ComplementaryLemmas.IsPrimitiveOfParity chi4C 3) :
      chi4C.approxBernoulli 3 h (chi4C⁻¹.eulerProductUpTo (3 : ℂ) 3) =
        ((216 / (7 * Real.pi ^ 3) : ℝ) : ℂ) := by
    rw [approxBernoulli, chi4C_inv, hE, bernoulliLValueFactor_chi4C_three, stdGaussSum_chi4C,
      carlitzDenominator_chi4C]
    push_cast
    field_simp
    norm_num
  have hQ : (X - C (((216 / (7 * Real.pi ^ 3) : ℝ) : ℂ))).roundCoeffs = X - C 1 := by
    rw [Polynomial.roundCoeffs, natDegree_X_sub_C]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_sub, coeff_X_zero,
      coeff_X_one, coeff_C, one_ne_zero, ↓reduceIte, sub_zero, zero_sub, neg_re,
      ofReal_re, one_re, round_one, round_neg_approx, monomial_zero_left, monomial_one_one_eq_X]
    rw [map_neg, sub_eq_add_neg, add_comm]
  have hprod (f : {ψ // ψ ∈ chi4C.galoisConjugates} → ℂ[X]) :
      ∏ ψ ∈ chi4C.galoisConjugates.attach, f ψ =
        f ⟨chi4C, by rw [hconj]; exact Finset.mem_singleton_self _⟩ := by
    refine Finset.prod_eq_single_of_mem _ (Finset.mem_attach _ _) fun ψ _ hψ ↦ (hψ ?_).elim
    exact Subtype.ext (Finset.mem_singleton.mp (hconj ▸ ψ.2))
  rw [scaledBernoulliViaEulerProduct]
  simp only [hprod, Nat.cast_ofNat]
  rw [hv, hQ]
  refine nearestComplexRoot_of_roots ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, roots_X_sub_C,
    Multiset.toFinset_singleton]
  simp only [eq_intCast, Int.cast_one]

end DirichletValueSanity

end

namespace AliasAgreement.RingA
universe u v
open TensorProduct

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: nt-def-bernoulli-numbers. -/
theorem bernoulli_agreement (P : PowerSeries ℚ) :
    P * (PowerSeries.exp ℚ - 1) = PowerSeries.X ↔
      ∀ n : ℕ, PowerSeries.coeff n P = bernoulli n / n.factorial := by
  first
  | exact Aliases.RingA.bernoulli_agreement
      (P := P)
  | exact Aliases.RingA.bernoulli_agreement
      (P := P) ..
  | (apply Aliases.RingA.bernoulli_agreement <;> assumption)

end AliasAgreement.RingA
