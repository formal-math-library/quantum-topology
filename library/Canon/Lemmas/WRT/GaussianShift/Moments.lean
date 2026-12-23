/-
The moments of alternating shifts and radial derivatives.
-/
import Canon.Lemmas.WRT.GaussianShift.Invariance

/-!
# Moments and the alternating shift

Let `E = exp (ħ ∑ n_x² / (2 c_x))`.  Where the alternating shift of `F` is `2 ^ m` times the
radial derivative of `Q`, the moments of `(∏ n_x) E F` are those of `(∏ n_x²) E Q`: the first
operator is moved onto `∏ n_x²` by shift invariance, the second by Stein's lemma.

## Main results

* `FormalGauss.moments_prod_X_mul_exp_eq`
-/

noncomputable section

open Finset MvPolynomial

namespace FormalGauss

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K] [CharZero K]

/-- The exponential `exp (ħ ∑ n_x² / (2 c_x))`. -/
def expQuadratic (c : σ → K) : PowerSeries (MvPolynomial σ K) :=
  PowerSeries.rescale (∑ x, MvPolynomial.C (1 / (2 * c x)) * MvPolynomial.X x ^ 2)
    (PowerSeries.exp (MvPolynomial σ K))

/-- The operator `∏ (∂ n_x ·)` over the variables of a set. -/
def partialRadialDerivative (s : Finset σ) : MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
  (basisMonomials σ K).constr K fun e => monomial e ((∏ x ∈ s, (e x + 1) : ℕ) : K)

omit [CharZero K] [Fintype σ] in
/-- On a monomial the partial radial derivative multiplies by the product of `e x + 1` over the set.
-/
theorem partialRadialDerivative_monomial (s : Finset σ) (e : σ →₀ ℕ) (a : K) :
    partialRadialDerivative s (monomial e a) =
      monomial e (a * ((∏ x ∈ s, (e x + 1) : ℕ) : K)) := by
  have h : monomial e a = a • basisMonomials σ K e := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [partialRadialDerivative, h, map_smul, Module.Basis.constr_basis, smul_monomial, smul_eq_mul]

omit [CharZero K] [Fintype σ] in
/-- The partial radial derivative along the empty set is the identity. -/
theorem partialRadialDerivative_empty (p : MvPolynomial σ K) :
    partialRadialDerivative ∅ p = p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e a => simp [partialRadialDerivative_monomial]
  | add p q hp hq => rw [map_add, hp, hq]

omit [CharZero K] [Fintype σ] in
/-- One more variable adds one operator `p ↦ ∂ (n_x p)`. -/
theorem partialRadialDerivative_insert [DecidableEq σ] {s : Finset σ} {x : σ} (hx : x ∉ s)
    (p : MvPolynomial σ K) :
    partialRadialDerivative (insert x s) p =
      pderiv x (MvPolynomial.X x * partialRadialDerivative s p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [partialRadialDerivative_monomial, partialRadialDerivative_monomial, MvPolynomial.X,
      monomial_mul, one_mul, pderiv_monomial, add_tsub_cancel_left, prod_insert hx]
    congr 1
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
    push_cast
    ring
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]

omit [CharZero K] in
/-- The operator over all variables is the radial derivative. -/
theorem partialRadialDerivative_univ :
    partialRadialDerivative (σ := σ) (K := K) univ = radialDerivative :=
  rfl

variable {c : σ → K}

/-- The exponential has the logarithmic derivative `ħ n_i / c_i`. -/
theorem mapCoeff_pderiv_expQuadratic (i : σ) :
    mapCoeff (pderiv i).toLinearMap (expQuadratic c) =
      PowerSeries.C (MvPolynomial.C (1 / c i)) *
        (PowerSeries.X * (PowerSeries.C (MvPolynomial.X i) * expQuadratic c)) := by
  classical
  rw [expQuadratic, mapCoeff_pderiv_rescale_exp]
  have h : pderiv i (∑ x, MvPolynomial.C (1 / (2 * c x)) * MvPolynomial.X x ^ 2) =
      MvPolynomial.C (1 / c i) * MvPolynomial.X i := by
    rw [map_sum, sum_eq_single i (fun x _ hx => by simp [pderiv_X_of_ne hx])
      fun h => absurd (mem_univ i) h, pderiv_C_mul, pderiv_pow, pderiv_X_self, mul_one, pow_one,
      ← mul_assoc,
      show ((2 : ℕ) : MvPolynomial σ K) = MvPolynomial.C (2 : K) from (map_ofNat _ 2).symm,
      ← map_mul]
    congr 2
    field_simp
  rw [h, map_mul]
  ring

omit [Fintype σ] [CharZero K] in
/-- The factor `n_x²` times `ħ` keeps summability. -/
theorem IsSummable.X_mul_C_sq_mul {R : PowerSeries (MvPolynomial σ K)} (h : IsSummable R) (x : σ) :
    IsSummable (PowerSeries.X * (PowerSeries.C (MvPolynomial.X x ^ 2) * R)) := by
  classical
  have key : ∀ d e, (PowerSeries.coeff d
      (PowerSeries.X * PowerSeries.C (MvPolynomial.X x ^ 2 : MvPolynomial σ K))).coeff e ≠ 0 →
        d = 1 ∧ e.degree = 2 := fun d e he => by
    rcases d with _ | d
    · simp at he
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C] at he
      split_ifs at he with hd
      · rw [X_pow_eq_monomial, MvPolynomial.coeff_monomial] at he
        split_ifs at he with hxe
        · subst hxe; simp [hd]
        · exact absurd rfl he
      · exact absurd (by simp) he
  rw [← mul_assoc]
  exact h.mul_left (a := 1) (fun d e he => by have := key d e he; omega)
    fun d e he => by have := key d e he; omega

omit [Fintype σ] [CharZero K] in
/-- The operator `∂ n_x ·` keeps summability. -/
theorem IsSummable.mapCoeff_pderiv_C_X_mul {R : PowerSeries (MvPolynomial σ K)}
    (h : IsSummable R) (x : σ) :
    IsSummable (mapCoeff (pderiv x).toLinearMap (PowerSeries.C (MvPolynomial.X x) * R)) := by
  classical
  have key : ∀ d e, (PowerSeries.coeff d
      (PowerSeries.C (MvPolynomial.X x : MvPolynomial σ K))).coeff e ≠ 0 →
        d = 0 ∧ e.degree = 1 := fun d e he => by
    rw [PowerSeries.coeff_C] at he
    split_ifs at he with hd
    · rw [MvPolynomial.coeff_X] at he
      split_ifs at he with hxe
      · subst hxe; simp [hd]
      · exact absurd rfl he
    · exact absurd (by simp) he
  have hA : HasDegreeLE 1 (PowerSeries.C (MvPolynomial.X x) * R) := by
    have h1 : HasDegreeLE 1 (PowerSeries.C (MvPolynomial.X x : MvPolynomial σ K)) := fun d e he => by
      have := key d e he; omega
    simpa using h1.mul (isSummable_iff.1 h).1
  refine isSummable_iff.2 ⟨?_, ?_⟩
  · simpa using hA.mapCoeff (j := 1) (degree_le_of_coeff_pderiv x)
  · refine IsBounded.mapCoeff (IsBounded.mul_left (a := 1) (fun d e he => by
      have := key d e he; omega) (isSummable_iff.1 h).1 (isSummable_iff.1 h).2) fun p e he => ?_
    obtain ⟨e', he', hle⟩ := degree_le_of_coeff_pderiv x p e he
    exact ⟨e', he', by omega⟩

/-- The derivative of `n_x` times a product of the squares, the exponential and a series. -/
theorem pderiv_C_X_mul_sq_mul_expQuadratic (x : σ) (G G' : PowerSeries (MvPolynomial σ K))
    (h : mapCoeff (pderiv x).toLinearMap (PowerSeries.C (MvPolynomial.X x) * G) = G') :
    mapCoeff (pderiv x).toLinearMap (PowerSeries.C (MvPolynomial.X x) *
        (PowerSeries.C (∏ y, MvPolynomial.X y ^ 2) * (expQuadratic c * G))) =
      PowerSeries.C (MvPolynomial.C 2) *
          (PowerSeries.C (∏ y, MvPolynomial.X y ^ 2) * (expQuadratic c * G)) +
        PowerSeries.C (MvPolynomial.C (1 / c x)) * (PowerSeries.X *
          (PowerSeries.C (MvPolynomial.X x ^ 2) *
            (PowerSeries.C (∏ y, MvPolynomial.X y ^ 2) * (expQuadratic c * G)))) +
        PowerSeries.C (∏ y, MvPolynomial.X y ^ 2) * (expQuadratic c * G') := by
  classical
  generalize hP : (∏ y, MvPolynomial.X y ^ 2 : MvPolynomial σ K) = P
  have hPd : pderiv x P * MvPolynomial.X x = MvPolynomial.C 2 * P := by
    rw [← hP, ← mul_prod_erase univ _ (mem_univ x), pderiv_mul, pderiv_pow, pderiv_X_self]
    have h0 : pderiv x (∏ y ∈ univ.erase x, MvPolynomial.X y ^ 2 : MvPolynomial σ K) = 0 :=
      prod_induction _ (fun p : MvPolynomial σ K => pderiv x p = 0)
        (fun p q hp hq => by rw [pderiv_mul, hp, hq]; simp) pderiv_one
        fun y hy => by simp [pderiv_X_of_ne (mem_erase.1 hy).1]
    rw [h0, map_ofNat]
    push_cast
    ring
  have h2 : PowerSeries.C (MvPolynomial.C (2 : K)) * PowerSeries.C P =
      PowerSeries.C (pderiv x P) * PowerSeries.C (MvPolynomial.X x : MvPolynomial σ K) := by
    rw [← map_mul, ← map_mul, hPd]
  rw [show PowerSeries.C (MvPolynomial.X x) * (PowerSeries.C P * (expQuadratic c * G)) =
      PowerSeries.C P * (expQuadratic c * (PowerSeries.C (MvPolynomial.X x) * G)) by ring,
    mapCoeff_pderiv_mul, mapCoeff_pderiv_mul, mapCoeff_pderiv_C, mapCoeff_pderiv_expQuadratic, h,
    map_pow]
  linear_combination (-(expQuadratic c * G)) * h2

/-- One operator `∂ n_x ·` beside the square `n_x²` in the exponential multiplies the moments by
`-2`. -/
theorem moments_eq_of_radial_step (hc : ∀ x, c x ≠ 0) {W W' : PowerSeries (MvPolynomial σ K)}
    (hW : IsSummable W) (x : σ)
    (h : mapCoeff (pderiv x).toLinearMap (PowerSeries.C (MvPolynomial.X x) * W) =
      PowerSeries.C (MvPolynomial.C 2) * W + PowerSeries.C (MvPolynomial.C (1 / c x)) *
        (PowerSeries.X * (PowerSeries.C (MvPolynomial.X x ^ 2) * W)) + W') :
    IsSummable W' ∧ moments c W' = PowerSeries.C (-2) * moments c W := by
  have hY : IsSummable (PowerSeries.X * (PowerSeries.C (MvPolynomial.X x ^ 2) * W)) :=
    hW.X_mul_C_sq_mul x
  have hR := hW.mapCoeff_pderiv_C_X_mul x
  have hst : moments c (PowerSeries.X * (PowerSeries.C (MvPolynomial.X x ^ 2) * W)) =
      PowerSeries.C (c x) *
        moments c (mapCoeff (pderiv x).toLinearMap (PowerSeries.C (MvPolynomial.X x) * W)) := by
    have hsq : PowerSeries.C (MvPolynomial.X x ^ 2 : MvPolynomial σ K) * W =
        PowerSeries.C (MvPolynomial.X x) * (PowerSeries.C (MvPolynomial.X x) * W) := by
      rw [← mul_assoc, ← map_mul, pow_two]
    rw [hsq, moments_X_mul_C_X_mul]
  have hW' : IsSummable W' := by
    have : W' = mapCoeff (pderiv x).toLinearMap (PowerSeries.C (MvPolynomial.X x) * W) +
        PowerSeries.C (MvPolynomial.C (-2)) * W + PowerSeries.C (MvPolynomial.C (-(1 / c x))) *
          (PowerSeries.X * (PowerSeries.C (MvPolynomial.X x ^ 2) * W)) := by
      rw [h]
      simp only [map_neg]
      ring
    rw [this]
    exact (hR.add (hW.C_mul _)).add (hY.C_mul _)
  refine ⟨hW', ?_⟩
  have hkey := congrArg (moments c) h
  rw [moments_add ((hW.C_mul _).add (hY.C_mul _)) hW', moments_add (hW.C_mul _) (hY.C_mul _),
    moments_C_mul hW, moments_C_mul hY, hst, ← mul_assoc, ← map_mul,
    one_div_mul_cancel (hc x), map_one, one_mul] at hkey
  rw [map_neg]
  linear_combination -hkey

/-- Stein's lemma moves the operators `∂ n_x ·` onto the squares. -/
theorem moments_prod_sq_mul_partialRadialDerivative (hc : ∀ x, c x ≠ 0)
    {Q : PowerSeries (MvPolynomial σ K)}
    (hQ : IsSummable (PowerSeries.C (∏ x, MvPolynomial.X x ^ 2) * (expQuadratic c * Q)))
    (s : Finset σ) :
    IsSummable (PowerSeries.C (∏ x, MvPolynomial.X x ^ 2) *
        (expQuadratic c * mapCoeff (partialRadialDerivative s) Q)) ∧
      moments c (PowerSeries.C (∏ x, MvPolynomial.X x ^ 2) *
          (expQuadratic c * mapCoeff (partialRadialDerivative s) Q)) =
        PowerSeries.C ((-2 : K) ^ s.card) *
          moments c (PowerSeries.C (∏ x, MvPolynomial.X x ^ 2) * (expQuadratic c * Q)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : mapCoeff (partialRadialDerivative ∅) Q = Q := by
      ext1 d; simp [partialRadialDerivative_empty]
    rw [this]
    exact ⟨hQ, by simp⟩
  | insert x s hx ih =>
    obtain ⟨hW, hMW⟩ := ih
    have hins : mapCoeff (pderiv x).toLinearMap
        (PowerSeries.C (MvPolynomial.X x) * mapCoeff (partialRadialDerivative s) Q) =
          mapCoeff (partialRadialDerivative (insert x s)) Q := by
      ext1 d
      simp only [coeff_mapCoeff, PowerSeries.coeff_C_mul, partialRadialDerivative_insert hx]
      rfl
    obtain ⟨hW', hM⟩ := moments_eq_of_radial_step hc hW x
      (pderiv_C_X_mul_sq_mul_expQuadratic x _ _ hins)
    refine ⟨hW', ?_⟩
    rw [hM, hMW, card_insert_of_notMem hx, pow_succ', map_mul, mul_assoc]

/-- The twisted shift fixes the exponential and shifts the other factors. -/
theorem gaussShift_C_mul_expQuadratic_mul (ε : σ → ℤˣ) (hc : ∀ x, c x ≠ 0)
    (p : MvPolynomial σ K) (F : PowerSeries (MvPolynomial σ K)) :
    gaussShift c ε (PowerSeries.C p * (expQuadratic c * F)) =
      PowerSeries.C (signShift ε p) *
        (expQuadratic c * PowerSeries.map (signShift ε).toRingHom F) := by
  have hE : PowerSeries.map MvPolynomial.C
        (PowerSeries.rescale (-∑ x, 1 / (2 * c x)) (PowerSeries.exp K)) *
      expLinear (fun x => -((ε x : ℤ) : K) / c x) *
        PowerSeries.map (signShift ε).toRingHom (expQuadratic c) = expQuadratic c := by
    rw [expQuadratic, expLinear, ← PowerSeries.rescale_map, PowerSeries.map_exp,
      ← PowerSeries.rescale_map, PowerSeries.map_exp, PowerSeries.exp_mul_exp_eq_exp_add,
      PowerSeries.exp_mul_exp_eq_exp_add, map_neg, map_sum, map_sum, ← sum_neg_distrib,
      ← sum_add_distrib, ← sum_add_distrib]
    congr 2
    refine sum_congr rfl fun x _ => ?_
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, signShift, aeval_X,
      aeval_C, MvPolynomial.algebraMap_eq]
    have hsq : (((ε x : ℤ) : K)) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (ε x) with h | h <;> simp [h]
    have h2 : MvPolynomial.C (-((ε x : ℤ) : K) / c x) +
        MvPolynomial.C (1 / (2 * c x)) * (2 * MvPolynomial.C ((ε x : ℤ) : K)) =
          (0 : MvPolynomial σ K) := by
      rw [← map_ofNat (MvPolynomial.C : K →+* MvPolynomial σ K) 2, ← map_mul, ← map_mul,
        ← map_add]
      have := hc x
      rw [show -((ε x : ℤ) : K) / c x + 1 / (2 * c x) * (2 * ((ε x : ℤ) : K)) = 0 by
        field_simp; ring, map_zero]
    have h3 : (MvPolynomial.C ((ε x : ℤ) : K) : MvPolynomial σ K) ^ 2 = 1 := by
      rw [← map_pow, hsq, map_one]
    linear_combination MvPolynomial.X x * h2 + MvPolynomial.C (1 / (2 * c x)) * h3
  generalize hP : PowerSeries.map MvPolynomial.C
        (PowerSeries.rescale (-∑ x, 1 / (2 * c x)) (PowerSeries.exp K)) *
      expLinear (fun x => -((ε x : ℤ) : K) / c x) = A at hE
  rw [gaussShift_apply, hP, map_mul, map_mul, PowerSeries.map_C,
    show (signShift ε).toRingHom p = signShift ε p from rfl]
  linear_combination (PowerSeries.C (signShift ε p) *
    PowerSeries.map (signShift ε).toRingHom F) * hE

omit [CharZero K] in
/-- Where `(∏ n_x) S` has moments, so has `ħ ^ m p S` for every polynomial `p` of degree at most
`2 m`, `m` being the number of variables. -/
theorem isSummable_X_pow_mul_C_mul_of_prod_X {S : PowerSeries (MvPolynomial σ K)}
    (h : IsSummable (PowerSeries.C (∏ x, MvPolynomial.X x) * S)) (p : MvPolynomial σ K)
    (hp : p.totalDegree ≤ 2 * Fintype.card σ) :
    IsSummable (PowerSeries.X ^ Fintype.card σ * (PowerSeries.C p * S)) := by
  classical
  have hP1 : (∏ x, MvPolynomial.X x : MvPolynomial σ K) =
      monomial (∑ x : σ, Finsupp.single x 1) 1 := by
    simp [MvPolynomial.X, monomial_sum_one]
  have hdeg1 : (∑ x : σ, Finsupp.single x 1 : σ →₀ ℕ).degree = Fintype.card σ := by
    simp [map_sum]
  have hshift : ∀ d e, (PowerSeries.coeff d S).coeff e ≠ 0 →
      (PowerSeries.coeff d (PowerSeries.C (∏ x, MvPolynomial.X x) * S)).coeff
        ((∑ x : σ, Finsupp.single x 1) + e) ≠ 0 := fun d e he => by
    rwa [PowerSeries.coeff_C_mul, hP1, MvPolynomial.coeff_monomial_mul, one_mul]
  have hSdeg : HasDegreeLE (-(Fintype.card σ : ℤ)) S := fun d e he => by
    have := h.1 d _ (hshift d e he)
    rw [map_add, hdeg1] at this
    omega
  have hSb : IsBounded S := fun N => by
    obtain ⟨D, hD⟩ := (isSummable_iff.1 h).2 N
    refine ⟨D, fun d e he hde => ?_⟩
    have := hD d _ (hshift d e he) (by rw [map_add, hdeg1]; omega)
    rw [map_add, hdeg1] at this
    omega
  have key : ∀ d e, (PowerSeries.coeff d (PowerSeries.X ^ Fintype.card σ * PowerSeries.C p)).coeff
      e ≠ 0 → d = Fintype.card σ ∧ e.degree ≤ 2 * Fintype.card σ := fun d e he => by
    rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C] at he
    split_ifs at he with hd hd'
    · exact ⟨by omega, (le_totalDegree (MvPolynomial.mem_support_iff.2 he)).trans hp⟩
    · exact absurd (by simp) he
    · exact absurd (by simp) he
  have hA : HasDegreeLE (Fintype.card σ : ℤ)
      (PowerSeries.X ^ Fintype.card σ * PowerSeries.C p) := fun d e he => by
    have := key d e he
    omega
  rw [← mul_assoc]
  refine isSummable_iff.2 ⟨?_,
    IsBounded.mul_left (a := Fintype.card σ) (fun d e he => by have := key d e he; omega) hSdeg hSb⟩
  have := hA.mul hSdeg
  rwa [add_neg_cancel] at this

omit [CharZero K] in
/-- The product of the squares `(n_x - ε_x)²` has degree at most twice the number of variables. -/
theorem totalDegree_prod_sub_sq_le (ε : σ → ℤˣ) :
    (∏ x, (MvPolynomial.X x - MvPolynomial.C ((ε x : ℤ) : K)) ^ 2).totalDegree ≤
      2 * Fintype.card σ := by
  refine (totalDegree_finsetProd _ _).trans ((sum_le_sum (g := fun _ => 2) fun x _ =>
    (totalDegree_pow _ _).trans ?_).trans (by simp [mul_comm]))
  refine (Nat.mul_le_mul le_rfl ((totalDegree_sub _ _).trans ?_)).trans (mul_one 2).le
  rw [totalDegree_X, totalDegree_C]
  exact (max_eq_left zero_le_one).le

omit [CharZero K] in
/-- The shift turns the squares `(n_x - ε_x)²` into `n_x²`. -/
theorem signShift_prod_sub_sq (ε : σ → ℤˣ) :
    signShift ε (∏ x, (MvPolynomial.X x - MvPolynomial.C ((ε x : ℤ) : K)) ^ 2) =
      ∏ x, MvPolynomial.X x ^ 2 := by
  simp [signShift]

omit [CharZero K] in
/-- The alternating sum of the squares `(n_x - ε_x)²` is `(-4) ^ m ∏ n_x`. -/
theorem sum_sign_mul_prod_sub_sq [DecidableEq σ] :
    ∑ ε : σ → ℤˣ, MvPolynomial.C ((∏ x, (ε x : ℤ) : ℤ) : K) *
        ∏ x, (MvPolynomial.X x - MvPolynomial.C ((ε x : ℤ) : K)) ^ 2 =
      MvPolynomial.C ((-4 : K) ^ Fintype.card σ) * ∏ x, MvPolynomial.X x := by
  have h1 : ∀ x : σ, ∑ u : ℤˣ, MvPolynomial.C ((u : ℤ) : K) *
      (MvPolynomial.X x - MvPolynomial.C ((u : ℤ) : K)) ^ 2 =
        MvPolynomial.C (-4) * MvPolynomial.X x := fun x => by
    rw [UnitsInt.univ, sum_insert (by decide), sum_singleton, map_neg, map_ofNat]
    push_cast [map_neg, map_one]
    ring
  rw [map_pow, ← card_univ, ← prod_const, ← prod_mul_distrib,
    ← prod_congr rfl fun x _ => h1 x, Fintype.prod_sum]
  refine sum_congr rfl fun ε _ => ?_
  rw [prod_mul_distrib]
  push_cast
  rw [map_prod]

/-- **The moments of alternating shifts and radial derivatives.** -/
theorem moments_prod_X_mul_exp_eq [DecidableEq σ] (hc : ∀ x, c x ≠ 0)
    {F Q : PowerSeries (MvPolynomial σ K)}
    (hF : IsSummable (PowerSeries.C (∏ x, MvPolynomial.X x) * expQuadratic c * F))
    (hQ : IsSummable (PowerSeries.C (∏ x, MvPolynomial.X x ^ 2) * expQuadratic c * Q))
    (hFQ : ∀ d, alternatingShift (PowerSeries.coeff d F) =
      (2 : K) ^ Fintype.card σ • radialDerivative (PowerSeries.coeff d Q)) :
    moments c (PowerSeries.C (∏ x, MvPolynomial.X x) * expQuadratic c * F) =
      moments c (PowerSeries.C (∏ x, MvPolynomial.X x ^ 2) * expQuadratic c * Q) := by
  set m := Fintype.card σ with hm
  rw [mul_assoc] at hF hQ ⊢
  rw [mul_assoc]
  obtain ⟨hA, hMA⟩ := moments_prod_sq_mul_partialRadialDerivative hc hQ univ
  rw [partialRadialDerivative_univ, card_univ] at hMA
  rw [partialRadialDerivative_univ] at hA
  -- the summands that are translated
  set U : (σ → ℤˣ) → PowerSeries (MvPolynomial σ K) := fun ε => PowerSeries.X ^ m *
    (PowerSeries.C (∏ x, (MvPolynomial.X x - MvPolynomial.C ((ε x : ℤ) : K)) ^ 2) *
      (expQuadratic c * F)) with hU
  have hUs : ∀ ε, IsSummable (U ε) := fun ε =>
    isSummable_X_pow_mul_C_mul_of_prod_X hF _ (totalDegree_prod_sub_sq_le ε)
  have hTU : ∀ ε, gaussShift c ε (U ε) = PowerSeries.X ^ m *
      (PowerSeries.C (∏ x, MvPolynomial.X x ^ 2) *
        (expQuadratic c * PowerSeries.map (signShift ε).toRingHom F)) := fun ε => by
    rw [hU, gaussShift_X_pow_mul, gaussShift_C_mul_expQuadratic_mul ε hc,
      signShift_prod_sub_sq]
  set sgn : (σ → ℤˣ) → K := fun ε => ((∏ x, (ε x : ℤ) : ℤ) : K) with hsgn
  have hsumT : ∑ ε, PowerSeries.C (MvPolynomial.C (sgn ε)) * gaussShift c ε (U ε) =
      PowerSeries.C (MvPolynomial.C ((2 : K) ^ m)) * (PowerSeries.X ^ m *
        (PowerSeries.C (∏ x, MvPolynomial.X x ^ 2) *
          (expQuadratic c * mapCoeff radialDerivative Q))) := by
    have hΔ : ∑ ε, PowerSeries.C (MvPolynomial.C (sgn ε)) *
        PowerSeries.map (signShift ε).toRingHom F =
          PowerSeries.C (MvPolynomial.C ((2 : K) ^ m)) * mapCoeff radialDerivative Q := by
      ext1 d
      rw [map_sum, PowerSeries.coeff_C_mul, coeff_mapCoeff, ← smul_eq_C_mul, ← hFQ,
        alternatingShift, LinearMap.sum_apply]
      refine sum_congr rfl fun ε _ => ?_
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, LinearMap.smul_apply, smul_eq_C_mul]
      rfl
    simp only [hTU]
    rw [← mul_left_comm (PowerSeries.X ^ m), mul_left_comm (PowerSeries.C (MvPolynomial.C _))
      (PowerSeries.C (∏ x, MvPolynomial.X x ^ 2)), mul_left_comm (PowerSeries.C (MvPolynomial.C _))
      (expQuadratic c), ← hΔ, mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun ε _ => by ring
  have hsumU : ∑ ε, PowerSeries.C (MvPolynomial.C (sgn ε)) * U ε =
      PowerSeries.C (MvPolynomial.C ((-4 : K) ^ m)) *
        (PowerSeries.X ^ m * (PowerSeries.C (∏ x, MvPolynomial.X x) * (expQuadratic c * F))) := by
    calc ∑ ε, PowerSeries.C (MvPolynomial.C (sgn ε)) * U ε
        = PowerSeries.X ^ m * (PowerSeries.C (∑ ε : σ → ℤˣ, MvPolynomial.C (sgn ε) *
            ∏ x, (MvPolynomial.X x - MvPolynomial.C ((ε x : ℤ) : K)) ^ 2) *
              (expQuadratic c * F)) := by
          rw [map_sum, sum_mul, mul_sum]
          exact sum_congr rfl fun ε _ => by rw [hU, map_mul]; ring
      _ = _ := by rw [sum_sign_mul_prod_sub_sq, map_mul]; ring
  have hXA : IsSummable (PowerSeries.X ^ m * (PowerSeries.C (∏ x, MvPolynomial.X x ^ 2) *
      (expQuadratic c * mapCoeff radialDerivative Q))) := by
    have := hA.expType_mul (isExpType_map_C (σ := σ) (K := K) (PowerSeries.X ^ m))
    rwa [map_pow, PowerSeries.map_X] at this
  have hXF : IsSummable (PowerSeries.X ^ m * (PowerSeries.C (∏ x, MvPolynomial.X x) * (expQuadratic c * F))) := by
    have := hF.expType_mul (isExpType_map_C (σ := σ) (K := K) (PowerSeries.X ^ m))
    rwa [map_pow, PowerSeries.map_X] at this
  have key : moments c (∑ ε, PowerSeries.C (MvPolynomial.C (sgn ε)) * gaussShift c ε (U ε)) =
      moments c (∑ ε, PowerSeries.C (MvPolynomial.C (sgn ε)) * U ε) := by
    rw [moments_sum fun ε _ => ((hUs ε).gaussShift ε).C_mul _,
      moments_sum fun ε _ => (hUs ε).C_mul _]
    exact sum_congr rfl fun ε _ => by
      rw [moments_C_mul ((hUs ε).gaussShift ε), moments_C_mul (hUs ε),
        moments_gaussShift ε hc (hUs ε)]
  rw [hsumT, hsumU, moments_C_mul hXA, moments_C_mul hXF, moments_X_pow_mul hA,
    moments_X_pow_mul hF, hMA] at key
  have h4 : ((-4 : K) ^ m) = (2 : K) ^ m * (-2) ^ m := by
    rw [← mul_pow]; norm_num
  rw [h4, map_mul] at key
  have hne : PowerSeries.C ((2 : K) ^ m) * PowerSeries.C ((-2 : K) ^ m) * PowerSeries.X ^ m ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by simp) (by simp)) (pow_ne_zero _ PowerSeries.X_ne_zero)
  refine mul_left_cancel₀ hne ?_
  linear_combination -key

end FormalGauss

end
