import Canon.Other.Proofs.Lemmas.Algebra.QuadraticPochhammer.Local
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Quadratic exponents and products of `q`-Pochhammer type

For a unit `q` of a commutative ring and a function `Q` on integer vectors that is a polynomial
of degree at most two, with `d i * c ∣ Q (x + c eᵢ) - Q x`, the linear functional
`X ^ x ↦ q ^ Q x` takes multiples of `∏ᵢ ∏_{j < n i} (1 - q ^ (d i * (m i + j)) Xᵢ)` to multiples
of the product of the values at `q` of the cyclotomic polynomials, the `k`-th to the power
`⌈e k / 2⌉`, where `e k` is the multiplicity of `Φ k` in `∏ᵢ ∏_{j ≤ n i} (q ^ (d i * j) - 1)`.
So the square of such a value is divisible by that product. The ring of integral Laurent
polynomials is the universal case. This generalises the special case of a theorem of Beliakova,
Chen and Lê that Habiro and Lê use.

## Main definitions

* `Canon.QuadraticPochhammer.halfProduct`: the product of cyclotomic values.

## Main statements

* `Canon.QuadraticPochhammer.halfProduct_dvd_functional`: the divisibility.
* `Canon.QuadraticPochhammer.halfProduct_sq`: the square of the product.
-/

open Finset

namespace Canon.QuadraticPochhammer

variable {σ : Type*}

/-- The multiplicity of the `k`-th cyclotomic polynomial in
`∏ᵢ ∏_{1 ≤ j ≤ n i} (q ^ (d i * j) - 1)`. -/
def multiplicity [Fintype σ] (d n : σ → ℕ) (k : ℕ) : ℕ :=
  ∑ i, #{j ∈ Icc 1 (n i) | k ∣ d i * j}

/-- The product of the values at `q` of the cyclotomic polynomials, the `k`-th to half its
multiplicity in `∏ᵢ ∏_{1 ≤ j ≤ n i} (q ^ (d i * j) - 1)`, rounded up. -/
noncomputable def halfProduct [Fintype σ] {R : Type*} [CommRing R] (q : R) (d n : σ → ℕ) : R :=
  ∏ k ∈ Icc 1 (∑ i, d i * n i),
    (Polynomial.cyclotomic k R).eval q ^ ((multiplicity d n k + 1) / 2)

section HalfProduct

variable [Fintype σ] {R : Type*} [CommRing R]

theorem map_halfProduct {S : Type*} [CommRing S] (f : R →+* S) (q : R) (d n : σ → ℕ) :
    f (halfProduct q d n) = halfProduct (f q) d n := by
  rw [halfProduct, halfProduct, map_prod]
  refine prod_congr rfl fun k _ ↦ ?_
  rw [map_pow, ← Polynomial.map_cyclotomic k f, Polynomial.eval_map_apply]

/-- The square of `halfProduct` is the product of the `q ^ (d i * j) - 1` times the values of the
cyclotomic polynomials of odd multiplicity. -/
theorem halfProduct_sq (q : R) (d n : σ → ℕ) (hd : ∀ i, 0 < d i) :
    halfProduct q d n ^ 2 =
      (∏ k ∈ Icc 1 (∑ i, d i * n i) with multiplicity d n k % 2 = 1,
        (Polynomial.cyclotomic k R).eval q) * ∏ i, ∏ j ∈ Icc 1 (n i), (q ^ (d i * j) - 1) := by
  set B := Icc 1 (∑ i, d i * n i) with hB
  have hfac : ∀ i, ∀ j ∈ Icc 1 (n i), q ^ (d i * j) - 1 =
      ∏ k ∈ B, (Polynomial.cyclotomic k R).eval q ^ (if k ∣ d i * j then 1 else 0) :=
    fun i j hj ↦ by
    rw [mem_Icc] at hj
    have hpos : 0 < d i * j := Nat.mul_pos (hd i) hj.1
    have h := congrArg (Polynomial.eval q) (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hpos R)
    rw [Polynomial.eval_prod] at h
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at h
    simp only [pow_ite, pow_one, pow_zero]
    rw [← h, ← prod_filter]
    refine prod_congr (Finset.ext fun k ↦ ?_) fun _ _ ↦ rfl
    simp only [mem_filter, Nat.mem_divisors, hB, mem_Icc]
    refine ⟨fun hk ↦ ⟨⟨Nat.pos_of_dvd_of_pos hk.1 hpos, ?_⟩, hk.1⟩,
      fun hk ↦ ⟨hk.2, hpos.ne'⟩⟩
    exact (Nat.le_of_dvd hpos hk.1).trans ((Nat.mul_le_mul_left _ hj.2).trans
      (single_le_sum_of_canonicallyOrdered (f := fun i ↦ d i * n i) (mem_univ i)))
  have hP : ∏ i, ∏ j ∈ Icc 1 (n i), (q ^ (d i * j) - 1) =
      ∏ k ∈ B, (Polynomial.cyclotomic k R).eval q ^ multiplicity d n k := by
    simp only [multiplicity, card_filter, ← prod_pow_eq_pow_sum]
    rw [prod_comm]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [prod_comm]
    exact prod_congr rfl fun j hj ↦ hfac i j hj
  rw [hP, prod_filter, ← prod_mul_distrib, halfProduct, ← prod_pow]
  refine prod_congr rfl fun k _ ↦ ?_
  rw [← pow_mul]
  split_ifs with h
  · rw [← pow_succ']
    congr 1
    omega
  · rw [one_mul]
    congr 1
    omega

theorem halfProduct_dvd_of_forall {f : Polynomial ℤ} (d n : σ → ℕ)
    (h : ∀ k, 0 < k → ∀ z : ℂ, IsPrimitiveRoot z k → (Polynomial.X - Polynomial.C z) ^
      ((multiplicity d n k + 1) / 2) ∣ f.map (Int.castRingHom ℂ)) :
    halfProduct (Polynomial.X : Polynomial ℤ) d n ∣ f := by
  have hX : ∀ k, (Polynomial.cyclotomic k (Polynomial ℤ)).eval Polynomial.X =
      Polynomial.cyclotomic k ℤ := fun k ↦ by
    rw [← Polynomial.map_cyclotomic k Polynomial.C, Polynomial.eval_map, Polynomial.eval₂_C_X]
  simp only [halfProduct, hX]
  rw [← Polynomial.map_dvd_map (Int.castRingHom ℂ) Int.cast_injective
    (Polynomial.monic_prod_of_monic _ _ fun k _ ↦ (Polynomial.cyclotomic.monic k ℤ).pow _),
    Polynomial.map_prod]
  simp only [Polynomial.map_pow, Polynomial.map_cyclotomic]
  refine prod_dvd_of_coprime (fun k _ l _ hkl ↦ ?_) fun k hk ↦ ?_
  · have := (Polynomial.cyclotomic.isCoprime_rat hkl).map
      (Polynomial.mapRingHom (algebraMap ℚ ℂ))
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_cyclotomic] at this
    exact this.pow
  · have hk0 : 0 < k := (mem_Icc.1 hk).1
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots
      (Complex.isPrimitiveRoot_exp k hk0.ne'), ← prod_pow]
    refine prod_dvd_of_coprime (fun z _ z' _ hzz ↦ ?_) fun z hz ↦ ?_
    · exact (Polynomial.pairwise_coprime_X_sub_C Function.injective_id hzz).pow
    · exact h k hk0 z ((mem_primitiveRoots hk0).1 hz)

end HalfProduct

/-- The universal case, for Laurent polynomials over the integers. -/
theorem halfProduct_dvd_functional_laurent [Fintype σ] [DecidableEq σ] {d : σ → ℕ}
    {Q : (σ → ℤ) → ℤ} (hQ : IsExponent d Q) (n : σ → ℕ) (m : σ → ℤ)
    (y : σ →₀ ℕ) (T₁ : (LaurentPolynomial ℤ)ˣ)
    (hT : (T₁ : LaurentPolynomial ℤ) = LaurentPolynomial.T 1) :
    halfProduct (T₁ : LaurentPolynomial ℤ) d n ∣ functional T₁ Q
      ((∏ i, ∏ j ∈ range (n i), (1 - MvPolynomial.C
        ((T₁ ^ ((d i : ℤ) * (m i + (j : ℤ))) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) *
          MvPolynomial.X i)) * MvPolynomial.monomial y 1) := by
  set Y := functional T₁ Q ((∏ i, ∏ j ∈ range (n i), (1 - MvPolynomial.C
    ((T₁ ^ ((d i : ℤ) * (m i + (j : ℤ))) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) *
      MvPolynomial.X i)) * MvPolynomial.monomial y 1) with hY
  obtain ⟨s, f, hf⟩ := LaurentPolynomial.exists_T_pow Y
  suffices hdvd : halfProduct (Polynomial.X : Polynomial ℤ) d n ∣ f by
    have h := map_dvd (Polynomial.toLaurent (R := ℤ)) hdvd
    rw [map_halfProduct, hf, Polynomial.toLaurent_X, ← hT] at h
    exact (LaurentPolynomial.isUnit_T (s : ℤ)).dvd_mul_right.1 h
  refine halfProduct_dvd_of_forall d n fun k hk z hz ↦ ?_
  have hexp : multiplicity d n k = ∑ i, n i / orderOf (z ^ d i) :=
    sum_congr rfl fun i _ ↦ by
      rw [← Nat.Ioc_filter_dvd_card_eq_div (n i) (orderOf (z ^ d i)),
        show Icc 1 (n i) = Ioc 0 (n i) from Finset.Icc_add_one_left_eq_Ioc 0 _]
      refine congrArg card (filter_congr fun j _ ↦ ?_)
      rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, ← hz.pow_eq_one_iff_dvd]
  rw [hexp]
  set t := ((∑ i, n i / orderOf (z ^ d i)) + 1) / 2 with ht
  let J : Ideal (Polynomial ℂ) := Ideal.span {(Polynomial.X - Polynomial.C z) ^ t}
  have hz0 : z ≠ 0 := hz.ne_zero hk.ne'
  let ε : Polynomial ℂ ⧸ J :=
    Ideal.Quotient.mk J (Polynomial.C z⁻¹ * (Polynomial.X - Polynomial.C z))
  have hεt : ε ^ t = 0 := by
    rw [← map_pow, mul_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hone : IsUnit (1 + ε) := IsNilpotent.isUnit_one_add ⟨t, hεt⟩
  have hunit : IsUnit (algebraMap ℂ (Polynomial ℂ ⧸ J) z * (1 + ε)) :=
    ((isUnit_iff_ne_zero.2 hz0).map (algebraMap ℂ (Polynomial ℂ ⧸ J))).mul hone
  set u := hunit.unit with hu
  have hX : (u : Polynomial ℂ ⧸ J) = Ideal.Quotient.mk J Polynomial.X := by
    rw [hu, IsUnit.unit_spec, IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (Polynomial ℂ ⧸ J),
      Ideal.Quotient.algebraMap_eq, ← map_one (Ideal.Quotient.mk J), ← map_add, ← map_mul]
    congr 1
    rw [Polynomial.algebraMap_eq, mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hz0,
      map_one, one_mul, add_sub_cancel]
  let ψ : LaurentPolynomial ℤ →+* Polynomial ℂ ⧸ J :=
    LaurentPolynomial.eval₂ (Int.castRingHom _) u
  have hψT : Units.map ψ.toMonoidHom T₁ = u := by
    ext
    change ψ (T₁ : LaurentPolynomial ℤ) = _
    rw [hT]
    simp [ψ]
  have hψY : ψ Y = 0 := by
    refine eq_zero_of_zero_dvd ?_
    rw [hY, map_functional, hψT, map_mul, map_prod, MvPolynomial.map_monomial, map_one]
    simp only [map_prod, map_sub, map_one, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
    have h : ∀ e : ℤ, ψ ((T₁ ^ e : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
        ((u ^ e : (Polynomial ℂ ⧸ J)ˣ) : Polynomial ℂ ⧸ J) := fun e ↦ by
      rw [← hψT, ← map_zpow]
      rfl
    simp only [h, ← hεt]
    exact dvd_functional_prod hk hz (by rw [hu, IsUnit.unit_spec]) hQ n m _
  have hev : Ideal.Quotient.mk J (f.map (Int.castRingHom ℂ)) = 0 := by
    have h2 : (Ideal.Quotient.mk J).comp (Polynomial.mapRingHom (Int.castRingHom ℂ)) =
        Polynomial.eval₂RingHom (Int.castRingHom _) (u : Polynomial ℂ ⧸ J) :=
      Polynomial.ringHom_ext (fun i ↦ by simp) (by simp [hX])
    have h1 : ψ (Polynomial.toLaurent f) = 0 := by rw [hf, map_mul, hψY, zero_mul]
    rw [LaurentPolynomial.eval₂_toLaurent] at h1
    exact (RingHom.congr_fun h2 f).trans h1
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hev)

/-- The functional `X ^ x ↦ q ^ Q x` takes multiples of
`∏ᵢ ∏_{j < n i} (1 - q ^ (d i * (m i + j)) Xᵢ)` to multiples of `halfProduct q d n`. -/
theorem halfProduct_dvd_functional [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R] (q : Rˣ)
    {d : σ → ℕ} {Q : (σ → ℤ) → ℤ} (hQ : IsExponent d Q) (n : σ → ℕ)
    (m : σ → ℤ) (p : MvPolynomial σ R) :
    halfProduct (q : R) d n ∣ functional q Q
      ((∏ i, ∏ j ∈ range (n i), (1 - MvPolynomial.C
        ((q ^ ((d i : ℤ) * (m i + (j : ℤ))) : Rˣ) : R) * MvPolynomial.X i)) * p) := by
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr => rw [mul_add, map_add]; exact dvd_add hp hr
  | monomial y r =>
    rw [show MvPolynomial.monomial y r = MvPolynomial.C r * MvPolynomial.monomial y 1 by
      rw [MvPolynomial.C_mul_monomial, mul_one], mul_left_comm, functional_C_mul]
    refine dvd_mul_of_dvd_right ?_ r
    let T₁ : (LaurentPolynomial ℤ)ˣ := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
    let ψ : LaurentPolynomial ℤ →+* R := LaurentPolynomial.eval₂ (Int.castRingHom R) q
    have hψT : Units.map ψ.toMonoidHom T₁ = q := by
      ext
      simp [ψ, T₁]
    have hval : ψ (T₁ : LaurentPolynomial ℤ) = q := congrArg Units.val hψT
    have hzpow : ∀ e : ℤ, ψ ((T₁ ^ e : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
        ((q ^ e : Rˣ) : R) := fun e ↦ by
      rw [← hψT, ← map_zpow]
      rfl
    have h := map_dvd ψ (halfProduct_dvd_functional_laurent hQ n m y T₁ (IsUnit.unit_spec _))
    rw [map_functional, hψT, map_halfProduct, hval] at h
    simpa only [map_mul, map_prod, map_sub, map_one, MvPolynomial.map_monomial,
      MvPolynomial.map_C, MvPolynomial.map_X, hzpow] using h

end Canon.QuadraticPochhammer
