/-
Normalisation of sums over colours with a diagonal linking form.
-/
import Canon.Lemmas.WRT.FormalGauss
import Canon.Lemmas.WRT.OhtsukiCongruence.GaussSum
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Int.NatAbs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# The normalisation of surgery sums with diagonal linking

For framings `g i` and fixed norms `T j` the product of the Gauss sums of `g i * T j` is
`(∏ |g i| / p) ^ r` times the one for the signs of the framings, `r` the number of norms. So a sum
normalised by the unknots of framing `±1` is a quotient of sums normalised by their Gauss sums.
The corresponding ratio of variances gives a power of `∏ |g i|`, and polynomials with rational
values at integer points have rational coefficients, so moments of such series are rational.

## Main results

* `OhtsukiGauss.prod_sum_addChar_sq_eq`
* `OhtsukiGauss.jacobiSym_pow_mul_div_prod_eq`
* `OhtsukiGauss.prod_variance_pow_div_sign`
* `FormalGauss.exists_map_eq_moments`
-/

noncomputable section

open Finset CyclotomicAdic

namespace OhtsukiGauss

variable {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (hp2 : p ≠ 2)

/-- The sign of a framing prime to `p` is prime to `p`. -/
theorem intCast_sign_ne_zero {f : ℤ} (hf : (f : ZMod p) ≠ 0) :
    (f.sign : ZMod p) ≠ 0 := fun h =>
  hf (by rw [← Int.sign_mul_natAbs f, Int.cast_mul, h, zero_mul])

include hp2 in
/-- A framing enters a Gauss sum by its sign and the Legendre symbol of its absolute value. -/
theorem sum_addChar_sq_framing {f : ℤ} {t : ZMod p} (hf : (f : ZMod p) ≠ 0) (ht : t ≠ 0) :
    ∑ x, character hζ ((f : ZMod p) * t * x ^ 2) =
      legendre p (f.natAbs : ZMod p) * ∑ x, character hζ ((f.sign : ZMod p) * t * x ^ 2) := by
  rw [sum_addChar_sq hζ hp2 (mul_ne_zero hf ht),
    sum_addChar_sq hζ hp2 (mul_ne_zero (intCast_sign_ne_zero hf) ht), ← mul_assoc, ← map_mul]
  congr 2
  rw [← mul_assoc, ← Int.cast_natCast, ← Int.cast_mul, mul_comm (f.natAbs : ℤ),
    Int.sign_mul_natAbs]

/-- The Legendre symbol of a product of absolute values, read in the complex numbers. -/
theorem jacobiSym_prod_natAbs {ι : Type*} [Fintype ι] (g : ι → ℤ) :
    (jacobiSym ((∏ i, g i).natAbs : ℤ) p : ℂ) = ∏ i, legendre p ((g i).natAbs : ZMod p) := by
  rw [show (∏ i, g i).natAbs = ∏ i, (g i).natAbs from map_prod Int.natAbsHom g univ,
    ← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast, Nat.cast_prod, map_prod,
    Int.cast_prod]
  exact prod_congr rfl fun i _ => rfl

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {g : ι → ℤ} {t : κ → ZMod p}

include hp2 in
/-- The product of the Gauss sums of `g i * t j` over that for the signs of `g`. -/
theorem prod_sum_addChar_sq_eq (hg : ∀ i, (g i : ZMod p) ≠ 0) (ht : ∀ j, t j ≠ 0) :
    ∏ i, ∏ j, ∑ x, character hζ ((g i : ZMod p) * t j * x ^ 2) =
      (jacobiSym ((∏ i, g i).natAbs : ℤ) p : ℂ) ^ Fintype.card κ *
        ∏ i, ∏ j, ∑ x, character hζ (((g i).sign : ZMod p) * t j * x ^ 2) := by
  rw [jacobiSym_prod_natAbs, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_congr rfl fun j _ => sum_addChar_sq_framing hζ hp2 (hg i) (ht j), prod_mul_distrib,
    prod_const, Finset.card_univ]

include hp2 in
/-- A sum normalised by one value `U i` for each component and the Legendre symbols is the
quotient of the sums normalised by their Gauss sums, `U i` by those of the sign of `g i`. -/
theorem jacobiSym_pow_mul_div_prod_eq (hg : ∀ i, (g i : ZMod p) ≠ 0) (ht : ∀ j, t j ≠ 0) (S : ℂ)
    (U : ι → ℂ) :
    (jacobiSym ((∏ i, g i).natAbs : ℤ) p : ℂ) ^ Fintype.card κ * (S / ∏ i, U i) =
      S / (∏ i, ∏ j, ∑ x, character hζ ((g i : ZMod p) * t j * x ^ 2)) /
        ∏ i, U i / ∏ j, ∑ x, character hζ (((g i).sign : ZMod p) * t j * x ^ 2) := by
  have hG : (∏ i, ∏ j, ∑ x, character hζ (((g i).sign : ZMod p) * t j * x ^ 2)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j _ =>
      sum_addChar_sq_ne_zero hζ hp2 (mul_ne_zero (intCast_sign_ne_zero (hg i)) (ht j))
  set J := (jacobiSym ((∏ i, g i).natAbs : ℤ) p : ℂ) with hJdef
  have hJ : J * J = 1 := by
    rw [hJdef, jacobiSym_prod_natAbs, ← prod_mul_distrib]
    refine prod_eq_one fun i _ => ?_
    have h : ((g i).natAbs : ZMod p) ≠ 0 := fun h =>
      hg i (by rw [← Int.sign_mul_natAbs (g i), Int.cast_mul, Int.cast_natCast, h, mul_zero])
    rw [← map_mul, ← sq]
    exact (congrArg Int.cast (quadraticChar_sq_one' h)).trans Int.cast_one
  have hJr : (J ^ Fintype.card κ)⁻¹ = J ^ Fintype.card κ := by
    rw [← inv_pow, inv_eq_of_mul_eq_one_right hJ]
  rw [prod_sum_addChar_sq_eq hζ hp2 hg ht, prod_div_distrib, div_mul_eq_div_div, ← hJdef]
  rw [div_eq_mul_inv S (J ^ _), hJr]
  field_simp

/-- The ratio of the variances `a / g` to those of the signs, to the power `N` on each
component, is the inverse power of the absolute value of the product. -/
theorem prod_variance_pow_div_sign {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι]
    {g : ι → ℤ} (hg : ∀ i, g i ≠ 0) {a C : K} (ha : a ≠ 0) (hC : C ≠ 0) (N : ℕ) :
    ∏ i, ((a / (g i : K)) ^ N * C) / ((a / ((g i).sign : K)) ^ N * C) =
      (((∏ i, g i).natAbs : K) ^ N)⁻¹ := by
  rw [show (∏ i, g i).natAbs = ∏ i, (g i).natAbs from map_prod Int.natAbsHom g univ, Nat.cast_prod,
    ← prod_pow, ← prod_inv_distrib]
  refine prod_congr rfl fun i _ => ?_
  have h : (g i : K) = ((g i).sign : K) * ((g i).natAbs : K) := by
    rw [← Int.cast_natCast, ← Int.cast_mul, Int.sign_mul_natAbs]
  have hs : ((g i).sign : K) ≠ 0 := by simpa [Int.sign_eq_zero_iff_zero] using hg i
  have hn : ((g i).natAbs : K) ≠ 0 := by simpa using hg i
  rw [h, mul_div_mul_right _ _ hC, ← div_pow, ← inv_pow]
  congr 1
  field_simp

end OhtsukiGauss

namespace FormalGauss

variable {σ : Type*} {K : Type*} [Field K] [CharZero K]

/-- A polynomial with rational values at all integer points has rational coefficients. -/
theorem exists_map_eq_of_forall_eval_rat (P : MvPolynomial σ K)
    (h : ∀ a : σ → ℤ, ∃ q : ℚ, MvPolynomial.eval (fun i => (a i : K)) P = (q : K)) :
    ∃ P₀ : MvPolynomial σ ℚ, MvPolynomial.map (algebraMap ℚ K) P₀ = P := by
  classical
  -- a linear retraction onto the rationals, applied to the coefficients
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ K).injective)
  have hφr : ∀ q : ℚ, φ (q : K) = q := fun q => by
    simpa [Algebra.linearMap_apply, eq_ratCast] using LinearMap.congr_fun hφ q
  refine ⟨∑ d ∈ P.support, MvPolynomial.monomial d (φ (P.coeff d)), ?_⟩
  refine MvPolynomial.funext_set (fun _ => Set.range (Int.cast : ℤ → K))
    (fun _ => Set.infinite_range_of_injective Int.cast_injective) fun x hx => ?_
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_range, forall_const] at hx
  choose a ha using hx
  obtain rfl : (fun i => (a i : K)) = x := funext ha
  obtain ⟨q, hq⟩ := h a
  have key : φ (MvPolynomial.eval (fun i => (a i : K)) P) =
      ∑ d ∈ P.support, φ (P.coeff d) * ∏ i ∈ d.support, (a i : ℚ) ^ d i := by
    rw [MvPolynomial.eval_eq, map_sum]
    refine sum_congr rfl fun d _ => ?_
    have hd : P.coeff d * ∏ i ∈ d.support, (a i : K) ^ d i =
        (∏ i ∈ d.support, (a i : ℚ) ^ d i) • P.coeff d := by
      rw [Algebra.smul_def, eq_ratCast, mul_comm]
      push_cast
      rfl
    rw [hd, map_smul, smul_eq_mul, mul_comm]
  rw [hq, hφr] at key
  rw [hq, key, map_sum, map_sum]
  simp only [MvPolynomial.map_monomial, MvPolynomial.eval_monomial, Finsupp.prod, eq_ratCast,
    Rat.cast_sum, Rat.cast_mul, Rat.cast_prod, Rat.cast_pow, Rat.cast_intCast]

variable [Fintype σ]

/-- A series of polynomials with rational values at integer points is one over the rationals, and
so are its moments for rational variances. -/
theorem exists_map_eq_moments (R : PowerSeries (MvPolynomial σ K))
    (h : ∀ d, ∀ a : σ → ℤ,
      ∃ q : ℚ, MvPolynomial.eval (fun i => (a i : K)) (PowerSeries.coeff d R) = (q : K))
    (c : σ → ℚ) :
    ∃ R₀ : PowerSeries (MvPolynomial σ ℚ),
      PowerSeries.map (MvPolynomial.map (algebraMap ℚ K)) R₀ = R ∧
      (IsSummable R → IsSummable R₀) ∧
        PowerSeries.map (algebraMap ℚ K) (moments c R₀) = moments (fun i => (c i : K)) R := by
  choose P hP using fun d => exists_map_eq_of_forall_eval_rat _ (h d)
  have hR : PowerSeries.map (MvPolynomial.map (algebraMap ℚ K)) (PowerSeries.mk P) = R :=
    PowerSeries.ext fun d => by rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, hP]
  refine ⟨PowerSeries.mk P, hR, fun hs => ?_, ?_⟩
  · have hne : ∀ d e, (PowerSeries.coeff d (PowerSeries.mk P)).coeff e ≠ 0 →
        (PowerSeries.coeff d R).coeff e ≠ 0 := fun d e he => by
      rw [PowerSeries.coeff_mk] at he
      rw [← hP, MvPolynomial.coeff_map]
      exact (map_ne_zero _).2 he
    exact ⟨fun d e he => hs.1 d e (hne d e he), fun N =>
      (hs.2 N).imp fun D hD e he => hD e (hne _ e he)⟩
  · rw [← moments_map, hR]
    congr 1

end FormalGauss

end
