/-
Products of distances of roots of unity from one determine their exponents up to sign.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The algebra of the classification of lens spaces

The torsion of a lens space gives, at all `p`-th roots of unity `t`, products of two distances
`‖t ^ a - 1‖`.  Equal products determine the exponents up to sign: this is the lemma of Franz in
the case of two factors, which here needs only a comparison of one Fourier coefficient.

## Main results

* `Manifold3.LensClassification.modEq_or_modEq_of_norm_eq`: if
  `‖t ^ c - 1‖ ‖t ^ b - 1‖ = ‖t - 1‖ ‖t ^ u - 1‖` at all `p`-th roots of unity then one of
  `c` and `b` is `± 1` modulo `p`.
* `Manifold3.LensClassification.norm_eval₂_eq_one_of_isUnit`: units of `ℤ[T;T⁻¹]` have absolute
  value one on the unit circle.
* `Manifold3.LensClassification.exists_eq_T_pow_sub_one`: a divisor of `T ^ c - 1` in `ℤ[T;T⁻¹]`
  that vanishes at all `c`-th roots of unity is `T ^ c - 1` up to a unit.
-/

open Finset

namespace Manifold3.LensClassification

/-- The sum of the `i`-th powers of all `p`-th roots of unity counts the multiples of `p`. -/
theorem sum_zpow_primitiveRoot {p : ℕ} [NeZero p] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (i : ℤ) :
    ∑ n ∈ range p, (ζ ^ n) ^ i = if (p : ℤ) ∣ i then (p : ℂ) else 0 := by
  have e : ∀ n : ℕ, (ζ ^ n) ^ i = (ζ ^ i) ^ n := fun n => by
    rw [← zpow_natCast ζ n, ← zpow_natCast (ζ ^ i) n, zpow_comm]
  simp only [e]
  split_ifs with h
  · simp [(hζ.zpow_eq_one_iff_dvd i).2 h]
  · have h1 : ζ ^ i ≠ 1 := fun h1 => h ((hζ.zpow_eq_one_iff_dvd i).1 h1)
    have hp : (ζ ^ i) ^ p = 1 := by
      rw [← zpow_natCast (ζ ^ i) p, zpow_comm, zpow_natCast, hζ.pow_eq_one, one_zpow]
    rw [geom_sum_eq h1, hp, sub_self, zero_div]

/-- On the unit circle the square of a distance from one is a Laurent polynomial. -/
theorem norm_zpow_sub_one_sq {t : ℂ} (ht : ‖t‖ = 1) (c : ℤ) :
    ((‖t ^ c - 1‖ : ℝ) : ℂ) ^ 2 = 2 - t ^ c - t ^ (-c) := by
  have hconj : (starRingEnd ℂ) (t ^ c) = t ^ (-c) := by
    rw [map_zpow₀, ← Complex.inv_eq_conj ht, inv_zpow']
  rw [← Complex.mul_conj', map_sub, map_one, hconj, mul_sub, sub_mul, ← zpow_add₀
    (norm_ne_zero_iff.1 (ht ▸ one_ne_zero)), add_neg_cancel, zpow_zero]
  ring

/-- **Franz's lemma for two factors.** If `‖t ^ c - 1‖ ‖t ^ b - 1‖ = ‖t - 1‖ ‖t ^ u - 1‖` at all
`p`-th roots of unity, `p ≥ 3` and `u` is coprime to `p`, then `c` or `b` is `± 1` modulo `p`. -/
theorem modEq_or_modEq_of_norm_eq {p : ℕ} (hp : 3 ≤ p) {c b u : ℤ} (hu : IsCoprime (p : ℤ) u)
    (h : ∀ t : ℂ, t ^ p = 1 → ‖t ^ c - 1‖ * ‖t ^ b - 1‖ = ‖t - 1‖ * ‖t ^ u - 1‖) :
    c ≡ 1 [ZMOD p] ∨ c ≡ -1 [ZMOD p] ∨ b ≡ 1 [ZMOD p] ∨ b ≡ -1 [ZMOD p] := by
  have : NeZero p := ⟨by omega⟩
  set ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (by omega)
  -- the expansion of both products, paired with the inverse of the root
  let g : ℤ → ℤ → ℂ → ℂ := fun a a' t =>
    4 * t ^ (-1 : ℤ) - 2 * t ^ (a - 1) - 2 * t ^ (-a - 1) - 2 * t ^ (a' - 1) - 2 * t ^ (-a' - 1) +
      (t ^ (a + a' - 1) + t ^ (a - a' - 1) + t ^ (-a + a' - 1) + t ^ (-a - a' - 1))
  have hg : ∀ a a' (n : ℕ), ((‖(ζ ^ n) ^ a - 1‖ : ℝ) : ℂ) ^ 2 *
      ((‖(ζ ^ n) ^ a' - 1‖ : ℝ) : ℂ) ^ 2 * (ζ ^ n) ^ (-1 : ℤ) = g a a' (ζ ^ n) := fun a a' n => by
    have h1 : ‖ζ ^ n‖ = 1 := by rw [norm_pow, hζ.norm'_eq_one (by omega), one_pow]
    have h0 : ζ ^ n ≠ 0 := norm_ne_zero_iff.1 (h1 ▸ one_ne_zero)
    rw [norm_zpow_sub_one_sq h1, norm_zpow_sub_one_sq h1]
    simp only [g, zpow_add₀ h0, sub_eq_add_neg]
    ring
  have hsum : ∑ n ∈ range p, g c b (ζ ^ n) = ∑ n ∈ range p, g 1 u (ζ ^ n) :=
    sum_congr rfl fun n _ => by
      have e := h (ζ ^ n) (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
      rw [← hg, ← hg, ← mul_pow, ← mul_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, e,
        zpow_one]
  -- count the exponents which are one
  let N : ℤ → ℤ := fun i => if (p : ℤ) ∣ i then 1 else 0
  have hN : ∀ i, ∑ n ∈ range p, (ζ ^ n) ^ i = (p : ℂ) * (N i : ℂ) := fun i => by
    rw [sum_zpow_primitiveRoot hζ]
    simp only [N]
    split_ifs <;> simp
  let S : ℤ → ℤ → ℤ := fun a a' =>
    4 * N (-1) - 2 * N (a - 1) - 2 * N (-a - 1) - 2 * N (a' - 1) - 2 * N (-a' - 1) +
      (N (a + a' - 1) + N (a - a' - 1) + N (-a + a' - 1) + N (-a - a' - 1))
  have hS : ∀ a a', ∑ n ∈ range p, g a a' (ζ ^ n) = (p : ℂ) * (S a a' : ℂ) := fun a a' => by
    simp only [g, S, sum_add_distrib, sum_sub_distrib, ← mul_sum, hN]
    push_cast
    ring
  rw [hS, hS, mul_right_inj' (Nat.cast_ne_zero.2 (by omega)), Int.cast_inj] at hsum
  -- the right-hand side is negative
  have hsmall : ∀ i : ℤ, i ≠ 0 → i.natAbs < p → N i = 0 := fun i h0 hi => if_neg fun hd =>
    h0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hi))
  have hunit : ∀ i : ℤ, IsCoprime (p : ℤ) i → N i = 0 := fun i hi => if_neg fun hd => by
    have := (hi.isUnit_of_dvd' dvd_rfl hd)
    rw [Int.isUnit_iff] at this
    omega
  have h01 : ∀ i, 0 ≤ N i ∧ N i ≤ 1 := fun i => by
    simp only [N]; split_ifs <;> norm_num
  have hboth : ¬((p : ℤ) ∣ u - 2 ∧ (p : ℤ) ∣ u + 2) := fun ⟨h₁, h₂⟩ => by
    obtain ⟨x, y, hxy⟩ := hu
    have h4 : (p : ℤ) ∣ 4 := by simpa using dvd_sub h₂ h₁
    have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) (by exact_mod_cast h4)
    have hp4 : p = 4 := by interval_cases p <;> omega
    subst hp4
    obtain ⟨k, hk⟩ := h₁
    have : (2 : ℤ) ∣ 1 := ⟨x * 2 + y * (2 * k + 1), by linear_combination -hxy + y * hk⟩
    omega
  have hneg : S 1 u < 0 := by
    have e1 : N (1 - 1) = 1 := if_pos (by simp)
    have e2 : N (-1) = 0 := hsmall _ (by norm_num) (by norm_num; omega)
    have e3 : N (-1 - 1) = 0 := hsmall _ (by norm_num) (by norm_num; omega)
    have e4 : N (1 + u - 1) = 0 := hunit _ (by simpa using hu)
    have e5 : N (1 - u - 1) = 0 := hunit _ (by simpa using hu.neg_right)
    have e6 : N (-1 + u - 1) + N (-1 - u - 1) ≤ 1 := by
      simp only [N]
      split_ifs with h₁ h₂ <;> try norm_num
      exact hboth ⟨by rw [show u - 2 = -1 + u - 1 by ring]; exact h₁,
        by rw [show u + 2 = -(-1 - u - 1) by ring]; exact h₂.neg_right⟩
    simp only [S, e1, e2, e3, e4, e5]
    have := h01 (u - 1)
    have := h01 (-u - 1)
    omega
  by_contra hne
  push Not at hne
  obtain ⟨n1, n2, n3, n4⟩ := hne
  have hN0 : ∀ a, ¬a ≡ 1 [ZMOD p] → ¬a ≡ -1 [ZMOD p] → N (a - 1) = 0 ∧ N (-a - 1) = 0 :=
    fun a ha ha' => ⟨if_neg fun hd => ha (Int.modEq_iff_dvd.2 (by simpa using hd.neg_right)),
      if_neg fun hd => ha' (Int.modEq_iff_dvd.2 (by
        rwa [show (-1 : ℤ) - a = -a - 1 by ring]))⟩
  have hpos : 0 ≤ S c b := by
    simp only [S, (hN0 c n1 n2).1, (hN0 c n1 n2).2, (hN0 b n3 n4).1, (hN0 b n3 n4).2]
    have := h01 (-1)
    have := h01 (c + b - 1)
    have := h01 (c - b - 1)
    have := h01 (-c + b - 1)
    have := h01 (-c - b - 1)
    omega
  omega

open LaurentPolynomial Polynomial in
/-- A divisor of `T ^ c - 1` in `ℤ[T;T⁻¹]`, `c` a positive number, that vanishes at all `c`-th
roots of unity is, on the unit circle, of the size of `T ^ c - 1`. -/
theorem exists_eq_T_pow_sub_one {c : ℕ} (hc : 0 < c) {D : ℤ[T;T⁻¹]}
    (hD : D ∣ (LaurentPolynomial.T (c : ℤ) - 1 : ℤ[T;T⁻¹]))
    (hroot : ∀ t : ℂˣ, t ^ c = 1 →
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) t D = 0) :
    ∃ u : (ℤ[T;T⁻¹])ˣ, D = (LaurentPolynomial.T (c : ℤ) - 1 : ℤ[T;T⁻¹]) * u := by
  obtain ⟨k, P, hP⟩ := D.exists_T_pow
  obtain ⟨E, hE⟩ := hD
  have : NeZero c := ⟨hc.ne'⟩
  set q : ℤ[X] := Polynomial.X ^ c - 1
  have hq : q.Monic := by simpa [q] using monic_X_pow_sub_C (1 : ℤ) hc.ne'
  have hevalP : ∀ t : ℂˣ, P.eval₂ (Int.castRingHom ℂ) t =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) t D * (t : ℂ) ^ k := fun t => by
    rw [← LaurentPolynomial.eval₂_toLaurent, hP, map_mul, LaurentPolynomial.eval₂_T]
    simp
  have hdvd : q ∣ P := by
    rw [← Polynomial.map_dvd_map (Int.castRingHom ℂ) Int.cast_injective hq]
    have hqC : q.map (Int.castRingHom ℂ) = Polynomial.X ^ c - 1 := by simp [q]
    rw [hqC, _root_.Polynomial.X_pow_sub_one_eq_prod hc (Complex.isPrimitiveRoot_exp c hc.ne')]
    refine Finset.prod_dvd_of_coprime (fun x _ y _ hxy => ?_) fun x hx => ?_
    · exact Polynomial.pairwise_coprime_X_sub_C Function.injective_id hxy
    · rw [Polynomial.mem_nthRootsFinset hc] at hx
      rw [dvd_iff_isRoot, IsRoot.def, eval_map]
      have hx0 : x ≠ 0 := fun h0 => by simp [h0, hc.ne'] at hx
      have h1 := hevalP (Units.mk0 x hx0)
      rw [hroot _ (Units.ext (by simpa using hx)), zero_mul] at h1
      exact h1
  obtain ⟨G, hG⟩ := hdvd
  have hqT : toLaurent q = LaurentPolynomial.T (c : ℤ) - 1 := by simp [q]
  have hDq : D = (LaurentPolynomial.T (c : ℤ) - 1) *
      (toLaurent G * LaurentPolynomial.T (-(k : ℤ))) := by
    rw [← mul_assoc, ← hqT, ← map_mul, ← hG, hP, mul_assoc, ← T_add, add_neg_cancel,
      LaurentPolynomial.T_zero, mul_one]
  have hne : LaurentPolynomial.T (c : ℤ) - 1 ≠ (0 : ℤ[T;T⁻¹]) := by
    rw [← hqT]
    exact (map_ne_zero_iff _ Polynomial.toLaurent_injective).2 hq.ne_zero
  have hu : IsUnit (toLaurent G * LaurentPolynomial.T (-(k : ℤ))) := by
    refine IsUnit.of_mul_eq_one E (mul_left_cancel₀ hne ?_)
    rw [← mul_assoc, ← hDq, mul_one, ← hE]
  exact ⟨hu.unit, hDq⟩

open LaurentPolynomial Polynomial in
/-- A unit of `ℤ[T;T⁻¹]` has absolute value one on the unit circle. -/
theorem norm_eval₂_eq_one_of_isUnit {D : ℤ[T;T⁻¹]} (hD : IsUnit D) {t : ℂˣ} (ht : ‖(t : ℂ)‖ = 1) :
    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) t D‖ = 1 := by
  obtain ⟨E, hE⟩ := hD.exists_right_inv
  obtain ⟨n, P, hP⟩ := D.exists_T_pow
  obtain ⟨m, R, hR⟩ := E.exists_T_pow
  have hPR : P * R = Polynomial.X ^ (n + m) := Polynomial.toLaurent_injective <| by
    rw [map_mul, hP, hR, Polynomial.toLaurent_X_pow, mul_mul_mul_comm, hE, one_mul, ← T_add,
      Nat.cast_add]
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X _).1 (Dvd.intro R hPR)
  obtain ⟨v, hv⟩ := hi.symm
  obtain ⟨a, ha, hva⟩ := Polynomial.isUnit_iff.1 v.isUnit
  have hnorm : ‖P.eval₂ (Int.castRingHom ℂ) (t : ℂ)‖ = 1 := by
    rw [← hv, ← hva, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, norm_mul,
      norm_pow, ht, one_pow, one_mul]
    rcases Int.isUnit_iff.1 ha with rfl | rfl <;> simp
  rwa [← LaurentPolynomial.eval₂_toLaurent, hP, map_mul, LaurentPolynomial.eval₂_T, norm_mul,
    Units.val_zpow_eq_zpow_val, norm_zpow, ht, one_zpow, mul_one] at hnorm

end Manifold3.LensClassification
