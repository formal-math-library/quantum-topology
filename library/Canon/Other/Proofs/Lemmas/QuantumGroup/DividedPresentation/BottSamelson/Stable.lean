import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Graded
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.GroupLaw
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Serre
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Coproduct

/-!
# The divided powers preserve the Bott–Samelson modules

In the second chart of the word `i w` the divided power `e_i ^ (p)` moves the coefficient of
`u ^ (d + p)` to that of `u ^ d`, times a binomial coefficient that vanishes on the new poles. For
another colour `j` the higher Serre relations leave only the moves by at most `-n a_ij` steps,
which raise the pairing enough to make no pole.

## Main results

* `Canon.BottSamelson.dividedE_mem_bottSamelson`: the modules are stable.
-/

noncomputable section

open Finset MvPolynomial

namespace Canon.BottSamelson

variable {I : Type*} (C : GeneralizedCartanMatrix I) [DecidableEq I]
  {R : Type*} [CommRing R] {n : ℕ} (w : Fin n → I) (l : I → ℤ)

omit [DecidableEq I] in
/-- A polynomial is the sum of its coefficients times powers of the first coordinate. -/
lemma sum_X_zero_pow_mul_coeffFirst {P : MvPolynomial (Fin (n + 1)) R} {N : ℕ}
    (hN : (finSuccEquiv R n P).natDegree < N) :
    ∑ a ∈ range N, X 0 ^ a * rename Fin.succ (coeffFirst a P) = P := by
  refine coeffFirst_ext fun b => ?_
  simp only [map_sum, DividedPresentation.coeffFirst_X_zero_pow_mul, sum_ite_eq, mem_range]
  split_ifs with hb
  · rfl
  · rw [coeffFirst_apply, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- The coefficient of `u ^ d` in the second chart, with the signs as scalars. -/
lemma coeff_chart_eq_sum {i : I} {P : MvPolynomial (Fin (n + 1)) R} {N : ℕ}
    (hN : (finSuccEquiv R n P).natDegree < N) (d : ℤ) :
    (chart C w l i P).coeff d = ∑ a ∈ range N, if 0 ≤ d + a then
      (-1 : ℤ) ^ (d + a).toNat • dividedE C w l i (d + a).toNat (coeffFirst a P) else 0 := by
  rw [coeff_chart C w l hN]
  refine sum_congr rfl fun a _ => ?_
  split_ifs <;> simp [zsmul_eq_mul]

/-- The second chart of a single power of the first coordinate. -/
lemma coeff_chart_X_pow_mul (i : I) (r : ℕ) (Q : MvPolynomial (Fin n) R) (d : ℤ) :
    (chart C w l i (X 0 ^ r * rename Fin.succ Q)).coeff d = if 0 ≤ d + r then
      (-1 : ℤ) ^ (d + r).toNat • dividedE C w l i (d + r).toNat Q else 0 := by
  rw [coeff_chart_eq_sum C w l
    (N := (finSuccEquiv R n (X 0 ^ r * rename Fin.succ Q)).natDegree + r + 1) (by omega),
    sum_eq_single r]
  · rw [DividedPresentation.coeffFirst_X_zero_pow_mul, if_pos rfl]
  · intro a _ ha
    rw [DividedPresentation.coeffFirst_X_zero_pow_mul, if_neg ha]
    simp
  · exact fun h => absurd (mem_range.2 (by omega)) h

omit [DecidableEq I] in
/-- An alternating Vandermonde identity. -/
lemma sum_alternating_choose_mul_choose : ∀ (M : ℤ) (N p : ℕ),
    ∑ q ∈ range (p + 1), (-1 : ℤ) ^ q * (N.choose q : ℤ) * Ring.choose (M - q) (p - q) =
      Ring.choose (M - N) p
  | M, N, 0 => by simp
  | M, 0, p + 1 => by
    rw [sum_eq_single 0]
    · simp
    · intro q _ hq
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hq)]
    · simp
  | M, N + 1, p + 1 => by
    have h1 := sum_alternating_choose_mul_choose M N (p + 1)
    have h2 := sum_alternating_choose_mul_choose (M - 1) N p
    rw [sum_range_succ'] at h1 ⊢
    simp only [Nat.choose_succ_succ', Nat.add_sub_add_right]
    have h3 : ∀ q : ℕ, M - ((q + 1 : ℕ) : ℤ) = M - 1 - q := fun q => by push_cast; ring
    simp only [h3] at h1 ⊢
    have h4 : Ring.choose (M - N) (p + 1) =
        Ring.choose (M - 1 - N) p + Ring.choose (M - 1 - N) (p + 1) := by
      rw [show M - (N : ℤ) = M - 1 - N + 1 by ring, Ring.choose_succ_succ]
    simp only [Nat.cast_add, mul_add, add_mul, sum_add_distrib, pow_succ, mul_neg, neg_mul,
      mul_one, sum_neg_distrib, h2] at h1 ⊢
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, Nat.cast_zero,
      sub_zero, one_mul, Nat.add_sub_add_right] at h1 ⊢
    linear_combination h1 + h4

/-- The divided power of the first colour moves the second chart, times a binomial coefficient. -/
lemma coeff_chart_dividedE_self (i : I) (p : ℕ) (P : MvPolynomial (Fin (n + 1)) R)
    (m : Fin n →₀ ℕ) (d : ℤ) :
    coeff m ((chart C w l i (dividedE C (Fin.cons i w : Fin (n + 1) → I) l i p P)).coeff d) =
      Ring.choose (d + p + pairing C w l i m) p • coeff m ((chart C w l i P).coeff (d + p)) := by
  induction P using MvPolynomial.induction_on' with
  | add P P' hP hP' =>
    simp only [map_add, chart, mul_add, HahnSeries.coeff_add, coeff_add, smul_add] at hP hP' ⊢
    rw [hP, hP']
  | monomial m' c =>
    rw [← m'.cons_tail, monomial_cons]
    set r := m' 0
    set Q := monomial m'.tail c with hQ
    set z := pairing C w l i m'.tail with hzdef
    have hz : ∀ k ∈ Q.support, pairing C w l i k = z := fun k hk => by
      rw [Finset.mem_singleton.1 (support_monomial_subset hk)]
    rw [dividedE_cons_self C w l i p r hz, coeff_chart_X_pow_mul, chart, map_sum, mul_sum,
      HahnSeries.coeff_sum, coeff_sum]
    simp only [map_zsmul, mul_smul_comm, HahnSeries.coeff_smul, coeff_smul]
    simp only [show ∀ a, atNeg (↑(pivot (R := R) w i n ^ l i) :
      PowerSeries (MvPolynomial (Fin n) R)) * chartHom C w i a = chart C w l i a from fun _ => rfl,
      coeff_chart_X_pow_mul]
    by_cases hN : 0 ≤ d + p + r
    · obtain ⟨N, hN'⟩ : ∃ N : ℕ, d + p + r = N := ⟨_, (Int.toNat_of_nonneg hN).symm⟩
      rw [if_pos hN, hN', Int.toNat_natCast]
      have hterm : ∀ q ∈ range (p + 1),
          Ring.choose (z - r - q) (p - q) • coeff m (if 0 ≤ d + ((r + (p - q) : ℕ) : ℤ) then
            (-1 : ℤ) ^ (d + ((r + (p - q) : ℕ) : ℤ)).toNat •
              dividedE C w l i (d + ((r + (p - q) : ℕ) : ℤ)).toNat (dividedE C w l i q Q) else 0) =
          ((-1 : ℤ) ^ N * ((-1) ^ q * (N.choose q : ℤ) * Ring.choose (z - r - q) (p - q))) •
            coeff m (dividedE C w l i N Q) := by
        intro q hq
        have hq' := mem_range.1 hq
        by_cases hqN : q ≤ N
        · obtain ⟨k, hk⟩ : ∃ k, N = k + q := ⟨N - q, by omega⟩
          rw [if_pos (by omega), show (d + ((r + (p - q) : ℕ) : ℤ)).toNat = k by omega,
            ← Module.End.mul_apply, dividedE_mul_dividedE, LinearMap.smul_apply, ← hk,
            ← natCast_zsmul, smul_smul, coeff_smul, smul_smul]
          congr 1
          have hs : (-1 : ℤ) ^ k = (-1) ^ N * (-1) ^ q := by
            rw [hk, pow_add, mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
          rw [hs, show N.choose k = N.choose q by rw [hk, Nat.choose_symm_add]]
          ring
        · rw [if_neg (by omega), Nat.choose_eq_zero_of_lt (by omega)]
          simp
      rw [sum_congr rfl hterm, ← sum_smul, ← mul_sum, sum_alternating_choose_mul_choose,
        coeff_smul, smul_smul]
      by_cases hne : coeff m (dividedE C w l i N Q) = 0
      · simp [hne]
      have hQν : IsWeightedHomogeneous (letterWeight w) Q
          (Finsupp.weight (letterWeight w) m'.tail) := isWeightedHomogeneous_monomial _ _ _ rfl
      rw [pairing_of_mem_support_dividedE C w l hQν (mem_support_iff.2 hne), C.a_self,
        ← DividedPresentation.pairing_eq_stringWeight, ← hzdef, mul_comm]
      congr 3
      omega
    · rw [if_neg hN, coeff_zero, smul_zero]
      refine sum_eq_zero fun q hq => ?_
      have := mem_range.1 hq
      rw [if_neg (by omega), coeff_zero, smul_zero]

/-- The polynomials all of whose monomials pair with `i` to at least `b`. -/
def pairingAtLeast (i : I) (b : ℤ) : Submodule R (MvPolynomial (Fin n) R) :=
  restrictSupport R {m | b ≤ pairing C w l i m}

/-- A divided power lowers the pairing by its degree times the Cartan integer. -/
lemma dividedE_mem_pairingAtLeast {i : I} {b : ℤ} (j : I) (q : ℕ) {Q : MvPolynomial (Fin n) R}
    (hQ : Q ∈ pairingAtLeast C w l i b) :
    dividedE C w l j q Q ∈ pairingAtLeast C w l i (b - q * C.a i j) := by
  rw [Q.as_sum, map_sum]
  refine sum_mem fun k hk => (mem_restrictSupport_iff R).2 fun m hm => ?_
  have := (mem_restrictSupport_iff R).1 hQ hk
  simp only [Set.mem_ofPred_eq] at this ⊢
  rw [pairing_of_mem_support_dividedE C w l (isWeightedHomogeneous_monomial _ _ _ rfl) hm,
    ← DividedPresentation.pairing_eq_stringWeight]
  omega

/-- The higher Serre element of degree `k` lowers the pairing by `p a_ij + 2 k`. -/
lemma higherSerre_dividedE_mem_pairingAtLeast {i : I} {b : ℤ} (j : I) (p k : ℕ)
    {Q : MvPolynomial (Fin n) R} (hQ : Q ∈ pairingAtLeast C w l i b) :
    GeneralizedCartanMatrix.higherSerre (fun a q => dividedE (R := R) C w l a q) i j p k Q ∈
      pairingAtLeast C w l i (b - p * C.a i j - 2 * k) := by
  simp only [GeneralizedCartanMatrix.higherSerre, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.End.mul_apply]
  refine sum_mem fun rs hrs => zsmul_mem ?_ _
  have h := dividedE_mem_pairingAtLeast C w l i rs.1
    (dividedE_mem_pairingAtLeast C w l j p (dividedE_mem_pairingAtLeast C w l i rs.2 hQ))
  have hk : (rs.1 : ℤ) + rs.2 = k := by exact_mod_cast HasAntidiagonal.mem_antidiagonal.1 hrs
  rw [C.a_self] at h
  exact restrictSupport_mono R (fun m hm => by simp only [Set.mem_ofPred_eq] at hm ⊢; omega) h

omit [DecidableEq I] in
/-- Passing a divided power of `i` to the right of one of `j` leaves higher Serre elements. -/
lemma mul_eq_sum_higherSerre_mul {A : Type*} [Ring A] {x : I → ℕ → A}
    (hx : C.IsDividedFamily x) (i j : I) (p q : ℕ) :
    x i q * x j p = ∑ kt ∈ antidiagonal q,
      (-1 : ℤ) ^ kt.1 • (GeneralizedCartanMatrix.higherSerre x i j p kt.1 * x i kt.2) := by
  have h : ∀ r t u : ℕ, (-1 : ℤ) ^ (r + t) • ((-1 : ℤ) ^ r • (x i r * x j p * x i t) * x i u) =
      ((-1 : ℤ) ^ t * ((t + u).choose t : ℤ)) • (x i r * x j p * x i (t + u)) := fun r t u => by
    rw [smul_mul_assoc, smul_smul, mul_assoc (x i r * x j p), hx.mul, mul_smul_comm,
      ← natCast_zsmul, smul_smul]
    congr 1
    rw [pow_add, mul_right_comm _ _ ((-1 : ℤ) ^ r), ← mul_pow, neg_one_mul, neg_neg, one_pow,
      one_mul]
  symm
  calc _ = ∑ kt ∈ antidiagonal q, ∑ rs ∈ antidiagonal kt.1,
        ((-1 : ℤ) ^ rs.2 * ((rs.2 + kt.2).choose rs.2 : ℤ)) •
          (x i rs.1 * x j p * x i (rs.2 + kt.2)) := by
        refine sum_congr rfl fun kt _ => ?_
        rw [GeneralizedCartanMatrix.higherSerre, sum_mul, smul_sum]
        refine sum_congr rfl fun rs hrs => ?_
        rw [← h, HasAntidiagonal.mem_antidiagonal.1 hrs]
    _ = ∑ rk ∈ antidiagonal q, ∑ tu ∈ antidiagonal rk.2,
        ((-1 : ℤ) ^ tu.1 * ((tu.1 + tu.2).choose tu.1 : ℤ)) •
          (x i rk.1 * x j p * x i (tu.1 + tu.2)) := by
        rw [sum_sigma', sum_sigma']
        refine sum_nbij' (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
          (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩) ?_ ?_ ?_ ?_ ?_ <;>
          rintro ⟨⟨a, b⟩, ⟨c, e⟩⟩ hab <;>
          simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at hab <;>
          simp [mem_sigma, HasAntidiagonal.mem_antidiagonal] <;> grind
    _ = ∑ rk ∈ antidiagonal q,
        (if rk.2 = 0 then (1 : ℤ) else 0) • (x i rk.1 * x j p * x i rk.2) := by
        refine sum_congr rfl fun rk _ => ?_
        rw [← Int.alternating_sum_range_choose, sum_smul,
          ← Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a _ => ((-1 : ℤ) ^ a * (rk.2.choose a : ℤ)) • (x i rk.1 * x j p * x i rk.2))]
        exact sum_congr rfl fun tu htu => by rw [HasAntidiagonal.mem_antidiagonal.1 htu]
    _ = x i q * x j p := by
        rw [sum_eq_single (q, 0)]
        · simp [hx.zero]
        · rintro ⟨a, b⟩ hab hne
          have := HasAntidiagonal.mem_antidiagonal.1 hab
          rw [if_neg (by rintro rfl; simp_all), zero_smul]
        · simp

/-- The coefficients of the first coordinate under a divided power of another colour. -/
lemma coeffFirst_dividedE_of_ne {i j : I} (h : i ≠ j) (p a : ℕ)
    (P : MvPolynomial (Fin (n + 1)) R) :
    coeffFirst a (dividedE C (Fin.cons i w : Fin (n + 1) → I) l j p P) =
      dividedE C w l j p (coeffFirst a P) := by
  induction P using MvPolynomial.induction_on' with
  | add P P' hP hP' => simp only [map_add, hP, hP']
  | monomial m c =>
    rw [← m.cons_tail, monomial_cons, dividedE_cons_of_ne C w l i h,
      DividedPresentation.coeffFirst_X_zero_pow_mul,
      DividedPresentation.coeffFirst_X_zero_pow_mul]
    split_ifs <;> simp

/-- The second chart under a divided power of another colour: higher Serre elements of bounded
degree applied to the coefficients of lower degree. -/
lemma coeff_chart_dividedE_of_ne {i j : I} (h : i ≠ j)
    (hx : C.IsDividedFamily fun a q => dividedE (R := R) C w l a q) (p : ℕ) {K : ℕ}
    (hK : (p : ℤ) * -C.a i j ≤ K) (P : MvPolynomial (Fin (n + 1)) R) (d : ℤ) :
    (chart C w l i (dividedE C (Fin.cons i w : Fin (n + 1) → I) l j p P)).coeff d =
      ∑ k ∈ range (K + 1), GeneralizedCartanMatrix.higherSerre
        (fun a q => dividedE (R := R) C w l a q) i j p k ((chart C w l i P).coeff (d - k)) := by
  set P' := dividedE C (Fin.cons i w : Fin (n + 1) → I) l j p P with hP'
  set N := (finSuccEquiv R n P).natDegree + (finSuccEquiv R n P').natDegree + 1
  set H := GeneralizedCartanMatrix.higherSerre (fun a q => dividedE (R := R) C w l a q) i j p
  simp only [coeff_chart_eq_sum C w l (N := N) (P := P) (by omega), map_sum]
  rw [coeff_chart_eq_sum C w l (N := N) (by omega), sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [hP', coeffFirst_dividedE_of_ne C w l h]
  set Q := coeffFirst a P
  by_cases hq : 0 ≤ d + a
  · obtain ⟨q, hq'⟩ : ∃ q : ℕ, d + a = q := ⟨_, (Int.toNat_of_nonneg hq).symm⟩
    rw [if_pos hq, hq', Int.toNat_natCast, ← Module.End.mul_apply,
      mul_eq_sum_higherSerre_mul C hx i j p q, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      LinearMap.sum_apply, smul_sum]
    simp only [LinearMap.smul_apply, Module.End.mul_apply]
    rw [← sum_subset (s₁ := range (min q K + 1)) (s₂ := range (q + 1)),
      ← sum_subset (s₁ := range (min q K + 1)) (s₂ := range (K + 1))]
    · refine sum_congr rfl fun k hk => ?_
      have := mem_range.1 hk
      rw [if_pos (by omega), show (d - k + a).toNat = q - k by omega, map_zsmul, smul_smul]
      congr 1
      conv_lhs => rw [show q = q - k + k by omega]
      rw [pow_add, mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
    · exact fun k hk => by have := mem_range.1 hk; exact mem_range.2 (by omega)
    · intro k hk hk'
      rw [mem_range] at hk hk'
      rw [if_neg (by omega), map_zero]
    · exact fun k hk => by have := mem_range.1 hk; exact mem_range.2 (by omega)
    · intro k hk hk'
      rw [mem_range] at hk hk'
      rw [hx.higherSerre_eq_zero h (show (p : ℤ) * -C.a i j < k by omega)]
      simp
  · rw [if_neg hq]
    refine (sum_eq_zero fun k _ => ?_).symm
    rw [if_neg (by omega), map_zero]

/-- A polynomial regular in the second chart stays so under a divided power of another colour. -/
lemma cech_dividedE_of_ne {i j : I} (h : i ≠ j)
    (hx : C.IsDividedFamily fun a q => dividedE (R := R) C w l a q) (p : ℕ)
    {P : MvPolynomial (Fin (n + 1)) R} (hP : cech C w l i P = 0) :
    cech C w l i (dividedE C (Fin.cons i w : Fin (n + 1) → I) l j p P) = 0 := by
  rw [cech_eq_zero_iff] at hP ⊢
  intro m d hd
  have ha : 0 ≤ (p : ℤ) * -C.a i j :=
    mul_nonneg (Int.natCast_nonneg p) (neg_nonneg.2 (C.a_nonpos h))
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (p : ℤ) * -C.a i j = K := ⟨_, (Int.toNat_of_nonneg ha).symm⟩
  rw [coeff_chart_dividedE_of_ne C w l h hx p hK.le, coeff_sum]
  refine sum_eq_zero fun k hk => ?_
  have hQ : (chart C w l i P).coeff (d - k) ∈ pairingAtLeast C w l i (k - d) :=
    (mem_restrictSupport_iff R).2 fun m' hm' => by
      simp only [Set.mem_ofPred_eq]
      by_contra hlt
      exact mem_support_iff.1 hm' (hP m' (d - k) (by omega))
  by_contra hne
  have hle : (k : ℤ) - d - p * C.a i j - 2 * k ≤ pairing C w l i m :=
    (mem_restrictSupport_iff R).1 (higherSerre_dividedE_mem_pairingAtLeast C w l j p k hQ)
      (mem_support_iff.2 hne)
  have := mem_range.1 hk
  rw [mul_neg] at hK
  omega

/-- A polynomial regular in the second chart stays so under a divided power of the first colour. -/
lemma cech_dividedE_self (i : I) (p : ℕ) {P : MvPolynomial (Fin (n + 1)) R}
    (hP : cech C w l i P = 0) :
    cech C w l i (dividedE C (Fin.cons i w : Fin (n + 1) → I) l i p P) = 0 := by
  rw [cech_eq_zero_iff] at hP ⊢
  intro m d hd
  rw [coeff_chart_dividedE_self]
  by_cases h : d + p + pairing C w l i m < 0
  · rw [hP m (d + p) (by omega), smul_zero]
  · obtain ⟨T, hT⟩ : ∃ T : ℕ, d + p + pairing C w l i m = T :=
      ⟨_, (Int.toNat_of_nonneg (not_lt.1 h)).symm⟩
    rw [hT, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]

omit [DecidableEq I] in
/-- A polynomial is a finite sum of its weight components. -/
lemma exists_sum_weightedHomogeneousComponent (Q : MvPolynomial (Fin n) R) :
    ∃ S : Finset (I →₀ ℕ), ∑ ν ∈ S, weightedHomogeneousComponent (letterWeight w) ν Q = Q := by
  classical
  refine ⟨Q.support.image (Finsupp.weight (letterWeight w)), MvPolynomial.ext _ _ fun m => ?_⟩
  simp only [coeff_sum, coeff_weightedHomogeneousComponent, sum_ite_eq, mem_image]
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.1 fun hm => h ⟨m, hm, rfl⟩).symm

/-- The Bott–Samelson modules are stable under the divided powers. -/
theorem dividedE_mem_bottSamelson :
    ∀ {n : ℕ} (w : Fin n → I) {P : MvPolynomial (Fin n) R}, P ∈ bottSamelson C l w →
      ∀ (j : I) (p : ℕ), dividedE C w l j p P ∈ bottSamelson C l w
  | 0, _, _, _, _, _ => by simp
  | n + 1, w, P, hP, j, p => by
    obtain ⟨i, u, rfl⟩ : ∃ i u, Fin.cons i u = w := ⟨_, _, Fin.cons_self_tail w⟩
    rw [mem_bottSamelson_cons] at hP ⊢
    have ih : ∀ {Q}, Q ∈ bottSamelson C l u → ∀ j p, dividedE C u l j p Q ∈ bottSamelson C l u :=
      fun hQ => dividedE_mem_bottSamelson u hQ
    by_cases h : i = j
    · subst h
      refine ⟨fun a => ?_, cech_dividedE_self C u l i p hP.2⟩
      rw [← sum_X_zero_pow_mul_coeffFirst (Nat.lt_succ_self (finSuccEquiv R n P).natDegree),
        map_sum, map_sum]
      refine sum_mem fun r _ => ?_
      obtain ⟨S, hS'⟩ := exists_sum_weightedHomogeneousComponent u (coeffFirst r P)
      rw [← hS', map_sum, mul_sum, map_sum, map_sum]
      refine sum_mem fun ν _ => ?_
      have hQ := weightedHomogeneousComponent_mem_bottSamelson C l u (hP.1 r) ν
      rw [dividedE_cons_self C u l i p r (z := DividedPresentation.stringWeight C l i ν)
        fun m hm => by rw [DividedPresentation.pairing_eq_stringWeight,
          weightedHomogeneousComponent_isWeightedHomogeneous ν _ (mem_support_iff.1 hm)], map_sum]
      refine sum_mem fun q _ => ?_
      rw [map_zsmul, DividedPresentation.coeffFirst_X_zero_pow_mul]
      refine zsmul_mem ?_ _
      split_ifs
      · exact ih hQ i q
      · exact zero_mem _
    · refine ⟨fun a => ?_, cech_dividedE_of_ne C u l h (isDividedFamily_dividedE C l u) p hP.2⟩
      rw [coeffFirst_dividedE_of_ne C u l h]
      exact ih (hP.1 a) j p

end Canon.BottSamelson

end
