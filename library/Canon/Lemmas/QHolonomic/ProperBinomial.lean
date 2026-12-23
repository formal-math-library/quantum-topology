import Canon.Lemmas.QHolonomic.ProperSum
import Canon.Lemmas.QuantumGroup.KBinomial

/-!
# The Gaussian binomial coefficient with an integer upper argument is `q`-proper

The Gaussian binomial coefficient `[m choose t]_w = ∏_{j = 0}^{t - 1} [m - j]_w / [j + 1]_w`, for
an integer `m` and a natural number `t`, is the eigenvalue of the binomial element
`[K; c choose t]` of a quantum group on a weight vector
(`QuantumGroup.KBinomial.kBinom_smul_eq`).  This file writes it, as a function of two integer
variables, as a sum of two products of `q`-factorials, inverse `q`-factorials and a sign
(`QHolonomic.zBinom`), one for `m ≥ 0` and one for `m < 0`; hence its composition with two affine
forms is a `q`-proper function (`QHolonomic.isQProper_zBinom_aff`).

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

open Finset

namespace QHolonomic

variable {K : Type*} [Field K]

/-- The bracket `{n} = w ^ n - w ^ (-n)` is odd in `n`. -/
theorem brc_neg (w : Kˣ) (n : ℤ) : brc w (-n) = -brc w n := by
  simp [brc]

/-- The bracket `{n} = w ^ n - w ^ (-n)` is `(w - w⁻¹) [n]_w`. -/
theorem brc_eq_mul_qInt (w : Kˣ) (n : ℤ) :
    brc w n = ((w : K) - (w : K)⁻¹) * QuantumGroup.qInt w n := by
  rw [← Units.val_inv_eq_inv_val, QuantumGroup.sub_inv_mul_qInt, brc]

/-- The `q`-factorial of a natural number is the product of the brackets `{1}, …, {n}`. -/
theorem qFact_natCast_eq_prod (w : Kˣ) (n : ℕ) :
    qFact w (n : ℤ) = ∏ i ∈ Finset.range n, brc w ((i : ℤ) + 1) := by
  simp [qFact]

/-- The `q`-factorial of `N + n`, for `N ≥ 0`, is the `q`-factorial of `N` times the product of
the brackets `{N + 1}, …, {N + n}`. -/
theorem qFact_add_natCast (w : Kˣ) {N : ℤ} (hN : 0 ≤ N) (n : ℕ) :
    qFact w (N + n) = qFact w N * ∏ j ∈ Finset.range n, brc w (N + 1 + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : N + ((n + 1 : ℕ) : ℤ) = N + n + 1 := by push_cast; ring
    rw [e, qFact_succ w (by positivity), ih, Finset.prod_range_succ]
    have e2 : N + 1 + (n : ℤ) = N + n + 1 := by ring
    rw [e2]
    ring

/-- On the non-negative integers the inverse `q`-factorial is the inverse of the
`q`-factorial. -/
theorem qFactInv_of_nonneg (w : Kˣ) {N : ℤ} (h : 0 ≤ N) : qFactInv w N = (qFact w N)⁻¹ := by
  rw [qFactInv, if_pos h]

/-- The Gaussian binomial coefficient `[m choose t]_w` with integer arguments, written with
`q`-factorials: the first summand is its value for `m ≥ 0`, the second one its value
`(-1) ^ t [t - m - 1 choose t]_w` for `m < 0`; it vanishes for `t < 0`. -/
def zBinom (w : Kˣ) (m t : ℤ) : K :=
  qFact w m * qFactInv w t * qFactInv w (m - t) +
    sgn K t * qFact w (t - m - 1) * qFactInv w t * qFactInv w (-m - 1)

/-- The Gaussian binomial coefficient vanishes when its lower argument is negative. -/
theorem zBinom_of_neg (w : Kˣ) (m : ℤ) {t : ℤ} (ht : t < 0) : zBinom w m t = 0 := by
  simp [zBinom, qFactInv_of_neg w ht]

/-- For a natural lower argument `t` the Gaussian binomial coefficient is
`∏_{j = 0}^{t - 1} [m - j] / [j + 1]`, when the base `v ^ e` is not a root of unity. -/
theorem zBinom_natCast (v : Kˣ) (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) {e : ℕ} (he : e ≠ 0) (m : ℤ)
    (t : ℕ) :
    zBinom (v ^ e) m t = ∏ j ∈ Finset.range t,
      (QuantumGroup.qInt (v ^ e) ((j : ℤ) + 1))⁻¹ * QuantumGroup.qInt (v ^ e) (m - j) := by
  set w : Kˣ := v ^ e with hw
  have hd : (w : K) - (w : K)⁻¹ ≠ 0 := by
    have h1 := brc_ne_zero v hv he (n := 1) one_ne_zero
    rw [← hw, brc_eq_mul_qInt] at h1
    exact left_ne_zero_of_mul h1
  have hq : ∀ j : ℕ, QuantumGroup.qInt w ((j : ℤ) + 1) ≠ 0 := by
    intro j
    have h1 := brc_ne_zero v hv he (n := (j : ℤ) + 1) (by positivity)
    rw [← hw, brc_eq_mul_qInt] at h1
    exact right_ne_zero_of_mul h1
  have ht0 : qFact w (t : ℤ) ≠ 0 := qFact_ne_zero v hv he (by positivity)
  -- the product is the falling product of brackets divided by the factorial
  have hprod : ∏ j ∈ Finset.range t,
      (QuantumGroup.qInt w ((j : ℤ) + 1))⁻¹ * QuantumGroup.qInt w (m - j) =
      (∏ j ∈ Finset.range t, brc w (m - j)) * (qFact w (t : ℤ))⁻¹ := by
    rw [qFact_natCast_eq_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [brc_eq_mul_qInt, brc_eq_mul_qInt, mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ hd,
      one_mul, mul_comm]
  rw [hprod, zBinom, qFactInv_of_nonneg w (Int.natCast_nonneg t)]
  rcases lt_or_ge m 0 with hm | hm
  · -- negative upper argument
    obtain ⟨a, ha⟩ : ∃ a : ℕ, m = -((a : ℤ) + 1) := ⟨(-m - 1).toNat, by omega⟩
    have ha0 : qFact w (a : ℤ) ≠ 0 := qFact_ne_zero v hv he (by positivity)
    have e1 : (t : ℤ) - m - 1 = (a : ℤ) + t := by rw [ha]; ring
    have e2 : -m - 1 = (a : ℤ) := by rw [ha]; ring
    have e3 : ∏ j ∈ Finset.range t, brc w (m - j) =
        sgn K (t : ℤ) * ∏ j ∈ Finset.range t, brc w ((a : ℤ) + 1 + j) := by
      have : ∀ j ∈ Finset.range t, brc w (m - j) = -1 * brc w ((a : ℤ) + 1 + j) := by
        intro j _
        rw [neg_one_mul, ← brc_neg]
        congr 1
        rw [ha]
        ring
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range]
      simp [sgn]
    rw [qFact_of_neg w hm, e1, e2, qFact_add_natCast w (Int.natCast_nonneg a), e3,
      qFactInv_of_nonneg w (Int.natCast_nonneg a)]
    field_simp
    ring
  · rcases lt_or_ge m t with hmt | hmt
    · -- the falling product contains the bracket of zero
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      have hn : n < t := by exact_mod_cast hmt
      have e3 : ∏ j ∈ Finset.range t, brc w ((n : ℤ) - j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.2 hn) (by simp [brc_zero])
      rw [e3, qFactInv_of_neg w (by omega : (n : ℤ) - t < 0),
        qFactInv_of_neg w (by omega : -(n : ℤ) - 1 < 0)]
      simp
    · have e1 : m = (m - t) + (t : ℤ) := by ring
      have hmt0 : qFact w (m - t) ≠ 0 := qFact_ne_zero v hv he (by omega)
      have e3 : ∏ j ∈ Finset.range t, brc w (m - j) =
          ∏ j ∈ Finset.range t, brc w (m - t + 1 + j) := by
        rw [← Finset.prod_range_reflect]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.1 hj
        congr 1
        push_cast [Nat.cast_sub (by omega : j ≤ t - 1), Nat.cast_sub (by omega : 1 ≤ t)]
        ring
      rw [qFactInv_of_neg w (by omega : -m - 1 < 0), mul_zero, add_zero, e3]
      conv_lhs => rw [e1, qFact_add_natCast w (by omega : 0 ≤ m - t)]
      have e4 : m - t + (t : ℤ) - t = m - t := by ring
      rw [e4, qFactInv_of_nonneg w (by omega : 0 ≤ m - t)]
      field_simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gaussian binomial coefficient of two affine forms, for the base `v ^ e` with `e ≠ 0`, is
a `q`-proper function, when `v` is not a root of unity. -/
theorem isQProper_zBinom_aff (v : Kˣ) (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) {e : ℕ} (he : e ≠ 0)
    {f g : (ι → ℤ) → ℤ} (hf : IsAff f) (hg : IsAff g) :
    IsQProper v (fun x => zBinom (v ^ e) (f x) (g x)) := by
  have h1 : IsQProper v (fun x : ι → ℤ => qFact (v ^ e) (f x)) :=
    (isQProperOne_qFact v hv e).comp_aff hf
  have h2 : IsQProper v (fun x : ι → ℤ => qFactInv (v ^ e) (g x)) :=
    (isQProperOne_qFactInv v hv he).comp_aff hg
  have h3 : IsQProper v (fun x : ι → ℤ => qFactInv (v ^ e) (f x - g x)) :=
    (isQProperOne_qFactInv v hv he).comp_aff (hf.sub hg)
  have h4 : IsQProper v (fun x : ι → ℤ => sgn K (g x)) :=
    (isQProperOne_sgn v).comp_aff hg
  have h5 : IsQProper v (fun x : ι → ℤ => qFact (v ^ e) (g x - f x - 1)) :=
    (isQProperOne_qFact v hv e).comp_aff ((hg.sub hf).sub (isAff_const 1))
  have h6 : IsQProper v (fun x : ι → ℤ => qFactInv (v ^ e) (-f x - 1)) :=
    (isQProperOne_qFactInv v hv he).comp_aff (hf.neg.sub (isAff_const 1))
  exact ((h1.mul h2).mul h3).add (((h4.mul h5).mul h2).mul h6)

end QHolonomic

end
