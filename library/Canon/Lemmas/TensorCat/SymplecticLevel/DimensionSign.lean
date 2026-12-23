/-
Signs of conjugates of square roots, and automorphisms of `ℂ` detecting one symplectic
category among several.
-/
import Canon.Lemmas.Algebra.ComplexAutomorphism
import Canon.Lemmas.TensorCat.DimensionSignature
import Canon.Lemmas.TensorCat.SymplecticLevel.SineSign
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Signs separating the dimensions of symplectic categories at equal rank and level

* `TensorCat.SymplecticLevel.sqrtSign`: the sign of `σ √x`.
* `TensorCat.SymplecticLevel.evenPartDim`: the dimension of the even part of the symplectic
  category at rank and level `N`, in terms of the sine determinant.
* `TensorCat.SymplecticLevel.exists_ringEquiv_sign_separating`: for finitely many primes
  `2 N + 1` with `N = 18 m + 3` and one of them, an automorphism of `ℂ` fixing the square roots
  of rational numbers gives the sign `-1` at this one and `1` at the others.
-/

namespace TensorCat.SymplecticLevel

open Real Finset
open scoped Real

/-- The sign of the conjugate of the square root of a real number. -/
noncomputable def sqrtSign (σ : ℂ ≃+* ℂ) (x : ℝ) : SignType :=
  SignType.sign (σ (Real.sqrt x : ℂ)).re

/-- A totally positive real number is totally positive as a complex number. -/
theorem isTotallyPositiveB_ofReal {x : ℝ} (hx : IsTotallyPositiveB x) :
    IsTotallyPositiveB (x : ℂ) := by
  intro z hz
  have h : minpoly ℚ (algebraMap ℝ ℂ x) = minpoly ℚ x :=
    minpoly.algebraMap_eq (algebraMap ℝ ℂ).injective x
  rw [show (x : ℂ) = algebraMap ℝ ℂ x from rfl, h] at hz
  exact hx z hz

/-- A totally positive real number is positive. -/
theorem pos_of_isTotallyPositiveB {x : ℝ} (hx : IsTotallyPositiveB x) : 0 < x := by
  simpa using (re_pos_and_eq_of_isTotallyPositiveB (isTotallyPositiveB_ofReal hx)).1

/-- The sign is multiplicative on non-negative numbers whose roots have real conjugates. -/
theorem sqrtSign_mul (σ : ℂ ≃+* ℂ) {x y : ℝ} (hx : 0 ≤ x)
    (hy : ∃ r : ℝ, σ (Real.sqrt y : ℂ) = r) :
    sqrtSign σ (x * y) = sqrtSign σ x * sqrtSign σ y := by
  obtain ⟨r, hr⟩ := hy
  rw [sqrtSign, sqrtSign, sqrtSign, Real.sqrt_mul hx, Complex.ofReal_mul, map_mul, hr,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, sign_mul]

/-- The root of a totally positive number has a non-zero real conjugate. -/
theorem exists_ringEquiv_sqrt_eq (σ : ℂ ≃+* ℂ) {x : ℝ} (hx : IsTotallyPositiveB x) :
    ∃ r : ℝ, r ≠ 0 ∧ σ (Real.sqrt x : ℂ) = r := by
  simpa using exists_ne_zero_ringEquiv_sqrt_eq (isTotallyPositiveB_ofReal hx) σ

/-- The sign of a totally positive number is not zero. -/
theorem sqrtSign_ne_zero (σ : ℂ ≃+* ℂ) {x : ℝ} (hx : IsTotallyPositiveB x) :
    sqrtSign σ x ≠ 0 := by
  obtain ⟨r, hr0, hr⟩ := exists_ringEquiv_sqrt_eq σ hx
  rw [sqrtSign, hr, Complex.ofReal_re]
  exact sign_ne_zero.2 hr0

/-- The sign of a totally positive number times a positive one with real conjugate root is
multiplicative. -/
theorem sqrtSign_mul' (σ : ℂ ≃+* ℂ) {x y : ℝ} (hx : 0 ≤ x) (hy : IsTotallyPositiveB y) :
    sqrtSign σ (x * y) = sqrtSign σ x * sqrtSign σ y :=
  sqrtSign_mul σ hx ((exists_ringEquiv_sqrt_eq σ hy).imp fun _ h => h.2)

/-- The sign of the square of a totally positive number is `1`. -/
theorem sqrtSign_sq (σ : ℂ ≃+* ℂ) {x : ℝ} (hx : IsTotallyPositiveB x) :
    sqrtSign σ (x ^ 2) = 1 := by
  obtain ⟨r, hr, hrσ⟩ :=
    exists_pos_ringEquiv_eq_of_isTotallyPositiveB (isTotallyPositiveB_ofReal hx) σ
  rw [sqrtSign, Real.sqrt_sq (pos_of_isTotallyPositiveB hx).le, hrσ, Complex.ofReal_re,
    sign_pos hr]

/-- Numbers differing by squares of totally positive numbers have the same sign. -/
theorem sqrtSign_eq_of_mul_sq_eq (σ : ℂ ≃+* ℂ) {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : IsTotallyPositiveB a) (hb : IsTotallyPositiveB b) (h : x * a ^ 2 = y * b ^ 2) :
    sqrtSign σ x = sqrtSign σ y := by
  obtain ⟨p, hp, hpσ⟩ :=
    exists_pos_ringEquiv_eq_of_isTotallyPositiveB (isTotallyPositiveB_ofReal ha) σ
  obtain ⟨q, hq, hqσ⟩ :=
    exists_pos_ringEquiv_eq_of_isTotallyPositiveB (isTotallyPositiveB_ofReal hb) σ
  have h' := congrArg Real.sqrt h
  rw [Real.sqrt_mul hx, Real.sqrt_mul hy, Real.sqrt_sq (pos_of_isTotallyPositiveB ha).le,
    Real.sqrt_sq (pos_of_isTotallyPositiveB hb).le] at h'
  have h'' := congrArg (fun t : ℝ => SignType.sign (σ (t : ℂ)).re) h'
  simp only [Complex.ofReal_mul, map_mul, hpσ, hqσ, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, sign_mul, sign_pos hp, sign_pos hq, mul_one] at h''
  exact h''

/-- An automorphism fixing the root of a positive number gives the sign `1` there. -/
theorem sqrtSign_eq_one_of_fix (σ : ℂ ≃+* ℂ) {x : ℝ} (hx : 0 < x)
    (h : σ (Real.sqrt x : ℂ) = Real.sqrt x) : sqrtSign σ x = 1 := by
  rw [sqrtSign, h, Complex.ofReal_re, sign_pos (Real.sqrt_pos.2 hx)]

/-- The square of an automorphism fixes the square roots of rational numbers. -/
theorem trans_self_sqrt_rat (τ : ℂ ≃+* ℂ) {q : ℚ} (hq : 0 ≤ q) :
    τ.trans τ (Real.sqrt q : ℂ) = Real.sqrt q := by
  have h : τ (Real.sqrt q : ℂ) ^ 2 = (Real.sqrt q : ℂ) ^ 2 := by
    rw [← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by exact_mod_cast hq),
      Complex.ofReal_ratCast]
    exact map_ratCast τ q
  rw [RingEquiv.trans_apply]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · rw [h, h]
  · rw [h, map_neg, h, neg_neg]

/-- An automorphism raising the standard primitive `M`-th root of unity to the power `k` does so
with every `M`-th root of unity. -/
theorem ringEquiv_exp_eq {σ : ℂ ≃+* ℂ} {M k : ℕ}
    (hσ : σ (Complex.exp (2 * π * Complex.I / M)) = Complex.exp (2 * π * Complex.I / M) ^ k)
    (a : ℤ) :
    σ (Complex.exp (2 * π * Complex.I / M * a)) =
      Complex.exp (2 * π * Complex.I / M * ((k : ℤ) * a : ℤ)) := by
  have e : ∀ b : ℤ, Complex.exp (2 * π * Complex.I / M * b) =
      Complex.exp (2 * π * Complex.I / M) ^ b := fun b => by
    rw [← Complex.exp_int_mul, mul_comm]
  rw [e, e, map_zpow₀, hσ, ← zpow_natCast, ← zpow_mul]

/-- Such an automorphism with `k ≡ 1` modulo four multiplies the argument of a sine at `π / l`
by `k`. -/
theorem ringEquiv_sin_eq {σ : ℂ ≃+* ℂ} {M k l : ℕ} (hl : 0 < l) (hM : 0 < M) (h4 : 4 ∣ M)
    (hlM : 2 * l ∣ M) (hk : k % 4 = 1)
    (hσ : σ (Complex.exp (2 * π * Complex.I / M)) = Complex.exp (2 * π * Complex.I / M) ^ k)
    (m : ℤ) : σ (sin (π * m / l) : ℂ) = (sin (π * ((k : ℤ) * m : ℤ) / l) : ℂ) := by
  have hI : σ Complex.I = Complex.I := by
    obtain ⟨d, hd⟩ := h4
    have hd0 : (d : ℂ) ≠ 0 := by
      have : d ≠ 0 := by rintro rfl; omega
      exact_mod_cast this
    have e : Complex.exp (2 * π * Complex.I / M * ((d : ℤ) : ℤ)) = Complex.I := by
      refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
      congr 1
      rw [hd]
      push_cast
      field_simp
      ring
    have hk' := ringEquiv_exp_eq hσ (d : ℤ)
    rw [e] at hk'
    rw [hk']
    obtain ⟨s, hs⟩ : ∃ s, k = 4 * s + 1 := ⟨k / 4, by omega⟩
    refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨s, ?_⟩
    rw [hd, hs]
    push_cast
    field_simp
    ring
  obtain ⟨d, hd⟩ := hlM
  have hd0 : (d : ℂ) ≠ 0 := by
    have : d ≠ 0 := by rintro rfl; omega
    exact_mod_cast this
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have e : ∀ b : ℤ, (sin (π * b / l) : ℂ) =
      (Complex.exp (2 * π * Complex.I / M * (-(d : ℤ) * b : ℤ)) -
        Complex.exp (2 * π * Complex.I / M * ((d : ℤ) * b : ℤ))) * Complex.I / 2 := by
    intro b
    rw [Complex.ofReal_sin, Complex.sin, hd]
    push_cast
    congr 4 <;> · field_simp
  rw [e, e, map_div₀, map_mul, map_sub, hI, ringEquiv_exp_eq hσ, ringEquiv_exp_eq hσ,
    map_ofNat]
  push_cast
  ring_nf

/-- The dimension of the even part of the symplectic category at rank and level `N`. -/
noncomputable def evenPartDim (N : ℕ) : ℝ :=
  ((2 * (N : ℝ) + 1) / 2) ^ N /
    (2 * sineDet (levelAngle N 1) (fun b => ((b : ℕ) : ℝ) + 1) ^ 2)

/-- The dimension of the even part is positive. -/
theorem evenPartDim_pos (N : ℕ) : 0 < evenPartDim N := by
  have := sineDet_succ_ne_zero N
  rw [evenPartDim]
  positivity

/-- The conjugate of the determinant at the exponents `b + 1`. -/
theorem ringEquiv_sineDet {σ : ℂ ≃+* ℂ} {M k N : ℕ} (hM : 0 < M) (h4 : 4 ∣ M)
    (hlM : 2 * (2 * N + 1) ∣ M) (hk : k % 4 = 1)
    (hσ : σ (Complex.exp (2 * π * Complex.I / M)) = Complex.exp (2 * π * Complex.I / M) ^ k)
    {k₀ : ℕ} (hk₀ : k % (2 * (2 * N + 1)) = k₀ % (2 * (2 * N + 1))) :
    σ (sineDet (levelAngle N 1) (fun b => ((b : ℕ) : ℝ) + 1) : ℂ) =
      (sineDet (levelAngle N (k₀ : ℕ)) (fun b => ((b : ℕ) : ℝ) + 1) : ℂ) := by
  rw [sineDet, sineDet, ← Complex.ofRealHom_eq_coe, ← Complex.ofRealHom_eq_coe, RingHom.map_det,
    RingHom.map_det, ← RingEquiv.coe_toRingHom, RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    Complex.ofRealHom_eq_coe, RingEquiv.coe_toRingHom]
  have e : levelAngle N 1 a * (((b : ℕ) : ℝ) + 1) =
      π * (((((a : ℕ) + 1) * ((b : ℕ) + 1) : ℕ) : ℤ) : ℝ) / ((2 * N + 1 : ℕ) : ℝ) := by
    simp only [levelAngle]
    push_cast
    ring
  rw [e, ringEquiv_sin_eq (by omega) hM h4 hlM hk hσ]
  congr 1
  have hdiv : (((2 * (2 * N + 1) : ℕ)) : ℤ) ∣ ((k : ℤ) - k₀) :=
    (Nat.modEq_iff_dvd.1 (hk₀.symm : k₀ ≡ k [MOD 2 * (2 * N + 1)]))
  obtain ⟨s, hs⟩ := hdiv
  have hs' : (k : ℝ) = k₀ + 2 * (2 * N + 1) * s := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hs
    push_cast at this
    linarith
  rw [← Real.sin_add_int_mul_two_pi (levelAngle N (k₀ : ℕ) a * (((b : ℕ) : ℝ) + 1))
    (s * (((a : ℕ) + 1) * ((b : ℕ) + 1) : ℕ))]
  congr 1
  simp only [levelAngle]
  push_cast
  rw [hs']
  field_simp

/-- The sign of the dimension of the even part, from the conjugate of the determinant. -/
theorem sqrtSign_evenPartDim {τ : ℂ ≃+* ℂ} {M k m k₀ : ℕ} (hM : 0 < M) (h4 : 4 ∣ M)
    (hlM : 2 * (2 * (18 * m + 3) + 1) ∣ M) (hk : k % 4 = 1)
    (hσ : (τ.trans τ) (Complex.exp (2 * π * Complex.I / M)) =
      Complex.exp (2 * π * Complex.I / M) ^ k)
    (hk₀ : k % (2 * (2 * (18 * m + 3) + 1)) = k₀ % (2 * (2 * (18 * m + 3) + 1))) :
    sqrtSign (τ.trans τ) (evenPartDim (18 * m + 3)) =
      SignType.sign (sineDet (levelAngle (18 * m + 3) 1) (fun b => ((b : ℕ) : ℝ) + 1) *
        sineDet (levelAngle (18 * m + 3) (k₀ : ℕ)) (fun b => ((b : ℕ) : ℝ) + 1)) := by
  set N := 18 * m + 3 with hN
  set W := sineDet (levelAngle N 1) (fun b => ((b : ℕ) : ℝ) + 1) with hW
  have hW0 : W ≠ 0 := sineDet_succ_ne_zero N
  set q : ℚ := ((2 * (N : ℚ) + 1) / 2) ^ (N - 1) * ((2 * (N : ℚ) + 1) / 4) with hq
  have hqpos : (0 : ℚ) < q := by positivity
  have hr : Real.sqrt (evenPartDim N) = Real.sqrt (q : ℝ) / |W| := by
    have e : evenPartDim N = (q : ℝ) / W ^ 2 := by
      rw [evenPartDim, ← hW, hq]
      obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      rw [hn, Nat.add_sub_cancel, pow_succ]
      push_cast
      field_simp
      ring
    rw [e, Real.sqrt_div (by exact_mod_cast hqpos.le), Real.sqrt_sq_eq_abs]
  have hσW := ringEquiv_sineDet hM h4 hlM hk hσ hk₀
  have hq' := trans_self_sqrt_rat τ hqpos.le
  rw [sqrtSign, hr]
  generalize sineDet (levelAngle N (k₀ : ℕ)) (fun b => ((b : ℕ) : ℝ) + 1) = W' at hσW ⊢
  rcases lt_or_gt_of_ne hW0 with h | h
  · rw [abs_of_neg h, Complex.ofReal_div, map_div₀, hq', Complex.ofReal_neg, map_neg, hσW,
      ← Complex.ofReal_neg, ← Complex.ofReal_div, Complex.ofReal_re, sign_mul, sign_neg h,
      div_eq_mul_inv, sign_mul, sign_pos (Real.sqrt_pos.2 (by exact_mod_cast hqpos))]
    rcases lt_trichotomy W' 0 with h' | h' | h'
    · simp [sign_neg h', sign_pos (neg_pos.2 (inv_lt_zero.2 h'))]
    · simp [h']
    · simp [sign_pos h', sign_neg (neg_lt_zero.2 (inv_pos.2 h'))]
  · rw [abs_of_pos h, Complex.ofReal_div, map_div₀, hq', hσW, ← Complex.ofReal_div,
      Complex.ofReal_re, sign_mul, sign_pos h, div_eq_mul_inv, sign_mul,
      sign_pos (Real.sqrt_pos.2 (by exact_mod_cast hqpos))]
    rcases lt_trichotomy W' 0 with h' | h' | h'
    · simp [sign_neg h', sign_neg (inv_lt_zero.2 h')]
    · simp [h']
    · simp [sign_pos h', sign_pos (inv_pos.2 h')]

/-- For finitely many distinct `m` with `36 m + 7` prime and one of them, the square of some
automorphism of `ℂ` gives the sign `-1` at the dimension of this one and `1` at the others. -/
theorem exists_ringEquiv_sign_separating (S : Finset ℕ) (hS : ∀ m ∈ S, (36 * m + 7).Prime)
    {m₀ : ℕ} (hm₀ : m₀ ∈ S) :
    ∃ τ : ℂ ≃+* ℂ, sqrtSign (τ.trans τ) (evenPartDim (18 * m₀ + 3)) = -1 ∧
      ∀ m ∈ S, m ≠ m₀ → sqrtSign (τ.trans τ) (evenPartDim (18 * m + 3)) = 1 := by
  classical
  set R : ℕ := 8 * ∏ m ∈ S.erase m₀, (36 * m + 7) with hR
  have hl₀ := hS m₀ hm₀
  have hcop : R.Coprime (36 * m₀ + 7) := by
    refine Nat.Coprime.mul_left ?_ (Nat.Coprime.prod_left fun m hm => ?_)
    · exact (Nat.Coprime.pow_left 3 (Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega : (36 * m₀ + 7) % 2 = 1))) :
        Nat.Coprime (2 ^ 3) _)
    · obtain ⟨hne, hmS⟩ := Finset.mem_erase.1 hm
      exact (Nat.coprime_primes (hS m hmS) hl₀).2 fun h => hne (by omega)
  obtain ⟨t, ht1, ht3⟩ := Nat.chineseRemainder hcop 1 3
  set M := R * (36 * m₀ + 7) with hMdef
  have hRpos : 0 < R := by
    have : 0 < ∏ m ∈ S.erase m₀, (36 * m + 7) := Finset.prod_pos fun m _ => by omega
    omega
  have hMpos : 0 < M := by positivity
  have hζ : IsPrimitiveRoot (Complex.exp (2 * π * Complex.I / M)) M :=
    Complex.isPrimitiveRoot_exp M hMpos.ne'
  have htM : t.Coprime M := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, ht1.gcd_eq, Nat.gcd_one_left]
    · refine ((Nat.Prime.coprime_iff_not_dvd hl₀).2 fun h => ?_).symm
      have h3 : 3 % (36 * m₀ + 7) = 0 := by rw [← ht3]; exact Nat.mod_eq_zero_of_dvd h
      rw [Nat.mod_eq_of_lt (by omega)] at h3
      omega
  obtain ⟨τ, hτ⟩ := Complex.exists_ringEquiv_apply_eq_pow hζ hMpos htM
  have hσ : (τ.trans τ) (Complex.exp (2 * π * Complex.I / M)) =
      Complex.exp (2 * π * Complex.I / M) ^ (t * t) := by
    rw [RingEquiv.trans_apply, hτ, map_pow, hτ, ← pow_mul]
  have h8R : 8 ∣ R := dvd_mul_right 8 _
  have h8 : (t * t) % 8 = 1 := by
    have h : t % 8 = 1 % 8 := Nat.ModEq.of_dvd h8R ht1
    rw [Nat.mul_mod, h]
  have h2 : t * t % 2 = 1 := by omega
  have hlift : ∀ {l c : ℕ}, l % 2 = 1 → c % 2 = 1 → t * t % l = c % l →
      t * t % (2 * l) = c % (2 * l) := by
    intro l c hl hc h
    exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.2 (Nat.odd_iff.2 hl))).1
      ⟨(h2.trans hc.symm : t * t % 2 = c % 2), h⟩
  have h4 : 4 ∣ M := Dvd.dvd.mul_right ((by norm_num : (4 : ℕ) ∣ 8).trans h8R) _
  refine ⟨τ, ?_, fun m hm hne => ?_⟩
  · have e : 2 * (18 * m₀ + 3) + 1 = 36 * m₀ + 7 := by ring
    rw [sqrtSign_evenPartDim hMpos h4
      (by rw [e]; exact Nat.mul_dvd_mul ((by norm_num : (2 : ℕ) ∣ 8).trans h8R) dvd_rfl)
      (by omega) hσ (k₀ := 9) (hlift (by omega) (by norm_num) ?_)]
    · refine sign_neg ?_
      rw [mul_comm]
      exact_mod_cast sineDet_nine_mul_neg m₀
    · rw [e, Nat.mul_mod, (ht3 : t % (36 * m₀ + 7) = 3 % (36 * m₀ + 7)), ← Nat.mul_mod]
  · have e : 2 * (18 * m + 3) + 1 = 36 * m + 7 := by ring
    have hmR : 36 * m + 7 ∣ R :=
      (Finset.dvd_prod_of_mem (fun m => 36 * m + 7) (Finset.mem_erase.2 ⟨hne, hm⟩)).trans
        (dvd_mul_left _ 8)
    have h2R : 2 * (36 * m + 7) ∣ R :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega)))
        ((by norm_num : (2 : ℕ) ∣ 8).trans h8R) hmR
    rw [sqrtSign_evenPartDim hMpos h4 (by rw [e]; exact h2R.trans (dvd_mul_right _ _))
      (by omega) hσ (k₀ := 1) (hlift (by omega) (by norm_num) ?_)]
    · rw [Nat.cast_one]
      exact sign_pos (mul_self_pos.2 (sineDet_succ_ne_zero _))
    · rw [e, Nat.mul_mod, (Nat.ModEq.of_dvd hmR ht1 : t % (36 * m + 7) = 1 % (36 * m + 7)),
        ← Nat.mul_mod]

end TensorCat.SymplecticLevel
