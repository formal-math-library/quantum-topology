/-
The independence of the moduli of differences of roots of unity.
-/
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Canon.Lemmas.WRT.SO3Star.StarSum

/-!
# The moduli `|ψ x - ψ (-x)|` at a prime level

At a prime `r ≥ 5` the norm from the cyclotomic field of every `ψ x - ψ (-x)`, `x ≠ 0`, is `r`,
and that of `r` is `r ^ (r - 1)`.

## Main results

* `WRT.SO3Star.pow_mul_pow_ne_one`: `(√r / |s x|) ^ p (|s y| / |s x|) ^ q ≠ 1` for `p, q ≥ 1`.
* `WRT.SO3Star.norm_charSine_one_ne_two`: `|s 1| ≠ |s 2|`.
-/

noncomputable section

namespace WRT.SO3Star

variable {r : ℕ} [Fact r.Prime] {v : ℂ} (hv : IsPrimitiveRoot v r) (h5 : 5 ≤ r)

/-- The character of `ZMod r` with the value `v` at `1`. -/
def rootChar : AddChar (ZMod r) ℂ := AddChar.zmodChar r hv.pow_eq_one

theorem rootChar_isPrimitive : (rootChar hv).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root r hv

theorem rootChar_intCast (n : ℤ) : rootChar hv (n : ZMod r) = v ^ n := by
  rw [← zsmul_one (R := ZMod r) n, AddChar.map_zsmul_eq_zpow]
  congr 1
  rw [rootChar, ← Nat.cast_one, AddChar.zmodChar_apply', pow_one]

include h5

theorem two_ne_zero_of_le : (2 : ZMod r) ≠ 0 := fun h => by
  rw [← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff] at h
  have := Nat.le_of_dvd two_pos h
  omega

omit h5 in
/-- The square of the modulus. -/
theorem ofReal_norm_charSine_sq (x : ZMod r) :
    ((‖charSine (rootChar hv) x‖ ^ 2 : ℝ) : ℂ) = -charSine (rootChar hv) x ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, charSine, map_sub, conj_apply, conj_apply,
    neg_neg]
  ring

/-- The difference `ψ x - ψ (-x)` vanishes at `0` alone. -/
theorem charSine_ne_zero {x : ZMod r} (hx : x ≠ 0) : charSine (rootChar hv) x ≠ 0 := by
  intro h
  have h1 : rootChar hv (x + x) = 1 := by
    rw [AddChar.map_add_eq_mul]
    nth_rw 2 [sub_eq_zero.1 h]
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  rw [(rootChar_isPrimitive hv).zmod_char_eq_one_iff r, ← two_mul] at h1
  exact mul_ne_zero (two_ne_zero_of_le h5) hx h1

/-- **Independence**, for squares. -/
theorem natCast_pow_mul_ne {x y : ZMod r} (hx : x ≠ 0) (hy : y ≠ 0) {p : ℕ} (hp : 0 < p) (q : ℕ) :
    (r : ℝ) ^ p * (‖charSine (rootChar hv) y‖ ^ 2) ^ q ≠
      (‖charSine (rootChar hv) x‖ ^ 2) ^ (p + q) := by
  intro h
  have hC : (r : ℂ) ^ p * (-charSine (rootChar hv) y ^ 2) ^ q =
      (-charSine (rootChar hv) x ^ 2) ^ (p + q) := by
    simp only [← ofReal_norm_charSine_sq]
    exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) h
  let K := CyclotomicField r ℚ
  have : IsCyclotomicExtension {r} ℚ K := CyclotomicField.isCyclotomicExtension r ℚ
  let ζ : K := IsCyclotomicExtension.zeta r ℚ K
  have hζ : IsPrimitiveRoot ζ r := IsCyclotomicExtension.zeta_spec r ℚ K
  have hirr := Polynomial.cyclotomic.irreducible_rat (NeZero.pos r)
  let φ : K →ₐ[ℚ] ℂ := (hζ.embeddingsEquivPrimitiveRoots ℂ hirr).symm
    ⟨v, (mem_primitiveRoots (NeZero.pos r)).2 hv⟩
  have hφ : φ ζ = v := by
    have := hζ.embeddingsEquivPrimitiveRoots_apply_coe ℂ hirr φ
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  let s : ZMod r → K := fun z => ζ ^ z.val - (ζ ^ z.val)⁻¹
  have hs : ∀ z, φ (s z) = charSine (rootChar hv) z := fun z => by
    rw [charSine, AddChar.map_neg_eq_inv, rootChar, AddChar.zmodChar_apply]
    simp [s, map_sub, map_inv₀, map_pow, hφ]
  have hK : algebraMap ℚ K (r : ℚ) ^ p * (-s y ^ 2) ^ q = (-s x ^ 2) ^ (p + q) := φ.injective (by
      show φ (algebraMap ℚ K (r : ℚ) ^ p * (-s y ^ 2) ^ q) = φ ((-s x ^ 2) ^ (p + q))
      simp only [map_mul, map_pow, map_neg, hs]
      rw [φ.commutes]
      simpa using hC)
  have hr2 : r ≠ 2 := by omega
  have hN : ∀ z : ZMod r, z ≠ 0 → Algebra.norm ℚ (s z) = (r : ℚ) := fun z hz => by
    have hcop : Nat.Coprime z.val r := by
      rw [Nat.coprime_comm, (Fact.out : r.Prime).coprime_iff_not_dvd]
      exact fun hd => hz <| (ZMod.natCast_zmod_val z).symm.trans
        ((ZMod.natCast_eq_zero_iff _ _).2 hd)
    have hw := hζ.pow_of_coprime _ hcop
    have hw2 : IsPrimitiveRoot (ζ ^ (z.val * 2)) r := by
      rw [pow_mul]
      exact hw.pow_of_coprime 2 (Nat.coprime_two_left.2 ((Fact.out : r.Prime).odd_of_ne_two hr2))
    have e : s z = (ζ ^ z.val)⁻¹ * (ζ ^ (z.val * 2) - 1) := by
      have : ζ ^ z.val ≠ 0 := pow_ne_zero _ (hζ.ne_zero (NeZero.ne r))
      simp only [s, pow_mul, mul_sub, sq, inv_mul_cancel_left₀ this, mul_one]
    rw [e, map_mul, hw2.norm_sub_one_of_prime_ne_two' hirr hr2, hw.inv.norm_eq_one hr2 hirr,
      one_mul]
  have hfin : Module.finrank ℚ K = r - 1 := by
    rw [IsCyclotomicExtension.finrank K hirr, Nat.totient_prime Fact.out]
  have heven : Even (r - 1) := Nat.Odd.sub_odd ((Fact.out : r.Prime).odd_of_ne_two hr2) odd_one
  have hneg : ∀ t : K, Algebra.norm ℚ (-t) = Algebra.norm ℚ t := fun t => by
    rw [show -t = algebraMap ℚ K (-1) * t by rw [map_neg, map_one, neg_one_mul], map_mul, Algebra.norm_algebraMap, hfin,
      heven.neg_one_pow, one_mul]
  have hr' : Algebra.norm ℚ (algebraMap ℚ K (r : ℚ)) = (r : ℚ) ^ (r - 1) := by
    rw [Algebra.norm_algebraMap, hfin]
  have hnorm := congrArg (Algebra.norm ℚ) hK
  simp only [map_mul, map_pow, hneg, hN _ hx, hN _ hy, hr', ← pow_mul, ← pow_add] at hnorm
  have := Nat.pow_right_injective (Fact.out : r.Prime).two_le (by exact_mod_cast hnorm :
    r ^ ((r - 1) * p + 2 * q) = r ^ (2 * (p + q)))
  nlinarith [Nat.mul_le_mul_right p (show 4 ≤ r - 1 by omega)]

/-- **Independence.** -/
theorem pow_mul_pow_ne_one {x y : ZMod r} (hx : x ≠ 0) (hy : y ≠ 0) {p : ℕ} (hp : 0 < p) (q : ℕ) :
    (Real.sqrt r / ‖charSine (rootChar hv) x‖) ^ p *
      (‖charSine (rootChar hv) y‖ / ‖charSine (rootChar hv) x‖) ^ q ≠ 1 := by
  intro h
  have hx0 : ‖charSine (rootChar hv) x‖ ≠ 0 := norm_ne_zero_iff.2 (charSine_ne_zero hv h5 hx)
  refine natCast_pow_mul_ne hv h5 hx hy hp q ?_
  rw [div_pow, div_pow, div_mul_div_comm, div_eq_one_iff_eq (by positivity), ← pow_add] at h
  have := congrArg (· ^ 2) h
  simp only [mul_pow, ← pow_mul] at this ⊢
  rw [← Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) r), ← pow_mul]
  simp only [mul_comm _ 2] at this ⊢
  exact this

/-- The moduli at `1` and `2` differ. -/
theorem norm_charSine_one_ne_two :
    ‖charSine (rootChar hv) 1‖ ≠ ‖charSine (rootChar hv) 2‖ := by
  intro h
  have h' := congrArg (fun t : ℝ => ((t ^ 2 : ℝ) : ℂ)) h
  simp only [ofReal_norm_charSine_sq] at h'
  rw [show (2 : ZMod r) = ((2 : ℤ) : ZMod r) by norm_num,
    show (1 : ZMod r) = ((1 : ℤ) : ZMod r) by norm_num] at h'
  simp only [charSine, ← Int.cast_neg, rootChar_intCast] at h'
  have hv0 := hv.ne_zero (NeZero.ne r)
  have h6 : (v ^ 6 - 1) * (v ^ 2 - 1) = 0 := by
    simp only [zpow_neg, zpow_ofNat] at h'
    field_simp at h'
    linear_combination h'
  have hr : r ≠ 6 := fun e => by
    have := (Fact.out : r.Prime)
    subst e
    exact absurd this (by decide)
  rcases mul_eq_zero.1 h6 with h6 | h6
  · have := Nat.le_of_dvd (by norm_num) (hv.dvd_of_pow_eq_one 6 (sub_eq_zero.1 h6))
    have hd := hv.dvd_of_pow_eq_one 6 (sub_eq_zero.1 h6)
    interval_cases r <;> omega
  · have := Nat.le_of_dvd (by norm_num) (hv.dvd_of_pow_eq_one 2 (sub_eq_zero.1 h6))
    omega

/-- The square root of `r` exceeds every modulus. -/
theorem norm_charSine_lt_sqrt (x : ZMod r) : ‖charSine (rootChar hv) x‖ < Real.sqrt r := by
  refine lt_of_le_of_lt (b := 2) ((norm_sub_le _ _).trans_eq ?_) ?_
  · rw [norm_apply, norm_apply]; norm_num
  refine (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)).2 ?_
  have : (5 : ℝ) ≤ r := by exact_mod_cast h5
  norm_num
  linarith

end WRT.SO3Star
