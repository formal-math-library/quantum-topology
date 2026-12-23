import Canon.Other.Proofs.Category.Modular.OrderDvd
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Closure properties of roots of unity of order dividing an algebraic number

Roots of unity whose order divides `a` are closed under products and powers, and an `m`-th
root of one of them has order dividing `m * a`.
-/

namespace Canon

variable {K : Type*} [Field K] [CharZero K]

/-- An algebraic integer divided by two naturals is divided by their least common multiple. -/
theorem isIntegral_div_lcm {a : K} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (ha : IsIntegral ℤ (a / m)) (hb : IsIntegral ℤ (a / n)) :
    IsIntegral ℤ (a / Nat.lcm m n) := by
  have key : a / (Nat.lcm m n : K) = Nat.gcdA m n * (a / n) + Nat.gcdB m n * (a / m) := by
    have hl : (Nat.lcm m n : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.lcm_ne_zero hm hn)
    have hg : (Nat.gcd m n : K) * (Nat.lcm m n : K) = m * n := by
      exact_mod_cast Nat.gcd_mul_lcm m n
    have hb' : (Nat.gcd m n : K) = m * Nat.gcdA m n + n * Nat.gcdB m n := by
      exact_mod_cast congrArg (Int.cast : ℤ → K) (Nat.gcd_eq_gcd_ab m n)
    have hm' : (m : K) ≠ 0 := Nat.cast_ne_zero.2 hm
    have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
    field_simp
    linear_combination -(a * hg) + a * (Nat.lcm m n : K) * hb'
  rw [key]
  exact ((isIntegral_algebraMap (R := ℤ) (x := Nat.gcdA m n)).mul hb).add
    ((isIntegral_algebraMap (R := ℤ) (x := Nat.gcdB m n)).mul ha)

/-- A divisor of a natural dividing an algebraic integer divides it as well. -/
theorem isIntegral_div_of_dvd {a : K} {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n)
    (ha : IsIntegral ℤ (a / n)) : IsIntegral ℤ (a / m) := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨hm, hc⟩ := mul_ne_zero_iff.1 hn
  have hc' : (c : K) ≠ 0 := Nat.cast_ne_zero.2 hc
  rw [show a / (m : K) = a / ((m * c : ℕ) : K) * c by push_cast; field_simp]
  exact ha.mul (isIntegral_natCast c)

namespace HasOrderDvd

variable {ζ η a : K}

/-- If the order of a root of unity divides `a` then `a` is an algebraic integer. -/
theorem isIntegral (h : HasOrderDvd ζ a) : IsIntegral ℤ a := by
  simpa using isIntegral_div_of_dvd h.1.orderOf_pos.ne' (one_dvd _) h.2

/-- If a natural `n` with `ζ ^ n = 1` divides `a` then the order of `ζ` divides `a`. -/
theorem of_pow_eq_one {n : ℕ} (hn : n ≠ 0) (hζ : ζ ^ n = 1) (ha : IsIntegral ℤ (a / n)) :
    HasOrderDvd ζ a :=
  ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, hζ⟩,
    isIntegral_div_of_dvd hn (orderOf_dvd_of_pow_eq_one hζ) ha⟩

/-- The order of `1` divides every algebraic integer. -/
theorem one (ha : IsIntegral ℤ a) : HasOrderDvd (1 : K) a :=
  of_pow_eq_one one_ne_zero (pow_one 1) (by simpa using ha)

/-- If the orders of two roots of unity divide `a`, so does the order of their product. -/
theorem mul (hζ : HasOrderDvd ζ a) (hη : HasOrderDvd η a) : HasOrderDvd (ζ * η) a :=
  of_pow_eq_one (Nat.lcm_ne_zero hζ.1.orderOf_pos.ne' hη.1.orderOf_pos.ne')
    (by rw [mul_pow, orderOf_dvd_iff_pow_eq_one.1 (Nat.dvd_lcm_left _ _),
      orderOf_dvd_iff_pow_eq_one.1 (Nat.dvd_lcm_right _ _), one_mul])
    (isIntegral_div_lcm hζ.1.orderOf_pos.ne' hη.1.orderOf_pos.ne' hζ.2 hη.2)

/-- If the orders of finitely many roots of unity divide an algebraic integer `a`, so does the
order of their product. -/
theorem prod {ι : Type*} (s : Finset ι) {f : ι → K} (ha : IsIntegral ℤ a)
    (h : ∀ i ∈ s, HasOrderDvd (f i) a) : HasOrderDvd (∏ i ∈ s, f i) a :=
  Finset.prod_induction f (HasOrderDvd · a) (fun _ _ => mul) (one ha) h

/-- If the order of a root of unity divides `a`, so does the order of each of its powers. -/
theorem pow (hζ : HasOrderDvd ζ a) (n : ℕ) : HasOrderDvd (ζ ^ n) a :=
  of_pow_eq_one hζ.1.orderOf_pos.ne' (by rw [pow_right_comm, pow_orderOf_eq_one, one_pow]) hζ.2

/-- An `m`-th root of a root of unity of order dividing `a` has order dividing `m * a`. -/
theorem of_pow {m : ℕ} (hm : m ≠ 0) (h : HasOrderDvd (ζ ^ m) a) :
    HasOrderDvd ζ ((m : K) * a) := by
  refine of_pow_eq_one (mul_ne_zero hm h.1.orderOf_pos.ne')
    (by rw [pow_mul, pow_orderOf_eq_one]) ?_
  rw [Nat.cast_mul, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hm)]
  exact h.2

end HasOrderDvd

end Canon
