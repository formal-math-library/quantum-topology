import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.RingTheory.Binomial

/-!
# Lucas' congruence for a prime power

In characteristic `p`, with `q = p ^ r`, the binomial coefficient of `x` and `t` is the product of
those of the remainders and of the quotients by `q`; here `x` may be any integer.

## Main statements

* `Canon.natCast_choose_eq_mul`, `Canon.intCast_choose_eq_mul`: the congruence.
-/

namespace Canon

open Finset

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- Lucas' congruence for natural numbers and a power of `p`. -/
theorem natCast_choose_eq_mul (r n k : ℕ) :
    (n.choose k : R) = ((n % p ^ r).choose (k % p ^ r) * (n / p ^ r).choose (k / p ^ r) : ℕ) := by
  induction r generalizing n k with
  | zero => simp [Nat.mod_one]
  | succ r ih =>
    have step : ∀ a b : ℕ,
        (a.choose b : R) = ((a % p).choose (b % p) * (a / p).choose (b / p) : ℕ) := fun a b =>
      (CharP.natCast_eq_natCast R p).2 Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have e1 : ∀ a : ℕ, a % p ^ (r + 1) / p = a / p % p ^ r := fun a => by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have e2 : ∀ a : ℕ, a % p ^ (r + 1) % p = a % p := fun a =>
      Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero r))
    have e3 : ∀ a : ℕ, a / p / p ^ r = a / p ^ (r + 1) := fun a => by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [step n k, Nat.cast_mul, ih (n / p), Nat.cast_mul, Nat.cast_mul, step (n % p ^ (r + 1)),
      e1, e1, e2, e2, e3, e3, Nat.cast_mul]
    ring

/-- Adding a multiple of a power of `p` above the lower index does not change the coefficient. -/
theorem intCast_choose_add_mul_pow {N t : ℕ} (ht : t < p ^ N) (x : ℤ) (y : ℕ) :
    ((Ring.choose (x + (p ^ N * y : ℕ)) t : ℤ) : R) = (Ring.choose x t : ℤ) := by
  rw [Ring.add_choose_eq t (Commute.all _ _), Int.cast_sum,
    sum_eq_single_of_mem (t, 0) (by simp) fun z hz hne => ?_]
  · simp
  · have hz' := mem_antidiagonal.1 hz
    have h2 : 0 < z.2 := Nat.pos_of_ne_zero fun h => hne (Prod.ext (by omega) h)
    rw [Ring.choose_natCast, Int.cast_mul, Int.cast_natCast,
      natCast_choose_eq_mul R p N (p ^ N * y), Nat.mul_mod_right,
      Nat.mod_eq_of_lt (show z.2 < p ^ N by omega), Nat.choose_eq_zero_of_lt h2]
    simp

/-- Lucas' congruence for an integer upper index. -/
theorem intCast_choose_eq_mul (r : ℕ) (x : ℤ) (t : ℕ) :
    ((Ring.choose x t : ℤ) : R) = ((x % (p ^ r : ℕ)).toNat.choose (t % p ^ r) : R) *
      (Ring.choose (x / (p ^ r : ℕ)) (t / p ^ r) : ℤ) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hq : 0 < p ^ r := pow_pos (by omega) r
  set y := x.natAbs with hy
  have ht : t < p ^ t := Nat.lt_pow_self hp
  have htN : t < p ^ (r + t) :=
    ht.trans_le (Nat.pow_le_pow_right hp.le (Nat.le_add_left t r))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = x + (p ^ (r + t) * y : ℕ) := by
    refine ⟨(x + (p ^ (r + t) * y : ℕ)).toNat, Int.toNat_of_nonneg ?_⟩
    have : y ≤ p ^ (r + t) * y := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    omega
  have hdecomp : (m : ℤ) = x + (p ^ t * y : ℕ) * (p ^ r : ℕ) := by
    rw [hm]; push_cast [pow_add]; ring
  have hmod : ((m % p ^ r : ℕ) : ℤ) = x % (p ^ r : ℕ) := by
    rw [Int.natCast_mod, hdecomp, Int.add_mul_emod_self_right]
  have hdiv : ((m / p ^ r : ℕ) : ℤ) = x / (p ^ r : ℕ) + (p ^ t * y : ℕ) := by
    rw [Int.natCast_div, hdecomp, Int.add_mul_ediv_right _ _ (by exact_mod_cast hq.ne')]
  rw [← intCast_choose_add_mul_pow R p htN x y, ← hm, Ring.choose_natCast, Int.cast_natCast,
    natCast_choose_eq_mul R p r m t, Nat.cast_mul, ← hmod, Int.toNat_natCast,
    ← intCast_choose_add_mul_pow R p ((Nat.div_le_self t _).trans_lt ht) (x / (p ^ r : ℕ)) y,
    ← hdiv, Ring.choose_natCast, Int.cast_natCast]

end Canon
