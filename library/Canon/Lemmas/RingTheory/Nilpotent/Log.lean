/-
The logarithm of a unipotent element of a commutative algebra over the rationals.
-/
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Logarithms of unipotent elements

In a commutative `ℚ`-algebra the exponential is a bijection from nilpotent elements to unipotent
ones. Its inverse turns products into sums and commutes with algebra maps.

## Main definitions

* `IsNilpotent.logUnipotent u`: the nilpotent `a` with `exp a = u`.

## Main results

* `IsNilpotent.exp_injOn`, `IsNilpotent.exists_exp_eq`: bijectivity of the exponential.
* `IsNilpotent.logUnipotent_mul`, `IsNilpotent.map_logUnipotent`: additivity and naturality.
-/

noncomputable section

namespace IsNilpotent

open Finset

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- A second-order expansion of the exponential. -/
theorem exists_exp_eq_one_add {a : A} (ha : IsNilpotent a) :
    ∃ c, exp a = 1 + a + a ^ 2 * c := by
  obtain ⟨n, hn⟩ := ha
  refine ⟨∑ i ∈ range n, ((i + 2).factorial : ℚ)⁻¹ • a ^ i, ?_⟩
  rw [exp_eq_sum (pow_eq_zero_of_le (n.le_add_right 2) hn), sum_range_succ', sum_range_succ',
    mul_sum]
  simp only [mul_smul_comm, ← pow_add, add_comm 2, Nat.factorial_zero, Nat.factorial_one,
    zero_add, pow_zero, pow_one, Nat.cast_one, inv_one, one_smul]
  abel

/-- A nilpotent element with exponential one vanishes. -/
theorem eq_zero_of_exp_eq_one {a : A} (ha : IsNilpotent a) (h : exp a = 1) : a = 0 := by
  obtain ⟨c, hc⟩ := exists_exp_eq_one_add ha
  refine ((Commute.all a c).isNilpotent_mul_right ha).isUnit_add_one.mul_left_eq_zero.1 ?_
  linear_combination h - hc

/-- The exponential is injective on nilpotent elements. -/
theorem exp_injOn : Set.InjOn (exp : A → A) {a | IsNilpotent a} := by
  intro a ha b hb h
  refine sub_eq_zero.1 (eq_zero_of_exp_eq_one (Commute.isNilpotent_sub (Commute.all a b) ha hb) ?_)
  rw [sub_eq_add_neg, exp_add_of_commute (Commute.all a (-b)) ha hb.neg, h,
    exp_mul_exp_neg_self hb]

/-- Every unipotent element is the exponential of a nilpotent one. -/
theorem exists_exp_eq {u : A} (hu : IsNilpotent (u - 1)) :
    ∃ a, IsNilpotent a ∧ exp a = u := by
  obtain ⟨n, hn⟩ := hu
  induction n using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    by_cases h2 : n ≤ 1
    · have h1 : u = 1 := sub_eq_zero.1 (by simpa using pow_eq_zero_of_le h2 hn)
      exact ⟨0, IsNilpotent.zero, by rw [exp_zero, h1]⟩
    · have he : IsNilpotent (u - 1) := ⟨n, hn⟩
      obtain ⟨c, hc⟩ := exists_exp_eq_one_add he.neg
      have key : (u * exp (-(u - 1)) - 1) ^ (n - 1) = 0 := by
        have e : u * exp (-(u - 1)) - 1 = (u - 1) ^ 2 * (u * c - 1) := by
          rw [hc]; ring
        rw [e, mul_pow, ← pow_mul, pow_eq_zero_of_le (by omega) hn, zero_mul]
      obtain ⟨a, ha, hau⟩ := ih (n - 1) (by omega) key
      refine ⟨a + (u - 1), Commute.isNilpotent_add (Commute.all _ _) ha he, ?_⟩
      rw [exp_add_of_commute (Commute.all _ _) ha he, hau, mul_assoc, exp_neg_mul_exp_self he,
        mul_one]

open scoped Classical in
/-- The logarithm of a unipotent element; it is zero at other elements. -/
def logUnipotent (u : A) : A :=
  if h : IsNilpotent (u - 1) then Classical.choose (exists_exp_eq h) else 0

/-- The logarithm is nilpotent. -/
theorem isNilpotent_logUnipotent (u : A) : IsNilpotent (logUnipotent u) := by
  rw [logUnipotent]
  split_ifs with h
  · exact (Classical.choose_spec (exists_exp_eq h)).1
  · exact IsNilpotent.zero

/-- The exponential of the logarithm. -/
theorem exp_logUnipotent {u : A} (hu : IsNilpotent (u - 1)) : exp (logUnipotent u) = u := by
  rw [logUnipotent, dif_pos hu]
  exact (Classical.choose_spec (exists_exp_eq hu)).2

/-- The logarithm of an exponential. -/
theorem logUnipotent_exp {a : A} (ha : IsNilpotent a) : logUnipotent (exp a) = a :=
  exp_injOn (isNilpotent_logUnipotent _) ha (exp_logUnipotent (isNilpotent_exp_sub_one ha))

/-- The logarithm vanishes at one. -/
@[simp]
theorem logUnipotent_one : logUnipotent (1 : A) = 0 := by
  simpa using logUnipotent_exp (IsNilpotent.zero (R := A))

omit [Algebra ℚ A] in
/-- A product of unipotent elements is unipotent. -/
theorem isNilpotent_mul_sub_one {u v : A} (hu : IsNilpotent (u - 1))
    (hv : IsNilpotent (v - 1)) : IsNilpotent (u * v - 1) := by
  rw [show u * v - 1 = (u - 1) * v + (v - 1) by ring]
  exact Commute.isNilpotent_add (Commute.all _ _) ((Commute.all _ _).isNilpotent_mul_right hu) hv

/-- The logarithm turns products into sums. -/
theorem logUnipotent_mul {u v : A} (hu : IsNilpotent (u - 1)) (hv : IsNilpotent (v - 1)) :
    logUnipotent (u * v) = logUnipotent u + logUnipotent v := by
  have ha := isNilpotent_logUnipotent u
  have hb := isNilpotent_logUnipotent v
  refine exp_injOn (isNilpotent_logUnipotent _) (Commute.isNilpotent_add (Commute.all _ _) ha hb) ?_
  rw [exp_logUnipotent (isNilpotent_mul_sub_one hu hv), exp_add_of_commute (Commute.all _ _) ha hb,
    exp_logUnipotent hu, exp_logUnipotent hv]

/-- Ring maps commute with the logarithm. -/
theorem map_logUnipotent {B F : Type*} [CommRing B] [Algebra ℚ B] [FunLike F A B]
    [RingHomClass F A B] (f : F) {u : A} (hu : IsNilpotent (u - 1)) :
    f (logUnipotent u) = logUnipotent (f u) := by
  refine exp_injOn ((isNilpotent_logUnipotent u).map f) (isNilpotent_logUnipotent _) ?_
  rw [← map_exp (isNilpotent_logUnipotent u) f, exp_logUnipotent hu,
    exp_logUnipotent (by simpa using hu.map f)]

/-- To first order the logarithm of `1 + e` is `e`. -/
theorem logUnipotent_one_add_of_sq_eq_zero {e : A} (he : e ^ 2 = 0) :
    logUnipotent (1 + e) = e := by
  obtain ⟨c, hc⟩ := exists_exp_eq_one_add ⟨2, he⟩
  have h : exp e = 1 + e := by rw [hc, he, zero_mul, add_zero]
  simpa [h] using logUnipotent_exp ⟨2, he⟩

end IsNilpotent
