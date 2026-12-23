/-
Evaluation of elements of a fraction field along a ring homomorphism of the base domain.
-/
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Evaluating fractions along a ring homomorphism

Let `A` be a commutative ring with fraction field `K` and let `φ : A →+* k` be a ring homomorphism to a
field, for instance the evaluation of polynomials at a point.  An element `x` of `K` *evaluates
to* `c` along `φ` when `x = P / D` with `φ D ≠ 0` and `c = φ P / φ D`.  The value is unique, and
it is compatible with the field operations wherever it is defined.  This gives a cheap way to
prove that two explicit rational functions are different: evaluate both at a point.

* `FractionEval.EvalsTo φ x c`: the relation.
* `FractionEval.EvalsTo.unique`, `FractionEval.EvalsTo.ne`: uniqueness of the value.
* `FractionEval.evaluable φ`: the subring of `K` of elements that have a value.
* `FractionEval.nonneg φ`: for an ordered field `k`, the subsemiring of elements that have a
  non-negative value.
-/

namespace FractionEval

variable {A K k : Type*} [CommRing A] [Field K] [Algebra A K] [Field k]

/-- `x` evaluates to `c` along `φ`: it is a fraction `P / D` of elements of `A` with `φ D ≠ 0`
and `c = φ P / φ D`. -/
def EvalsTo (φ : A →+* k) (x : K) (c : k) : Prop :=
  ∃ P D : A, φ D ≠ 0 ∧ x * algebraMap A K D = algebraMap A K P ∧ c * φ D = φ P

variable {φ : A →+* k} {x y : K} {c d : k}

/-- An element of the base ring evaluates to its image. -/
theorem evalsTo_algebraMap (φ : A →+* k) (P : A) : EvalsTo φ (algebraMap A K P) (φ P) :=
  ⟨P, 1, by simp, by simp, by simp⟩

/-- Zero evaluates to zero. -/
theorem evalsTo_zero (φ : A →+* k) : EvalsTo φ (0 : K) 0 := by
  simpa using evalsTo_algebraMap (K := K) φ 0

/-- One evaluates to one. -/
theorem evalsTo_one (φ : A →+* k) : EvalsTo φ (1 : K) 1 := by
  simpa using evalsTo_algebraMap (K := K) φ 1

/-- A sum evaluates to the sum of the values. -/
theorem EvalsTo.add (hx : EvalsTo φ x c) (hy : EvalsTo φ y d) : EvalsTo φ (x + y) (c + d) := by
  obtain ⟨P, D, hD, hx, hc⟩ := hx
  obtain ⟨P', D', hD', hy, hd⟩ := hy
  refine ⟨P * D' + P' * D, D * D', by simp [hD, hD'], ?_, ?_⟩
  · simp only [map_add, map_mul]
    linear_combination algebraMap A K D' * hx + algebraMap A K D * hy
  · simp only [map_add, map_mul]
    linear_combination φ D' * hc + φ D * hd

/-- A product evaluates to the product of the values. -/
theorem EvalsTo.mul (hx : EvalsTo φ x c) (hy : EvalsTo φ y d) : EvalsTo φ (x * y) (c * d) := by
  obtain ⟨P, D, hD, hx, hc⟩ := hx
  obtain ⟨P', D', hD', hy, hd⟩ := hy
  refine ⟨P * P', D * D', by simp [hD, hD'], ?_, ?_⟩
  · simp only [map_mul]
    linear_combination algebraMap A K P' * hx + x * algebraMap A K D * hy
  · simp only [map_mul]
    linear_combination φ P' * hc + c * φ D * hd

/-- A negative evaluates to the negative of the value. -/
theorem EvalsTo.neg (hx : EvalsTo φ x c) : EvalsTo φ (-x) (-c) := by
  obtain ⟨P, D, hD, hx, hc⟩ := hx
  refine ⟨-P, D, hD, ?_, ?_⟩
  · simp only [map_neg]
    linear_combination -hx
  · simp only [map_neg]
    linear_combination -hc

/-- A difference evaluates to the difference of the values. -/
theorem EvalsTo.sub (hx : EvalsTo φ x c) (hy : EvalsTo φ y d) : EvalsTo φ (x - y) (c - d) := by
  simpa [sub_eq_add_neg] using hx.add hy.neg

/-- A power evaluates to the power of the value. -/
theorem EvalsTo.pow (hx : EvalsTo φ x c) (n : ℕ) : EvalsTo φ (x ^ n) (c ^ n) := by
  induction n with
  | zero => simpa using evalsTo_one (K := K) φ
  | succ n ih => simpa [pow_succ] using ih.mul hx

/-- An inverse evaluates to the inverse of the value, when the value is not zero. -/
theorem EvalsTo.inv [IsFractionRing A K] (hx : EvalsTo φ x c) (hc0 : c ≠ 0) :
    EvalsTo φ x⁻¹ c⁻¹ := by
  obtain ⟨P, D, hD, hx, hc⟩ := hx
  have hP : φ P ≠ 0 := by
    rw [← hc]
    exact mul_ne_zero hc0 hD
  have hP0 : algebraMap A K P ≠ 0 := by
    intro h
    apply hP
    rw [(IsFractionRing.injective A K) (h.trans (map_zero _).symm), map_zero]
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hP0
    rw [← hx, zero_mul]
  refine ⟨D, P, hP, ?_, ?_⟩
  · rw [← hx, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
  · rw [← hc, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]

/-- A quotient evaluates to the quotient of the values, when the value of the denominator is
not zero. -/
theorem EvalsTo.div [IsFractionRing A K] (hx : EvalsTo φ x c) (hy : EvalsTo φ y d) (hd0 : d ≠ 0) :
    EvalsTo φ (x / y) (c / d) := by
  simpa [div_eq_mul_inv] using hx.mul (hy.inv hd0)

/-- The value of an element along `φ` is unique. -/
theorem EvalsTo.unique [IsFractionRing A K] (hx : EvalsTo φ x c) (hx' : EvalsTo φ x d) :
    c = d := by
  obtain ⟨P, D, hD, hx, hc⟩ := hx
  obtain ⟨P', D', hD', hx', hd⟩ := hx'
  have h1 : algebraMap A K (P * D') = algebraMap A K (P' * D) := by
    simp only [map_mul]
    linear_combination algebraMap A K D * hx' - algebraMap A K D' * hx
  have h2 : φ P * φ D' = φ P' * φ D := by
    rw [← map_mul, ← map_mul, (IsFractionRing.injective A K) h1]
  have h3 : c * (φ D * φ D') = d * (φ D * φ D') := by
    linear_combination h2 + φ D' * hc - φ D * hd
  exact mul_right_cancel₀ (mul_ne_zero hD hD') h3

/-- Two elements with different values are different. -/
theorem EvalsTo.ne [IsFractionRing A K] (hx : EvalsTo φ x c) (hy : EvalsTo φ y d) (h : c ≠ d) :
    x ≠ y := by
  rintro rfl
  exact h (hx.unique hy)

/-- The elements of the fraction field that have a value along `φ` form a subring (the local
ring of the kernel of `φ`, inside `K`). -/
def evaluable (φ : A →+* k) : Subring K where
  carrier := {x | ∃ c, EvalsTo φ x c}
  mul_mem' := fun ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c * d, hc.mul hd⟩
  one_mem' := ⟨1, evalsTo_one φ⟩
  add_mem' := fun ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c + d, hc.add hd⟩
  zero_mem' := ⟨0, evalsTo_zero φ⟩
  neg_mem' := fun ⟨c, hc⟩ => ⟨-c, hc.neg⟩

/-- For an ordered field `k`, the elements of the fraction field with a non-negative value
along `φ` form a subsemiring. -/
def nonneg [LinearOrder k] [IsStrictOrderedRing k] (φ : A →+* k) : Subsemiring K where
  carrier := {x | ∃ c, 0 ≤ c ∧ EvalsTo φ x c}
  mul_mem' := fun ⟨c, hc0, hc⟩ ⟨d, hd0, hd⟩ => ⟨c * d, mul_nonneg hc0 hd0, hc.mul hd⟩
  one_mem' := ⟨1, zero_le_one, evalsTo_one φ⟩
  add_mem' := fun ⟨c, hc0, hc⟩ ⟨d, hd0, hd⟩ => ⟨c + d, add_nonneg hc0 hd0, hc.add hd⟩
  zero_mem' := ⟨0, le_rfl, evalsTo_zero φ⟩

end FractionEval
