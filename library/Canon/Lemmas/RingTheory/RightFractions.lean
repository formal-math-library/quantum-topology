import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Right fractions with numerators and denominators in two subalgebras of a division ring

Let `B ≤ A` be subalgebras of a division ring `D`. The right fractions `a * b⁻¹` with `a ∈ A`
and `0 ≠ b ∈ B` form a subalgebra of `D` as soon as

* any two non-zero elements of `B` have a non-zero common right multiple in `B`, and
* `A` is spanned, as a module, by elements `m` that normalise `B`: for every `b ∈ B` there is
  `b' ∈ B` with `b * m = m * b'`.

This is how the square root fraction algebra of Bonahon and Wong sits in the skew field of
fractions of a Chekhov–Fock algebra: `A` is the balanced subalgebra, `B` the subalgebra generated
by the squares of the generators, and the elements `m` are the balanced monomials.

## Main definitions and results

* `RightFractions.IsRightFraction A B x`: `x = a * b⁻¹` with `a ∈ A`, `b ∈ B`, `b ≠ 0`.
* `RightFractions.IsRightFraction.add`, `RightFractions.IsRightFraction.mul`: sums and products
  of right fractions are right fractions.
-/

namespace RightFractions

variable {R D : Type*} [CommSemiring R] [DivisionRing D] [Algebra R D]

/-- The element `x` of a division ring is a right fraction `a * b⁻¹` with numerator in the
subalgebra `A` and non-zero denominator in the subalgebra `B`. -/
def IsRightFraction (A B : Subalgebra R D) (x : D) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, b ≠ 0 ∧ x = a * b⁻¹

variable {A B : Subalgebra R D}

/-- An element of the numerator subalgebra is a right fraction, with denominator `1`. -/
theorem isRightFraction_of_mem {a : D} (ha : a ∈ A) : IsRightFraction A B a :=
  ⟨a, ha, 1, B.one_mem, one_ne_zero, by rw [inv_one, mul_one]⟩

/-- The scalars are right fractions. -/
theorem isRightFraction_algebraMap (r : R) : IsRightFraction A B (algebraMap R D r) :=
  isRightFraction_of_mem (A.algebraMap_mem r)

/-- A scalar multiple of a right fraction is a right fraction. -/
theorem IsRightFraction.smul {x : D} (hx : IsRightFraction A B x) (r : R) :
    IsRightFraction A B (r • x) := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
  exact ⟨r • a, A.smul_mem ha r, b, hb, hb0, by rw [smul_mul_assoc]⟩

/-- A right fraction divided on the right by a non-zero element of the denominator subalgebra is
a right fraction. -/
theorem IsRightFraction.mul_inv {x b' : D} (hx : IsRightFraction A B x) (hb' : b' ∈ B)
    (hb'0 : b' ≠ 0) : IsRightFraction A B (x * b'⁻¹) := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
  exact ⟨a, ha, b' * b, B.mul_mem hb' hb, mul_ne_zero hb'0 hb0, by
    rw [mul_inv_rev, mul_assoc]⟩

section Ore

variable (hBA : B ≤ A)
  (hOre : ∀ b ∈ B, ∀ b' ∈ B, b ≠ 0 → b' ≠ 0 →
    ∃ c ∈ B, ∃ c' ∈ B, c ≠ 0 ∧ c' ≠ 0 ∧ b * c = b' * c')

include hBA hOre

/-- The sum of two right fractions is a right fraction, when `B ≤ A` and non-zero elements of
`B` have non-zero common right multiples in `B`. -/
theorem IsRightFraction.add {x y : D} (hx : IsRightFraction A B x) (hy : IsRightFraction A B y) :
    IsRightFraction A B (x + y) := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
  obtain ⟨a', ha', b', hb', hb'0, rfl⟩ := hy
  obtain ⟨c, hc, c', hc', hc0, hc'0, h⟩ := hOre b hb b' hb' hb0 hb'0
  refine ⟨a * c + a' * c', A.add_mem (A.mul_mem ha (hBA hc)) (A.mul_mem ha' (hBA hc')), b * c,
    B.mul_mem hb hc, mul_ne_zero hb0 hc0, ?_⟩
  have h1 : a * b⁻¹ = a * c * (b * c)⁻¹ := by
    rw [mul_inv_rev, mul_assoc, ← mul_assoc c, mul_inv_cancel₀ hc0, one_mul]
  have h2 : a' * b'⁻¹ = a' * c' * (b * c)⁻¹ := by
    rw [h, mul_inv_rev, mul_assoc, ← mul_assoc c', mul_inv_cancel₀ hc'0, one_mul]
  rw [h1, h2, add_mul]

/-- A right fraction multiplied on the right by an element of the denominator subalgebra is a
right fraction. -/
theorem IsRightFraction.mul_mem_den {x b' : D} (hx : IsRightFraction A B x) (hb' : b' ∈ B) :
    IsRightFraction A B (x * b') := by
  by_cases hb'0 : b' = 0
  · rw [hb'0, mul_zero]
    exact isRightFraction_of_mem A.zero_mem
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
  obtain ⟨c, hc, c', hc', hc0, hc'0, h⟩ := hOre b hb b' hb' hb0 hb'0
  refine ⟨a * c, A.mul_mem ha (hBA hc), c', hc', hc'0, ?_⟩
  have h1 : b⁻¹ * b' = c * c'⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hc'0, mul_assoc, ← h, ← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
  rw [mul_assoc, h1, mul_assoc]

variable {M : Set D} (hMA : M ⊆ A) (hspan : (A : Set D) ⊆ Submodule.span R M)
  (hconj : ∀ m ∈ M, ∀ b ∈ B, b ≠ 0 → ∃ b' ∈ B, b' ≠ 0 ∧ b * m = m * b')

include hMA hconj

omit hBA hOre in
/-- A right fraction multiplied on the right by an element `m` of `A` that normalises `B` is a
right fraction. -/
theorem IsRightFraction.mul_normalizing {x m : D} (hx : IsRightFraction A B x) (hm : m ∈ M) :
    IsRightFraction A B (x * m) := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
  obtain ⟨b', hb', hb'0, h⟩ := hconj m hm b hb hb0
  refine ⟨a * m, A.mul_mem ha (hMA hm), b', hb', hb'0, ?_⟩
  have h1 : b⁻¹ * m = m * b'⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hb'0, mul_assoc, ← h, ← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
  rw [mul_assoc, h1, mul_assoc]

include hspan

/-- A right fraction multiplied on the right by an element of the numerator subalgebra is a
right fraction, when the numerator subalgebra is spanned by elements normalising `B`. -/
theorem IsRightFraction.mul_mem_num {x a' : D} (hx : IsRightFraction A B x) (ha' : a' ∈ A) :
    IsRightFraction A B (x * a') := by
  refine Submodule.span_induction (p := fun y _ => IsRightFraction A B (x * y)) ?_ ?_ ?_ ?_
    (hspan ha')
  · intro m hm
    exact hx.mul_normalizing hMA hconj hm
  · rw [mul_zero]
    exact isRightFraction_of_mem A.zero_mem
  · intro u v _ _ hu hv
    rw [mul_add]
    exact hu.add hBA hOre hv
  · intro r u _ hu
    rw [mul_smul_comm]
    exact hu.smul r

/-- The product of two right fractions is a right fraction, when `B ≤ A`, non-zero elements of
`B` have non-zero common right multiples in `B`, and `A` is spanned by elements normalising
`B`. -/
theorem IsRightFraction.mul {x y : D} (hx : IsRightFraction A B x) (hy : IsRightFraction A B y) :
    IsRightFraction A B (x * y) := by
  obtain ⟨a', ha', b', hb', hb'0, rfl⟩ := hy
  rw [← mul_assoc]
  exact (hx.mul_mem_num hBA hOre hMA hspan hconj ha').mul_inv hb' hb'0

end Ore

end RightFractions
