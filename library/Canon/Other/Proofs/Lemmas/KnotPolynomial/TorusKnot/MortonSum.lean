import Canon.Other.Proofs.KnotPolynomial.ColoredJones

/-!
# The sum of Morton's formula for torus knots

Morton's closed formula writes `(A² - A⁻²)` times the coloured Jones polynomial of the torus knot
of type `(p, q)` in colour `n` as a power of `A` times a sum over the `n` weights
`s = n - 1, n - 3, …, 1 - n` of a difference of two powers of `A`.

## Main definitions

* `Canon.TorusKnotJones.mortonSum`

## Main results

* `Canon.TorusKnotJones.mortonSum_comm`, `Canon.TorusKnotJones.mortonSum_neg_right`
-/

noncomputable section

namespace Canon.TorusKnotJones

open LaurentPolynomial Finset

/-- The weight `2 j + 1 - n` of the `j`-th vector of the `n`-dimensional module. -/
def weightAt (n j : ℕ) : ℤ := 2 * (j : ℤ) + 1 - n

/-- Morton's sum for the torus knot of type `(p, q)` in colour `n`, in the bracket variable:
`A^(-pq(n²-1))` times the sum over weights `s` of
`A^(pqs²+2(p+q)s+2) - A^(pqs²+2(q-p)s-2)`. -/
def mortonSum (p q : ℤ) (n : ℕ) : ℤ[T;T⁻¹] :=
  T (-(p * q * ((n : ℤ) ^ 2 - 1))) *
    ∑ j ∈ range n,
      (T (p * q * weightAt n j ^ 2 + 2 * (p + q) * weightAt n j + 2) -
        T (p * q * weightAt n j ^ 2 + 2 * (q - p) * weightAt n j - 2))

/-- The weights run symmetrically about zero. -/
theorem weightAt_reflect {n j : ℕ} (hj : j < n) : weightAt n (n - 1 - j) = -weightAt n j := by
  simp only [weightAt]
  omega

/-- Reversing the direction of the knot leaves Morton's sum unchanged. -/
theorem mortonSum_neg_neg (p q : ℤ) (n : ℕ) : mortonSum (-p) (-q) n = mortonSum p q n := by
  simp only [mortonSum, neg_mul_neg]
  congr 1
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  rw [weightAt_reflect (mem_range.1 hj)]
  ring_nf

/-- For `q = 1` Morton's sum telescopes to that of the unknot. -/
theorem mortonSum_one (p : ℤ) (n : ℕ) :
    mortonSum p 1 n = T (2 * (n : ℤ)) - T (-(2 * (n : ℤ))) := by
  set f : ℕ → ℤ[T;T⁻¹] := fun j =>
    T (p * weightAt n j ^ 2 + 2 * (1 - p) * weightAt n j - 2)
  have h : ∀ j ∈ range n,
      (T (p * 1 * weightAt n j ^ 2 + 2 * (p + 1) * weightAt n j + 2) -
        T (p * 1 * weightAt n j ^ 2 + 2 * (1 - p) * weightAt n j - 2) : ℤ[T;T⁻¹]) =
      f (j + 1) - f j := fun j _ => by
    simp only [f, weightAt]
    push_cast
    congr 2 <;> ring
  rw [mortonSum, sum_congr rfl h, sum_range_sub f, mul_sub]
  simp only [f, weightAt, ← T_add]
  push_cast
  congr 2 <;> ring

/-- Morton's sum is symmetric in the two parameters. -/
theorem mortonSum_comm (p q : ℤ) (n : ℕ) : mortonSum q p n = mortonSum p q n := by
  simp only [mortonSum, mul_comm q p, sum_sub_distrib, add_comm q p]
  congr 2
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  rw [weightAt_reflect (mem_range.1 hj)]
  ring_nf

/-- Changing the sign of one parameter inverts the variable and changes the sign of the sum. -/
theorem mortonSum_neg_right (p q : ℤ) (n : ℕ) :
    mortonSum p (-q) n = -invert (mortonSum p q n) := by
  simp only [mortonSum, map_mul, map_sum, map_sub, invert_T, sum_sub_distrib, ← mul_neg, neg_sub]
  congr 1
  · ring_nf
  congr 1 <;> refine sum_congr rfl fun j _ => ?_ <;> congr 1 <;> ring

end Canon.TorusKnotJones

end
