import Canon.Supergeometry.Supermanifold

/-!
# The sign rule for homogeneous elements

Homogeneous elements of degrees `p` and `q` of a commutative superalgebra commute up to the sign
`(-1)^(p q)`.
-/

universe u

namespace SuperCommAlgebra

variable (A : SuperCommAlgebra.{u}) {p q : ℕ}

/-- Homogeneous elements commute up to the sign of their degrees. -/
theorem mul_comm_of_parity {x y : A} (hx : A.parity x = (-1 : ℤ) ^ p • x)
    (hy : A.parity y = (-1 : ℤ) ^ q • y) : x * y = (-1 : ℤ) ^ (p * q) • (y * x) := by
  rcases p.even_or_odd with hp | hp
  · rw [hp.neg_one_pow, one_smul] at hx
    rw [(hp.mul_right q).neg_one_pow, one_smul, A.even_comm x y hx]
  · rw [hp.neg_one_pow, neg_one_smul] at hx
    rw [A.odd_comm x y hx, hy, smul_mul_assoc, pow_mul, hp.neg_one_pow]

/-- The sign of exchanging the middle factors of a product of four. -/
theorem mul_mul_mul_comm_of_parity {x₁ x₁' x₂ x₂' : A} (h : A.parity x₁ = (-1 : ℤ) ^ p • x₁)
    (h' : A.parity x₂' = (-1 : ℤ) ^ q • x₂') :
    x₂ * x₂' * (x₁ * x₁') = (-1 : ℤ) ^ (p * q) • (x₂ * x₁ * (x₂' * x₁')) := by
  rw [mul_assoc, ← mul_assoc x₂', A.mul_comm_of_parity h' h, mul_comm q, smul_mul_assoc,
    mul_smul_comm]
  simp only [mul_assoc]

end SuperCommAlgebra
