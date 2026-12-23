/-
The quantum Serre elements of exponents one and two, written out.
-/
import Canon.QuantumGroup.Basic
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# The quantum Serre elements of exponents one and two

For two nodes `i ≠ j` of a Dynkin diagram with `a_ij = -1` the quantum Serre relation has
exponent `1 - a_ij = 2`, and its element is `x² y - (v + v⁻¹) x y x + y x²`: the coefficient of
the middle term is the quantum integer `[2]_v = v + v⁻¹`.  For exponent `1` it is the commutator.
-/

namespace QuantumGroup

/-- The quantum Serre element of exponent `2` is `x² y - (v + v⁻¹) x y x + y x²`. -/
theorem qSerre_exp_two {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (v : Rˣ) (x y : A) :
    qSerre R v 2 x y = x ^ 2 * y - ((v : R) + ((v⁻¹ : Rˣ) : R)) • (x * y * x) + y * x ^ 2 := by
  have h1 : qBinomial v 2 1 = (v : R) + ((v⁻¹ : Rˣ) : R) := by
    rw [qBinomial_one_right]
    exact qInt_two v
  simp only [qSerre, Finset.sum_range_succ, Finset.sum_range_zero, qBinomial_zero_right,
    qBinomial_self, h1]
  simp only [pow_zero, pow_one, mul_one, one_mul, one_smul, zero_add, neg_mul, neg_smul,
    Nat.sub_zero, Nat.sub_self, Nat.reduceSub, even_two, Even.neg_pow, one_pow]
  abel

/-- The quantum Serre element of exponent `1` is the commutator `x y - y x`. -/
theorem qSerre_exp_one {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (v : Rˣ) (x y : A) :
    qSerre R v 1 x y = x * y - y * x := by
  simp [qSerre, Finset.sum_range_succ, sub_eq_add_neg]

end QuantumGroup
