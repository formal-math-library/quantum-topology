import Canon.QuantumGroup.TCartanInverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic

/-!
# Multiples of an inverse of the `T`-Cartan matrix

The inverse `c(T) / [l]_T` of the `T`-Cartan matrix is unique as a matrix of fractions.  Replacing
`l` by a multiple `l k` multiplies the numerators by `[l k]_T / [l]_T`, a sum of `k` monomials.

## Main results

* `QuantumGroup.CartanDatum.IsTCartanInverse.numerator_unique`
* `QuantumGroup.CartanDatum.IsTCartanInverse.mul_multiple`
* `LaurentPolynomial.coeffSum_mul_T`
-/

noncomputable section

open LaurentPolynomial Finset

namespace LaurentPolynomial

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The sum of the values of `f` at the exponents, weighted by the coefficients. -/
def coeffSum (f : ℤ → M) (p : LaurentPolynomial ℤ) : M :=
  p.coeff.sum fun r a => (a : ℂ) • f r

/-- It is the sum over the exponents that occur. -/
theorem coeffSum_eq (f : ℤ → M) (p : LaurentPolynomial ℤ) :
    coeffSum f p = ∑ r ∈ p.coeff.support, (p.coeff r : ℂ) • f r :=
  rfl

/-- It is additive. -/
theorem coeffSum_add (f : ℤ → M) (p q : LaurentPolynomial ℤ) :
    coeffSum f (p + q) = coeffSum f p + coeffSum f q := by
  rw [coeffSum, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun r => by simp) fun r a b => by push_cast; exact add_smul _ _ _

/-- It is additive in finitely many summands. -/
theorem coeffSum_sum {ι : Type*} (f : ℤ → M) (s : Finset ι) (p : ι → LaurentPolynomial ℤ) :
    coeffSum f (∑ i ∈ s, p i) = ∑ i ∈ s, coeffSum f (p i) :=
  map_sum (AddMonoidHom.mk' (coeffSum f) (coeffSum_add f)) p s

/-- A monomial factor translates the exponents. -/
theorem coeffSum_mul_T (f : ℤ → M) (p : LaurentPolynomial ℤ) (n : ℤ) :
    coeffSum f (p * T n) = coeffSum (fun r => f (r + n)) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, coeffSum_add, coeffSum_add, hp, hq]
  | C_mul_T m a =>
    rw [mul_assoc, ← T_add, ← single_eq_C_mul_T, ← single_eq_C_mul_T, coeffSum, coeffSum,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

end LaurentPolynomial

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- `T ^ l - T ^ (-l)` is not zero for positive `l`. -/
theorem T_sub_T_neg_ne_zero {l : ℕ} (hl : 0 < l) :
    (T (l : ℤ) - T (-(l : ℤ)) : LaurentPolynomial ℤ) ≠ 0 := fun h => by
  have h' := congrArg (fun p : LaurentPolynomial ℤ => p.coeff l) h
  rw [LaurentPolynomial.T, LaurentPolynomial.T] at h'
  simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.coe_sub,
    Pi.sub_apply, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
    Pi.zero_apply] at h'
  rw [Finsupp.single_eq_of_ne (by omega)] at h'
  norm_num at h' 

/-- For one `l` the numerators of an inverse of the `T`-Cartan matrix are unique. -/
theorem IsTCartanInverse.numerator_unique {l : ℕ} {c c' : I → I → LaurentPolynomial ℤ}
    (h : C.IsTCartanInverse l c) (h' : C.IsTCartanInverse l c') : c = c' := by
  set B : Matrix I I (LaurentPolynomial ℤ) :=
    Matrix.of fun j k => T (C.pairing j k) - T (-C.pairing j k) with hB
  set δ : LaurentPolynomial ℤ := T (l : ℤ) - T (-(l : ℤ)) with hδ
  have key : ∀ d : I → I → LaurentPolynomial ℤ, C.IsTCartanInverse l d →
      Matrix.of d * B = δ • 1 := fun d hd => Matrix.ext fun i k => by
    simp [Matrix.mul_apply, hB, hd.2 i k, Matrix.one_apply, hδ]
  have hdet : B.det ≠ 0 := fun h0 => by
    have e := congrArg Matrix.det (key c h)
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at e
    exact pow_ne_zero _ (T_sub_T_neg_ne_zero h.1) e.symm
  have e : (Matrix.of c - Matrix.of c') * B = 0 := by rw [sub_mul, key c h, key c' h', sub_self]
  have e' := congrArg (· * B.adjugate) e
  simp only [mul_assoc, Matrix.mul_adjugate, zero_mul, Matrix.mul_smul, mul_one] at e'
  have e2 := (smul_eq_zero.1 e').resolve_left hdet
  exact funext fun i => funext fun j => congrFun (congrFun (sub_eq_zero.1 e2) i) j

/-- The quotient of `T ^ (l k) - T ^ (-(l k))` by `T ^ l - T ^ (-l)`. -/
def multipleFactor (l k : ℕ) : LaurentPolynomial ℤ :=
  ∑ i ∈ range k, T ((l : ℤ) * (2 * i + 1 - k))

/-- The defining identity of the quotient. -/
theorem sub_mul_multipleFactor (l k : ℕ) :
    (T (l : ℤ) - T (-(l : ℤ))) * multipleFactor l k =
      T ((l * k : ℕ) : ℤ) - T (-((l * k : ℕ) : ℤ)) := by
  rw [multipleFactor, mul_sum]
  refine (sum_congr rfl fun i _ => ?_).trans
    ((sum_range_sub (fun i : ℕ => (T ((l : ℤ) * (2 * i - k)) : LaurentPolynomial ℤ)) k).trans ?_)
  · rw [sub_mul, ← T_add, ← T_add]
    congr 2 <;> push_cast <;> ring
  · congr 2 <;> push_cast <;> ring

/-- A multiple of `l` gives an inverse again. -/
theorem IsTCartanInverse.mul_multiple {l : ℕ} {c : I → I → LaurentPolynomial ℤ}
    (h : C.IsTCartanInverse l c) {k : ℕ} (hk : 0 < k) :
    C.IsTCartanInverse (l * k) fun i j => c i j * multipleFactor l k := by
  refine ⟨Nat.mul_pos h.1 hk, fun i n => ?_⟩
  calc ∑ j, c i j * multipleFactor l k * (T (C.pairing j n) - T (-C.pairing j n))
      = multipleFactor l k * ∑ j, c i j * (T (C.pairing j n) - T (-C.pairing j n)) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
    _ = _ := by
        rw [h.2 i n]
        split_ifs
        · rw [mul_comm, sub_mul_multipleFactor]
        · rw [mul_zero]

end QuantumGroup.CartanDatum

end
