import Canon.Other.Proofs.Lemmas.Algebra.Chebyshev.Twist
import Canon.Other.Proofs.Lemmas.Algebra.Chebyshev.Vacuum
import Canon.Published3.Skein.ColourEigenvalues
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Twist and circle eigenvalues of the colours

`Canon.ChebyshevTwist.twist` is the official twist eigenvalue. `Canon.ChebyshevVacuum.eigenvalue` is
written with the square `q = A ^ 2` of the variable of the Kauffman bracket: it is the official
circle eigenvalue at any square root `A` of `q`.

## Main results

* `twist_eq`: the twist eigenvalues.
* `exists_circleEigenvalue`: the circle eigenvalues, for every `q`.
-/

noncomputable section

namespace Published3.Links.ColourEigenvalues

/-- **Twist eigenvalues.** The two scalars are equal. -/
theorem twist_eq {R : Type*} [CommRing R] :
    Canon.ChebyshevTwist.twist (R := R) = Published3.Skein.twistEigenvalue := rfl

variable {K : Type*} [Field K]

/-- The circle eigenvalue at `q` is the official one at a square root `A` of `q`, which may lie in a
larger ring. -/
theorem map_eigenvalue {R : Type*} [CommRing R] (f : K →+* R) {q : Kˣ} {A : Rˣ}
    (h : A ^ 2 = Units.map f.toMonoidHom q) (j : ℕ) :
    f (Canon.ChebyshevVacuum.eigenvalue q j) = Published3.Skein.circleEigenvalue A j := by
  have h1 : ((A ^ (2 * (j : ℤ) + 2) : Rˣ) : R) = f q ^ (j + 1) := by
    rw [show 2 * (j : ℤ) + 2 = 2 * ((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_mul, zpow_natCast,
      zpow_ofNat, h]
    rfl
  have h2 : ((A ^ (-2 * (j : ℤ) - 2) : Rˣ) : R) = f (q⁻¹ : Kˣ) ^ (j + 1) := by
    rw [show -2 * (j : ℤ) - 2 = 2 * -((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_mul, zpow_neg,
      zpow_natCast, zpow_ofNat, h, ← inv_pow, ← map_inv]
    rfl
  rw [Canon.ChebyshevVacuum.eigenvalue, Published3.Skein.circleEigenvalue, h1, h2, map_neg, map_add,
    map_pow, map_pow]

/-- **Circle eigenvalues.** Each `q` has a square root `A` in the algebraic closure of the field,
and the circle eigenvalues at `q` are the official ones at `A`. -/
theorem exists_circleEigenvalue (q : Kˣ) : ∃ A : (AlgebraicClosure K)ˣ,
    ((A : AlgebraicClosure K) ^ 2 = algebraMap K _ q) ∧
      ∀ j : ℕ, algebraMap K (AlgebraicClosure K) (Canon.ChebyshevVacuum.eigenvalue q j) =
        Published3.Skein.circleEigenvalue A j := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) q) two_pos
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact q.ne_zero ((map_eq_zero _).1 (hz.symm.trans (zero_pow two_ne_zero)))
  exact ⟨Units.mk0 z hz0, hz, map_eigenvalue _ (Units.ext hz)⟩

end Published3.Links.ColourEigenvalues
