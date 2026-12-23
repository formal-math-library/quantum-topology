import Canon.Lemmas.Links3.Proofs.QHolonomic.Recurrence
import Canon.Lemmas.Links3.Proofs.QHolonomic.TorusSpecialization
import Canon.Other.Proofs.KnotPolynomial.CharacteristicVariety

/-!
# The quantum torus at `q = 1`

At `q = 1` the generators `L` and `M` of the quantum torus commute, and its elements become Laurent
polynomials.  `Canon.reduceTorus` writes these as Laurent polynomials in `L` whose coefficients are
Laurent polynomials in `M`, and the official `Published3.QHolonomic.classicalTorus`, for `q = t²`,
as elements of the group algebra of the pairs of exponents.

## Main results

* `Published3.Links.ClassicalTorus.curry_classicalTorus`: the two evaluations agree.
-/

noncomputable section

open Published3.QHolonomic QHolonomic

namespace Published3.Links.ClassicalTorus

variable {R : Type*} [CommRing R] (t : Rˣ) (χ : R →+* ℂ)

/-- The value of the reduction on `a(M) L ^ k`. -/
theorem reduceTorus_term {q : Rˣ} (hq : χ q = 1) (a : LaurentPolynomial R) (k : ℤ) :
    Canon.reduceTorus χ hq (Canon.QuantumTorus.term q a k) =
      AddMonoidAlgebra.single k (AddMonoidAlgebra.mapRingHom ℤ χ a) := by
  refine (SkewMonoidAlgebra.liftNC_single ..).trans ?_
  refine (AddMonoidAlgebra.single_mul_single ..).trans ?_
  rw [zero_add, mul_one]
  rfl

/-- The value of the official evaluation on `a(M) L ^ k`. -/
theorem curry_classicalTorus_term (ht : χ t * χ t = 1) (a : LaurentPolynomial R) (k : ℤ) :
    AddMonoidAlgebra.curryRingEquiv (classicalTorus χ t ht
        (Recurrence.torusEquiv t (Canon.QuantumTorus.term (t ^ 2) a k))) =
      AddMonoidAlgebra.single k (AddMonoidAlgebra.mapRingHom ℤ χ a) := by
  have h : Recurrence.torusEquiv t (Canon.QuantumTorus.term (t ^ 2) a k) =
      laurentInM t a * Skein.QuantumTorus.e t Skein.detForm (k, 0) := fromCanonTorus_term t a k
  rw [h]
  clear h
  induction a using LaurentPolynomial.induction_on' with
  | add p p' hp hp' =>
    rw [map_add, add_mul, map_add, map_add, hp, hp', map_add, AddMonoidAlgebra.single_add]
  | C_mul_T n r =>
    rw [laurentInM_C_mul_T, Algebra.smul_def, map_mul (classicalTorus χ t ht),
      map_mul (classicalTorus χ t ht), TorusSpecialization.classicalTorus_algebraMap,
      TorusSpecialization.classicalTorus_e, TorusSpecialization.classicalTorus_e,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.curryRingEquiv_single,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single]
    simp

/-- **The evaluation of the quantum torus at `q = 1`.**  For `q = t²` the two evaluations are equal,
under the isomorphism of the quantum tori and the one that writes a Laurent polynomial in `L` and
`M` as one in `L` whose coefficients are Laurent polynomials in `M`. -/
theorem curry_classicalTorus (hq : χ ((t ^ 2 : Rˣ) : R) = 1) (ht : χ t * χ t = 1)
    (x : Canon.QuantumTorus R (t ^ 2)) :
    AddMonoidAlgebra.curryRingEquiv (classicalTorus χ t ht (Recurrence.torusEquiv t x)) =
      Canon.reduceTorus χ hq x := by
  induction x using SkewMonoidAlgebra.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g a =>
    exact (curry_classicalTorus_term t χ ht a g.exp).trans (reduceTorus_term χ hq a g.exp).symm

end Published3.Links.ClassicalTorus
