import Canon.Other.Proofs.Skein.QuantumTorus
import Mathlib.Analysis.Complex.Basic

/-!
# The characteristic variety of a left ideal of recursions

At `q = 1` the quantum torus becomes the ring of Laurent polynomials in two commuting variables.
The characteristic variety of a left ideal is the set of common zeros of its image in the torus
`(ℂˣ)²`.

## Main definitions

* `Canon.characteristicVariety`: the characteristic variety of a left ideal of the quantum torus.
-/

noncomputable section

open LaurentPolynomial SkewMonoidAlgebra

namespace Canon

variable {R : Type*} [CommRing R] {q : Rˣ} (χ : R →+* ℂ)

lemma mapRingHom_laurentScale_of_eq_one (hq : χ q = 1) (k : ℤ) (a : R[T;T⁻¹]) :
    AddMonoidAlgebra.mapRingHom ℤ χ (laurentScale (q ^ k) a) =
      AddMonoidAlgebra.mapRingHom ℤ χ a := by
  have h : ∀ j : ℤ, χ ((q ^ j : Rˣ) : R) = 1 := fun j => by
    have hu : Units.map χ.toMonoidHom q = 1 := Units.ext hq
    exact congrArg Units.val ((map_zpow _ q j).trans (by rw [hu, one_zpow]))
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | C_mul_T n r =>
    rw [map_mul (laurentScale _), laurentScale_C, laurentScale_T, ← zpow_mul, ← mul_assoc,
      ← map_mul, ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.mapRingHom_single, map_mul, h, mul_one]

/-- The shift by `k` steps read as the monomial `L ^ k`. -/
def shiftToL : QShift q ℤ →* ℂ[T;T⁻¹][T;T⁻¹] :=
  AddMonoidAlgebra.of ℂ[T;T⁻¹] ℤ

/-- The reduction of the quantum torus along a homomorphism `χ` with `χ q = 1`: the ring of
Laurent polynomials in commuting `L`, the outer variable, and `M`, the inner one, with `χ` applied
to the coefficient of each monomial. -/
def reduceTorus (hq : χ q = 1) : QuantumTorus R q →+* ℂ[T;T⁻¹][T;T⁻¹] :=
  liftNCRingHom (LaurentPolynomial.C.comp (AddMonoidAlgebra.mapRingHom ℤ χ)) shiftToL
    fun {x g} => by
      rw [RingHom.comp_apply, RingHom.comp_apply, QShift.smul_laurent_def,
        mapRingHom_laurentScale_of_eq_one χ hq, mul_comm]

/-- The characteristic variety of a left ideal `I` of the quantum torus with `L M = q M L`, for an
evaluation `χ` at `q = 1`: the points `(l, m)` of `ℂ²` with non-zero coordinates at which the
reduction of every element of `I` vanishes.


-/
def characteristicVariety (hq : χ q = 1) (I : Ideal (QuantumTorus R q)) : Set (ℂ × ℂ) :=
  {x | ∃ l m : ℂˣ, x = ((l : ℂ), (m : ℂ)) ∧
    ∀ P ∈ I, LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id ℂ) m) l
      (reduceTorus χ hq P) = 0}

end Canon
