/-
The unit and the crossings given by their Koszul matrices do not depend on the choices.
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorIso
import Canon.Lemmas.StatementNotions.OblomkovRozansky.MatrixStabilisation

/-!
# Factorizations with the matrix of the unit or of a crossing

The unit of convolution and the crossings are chosen among the factorizations with a given Koszul
matrix.  Any other factorization with the same matrix is isomorphic to the chosen one up to
homotopy.

## Main results

* `OblomkovRozansky.HasUnitMatrix.nonempty_iso`: the unit.
* `OblomkovRozansky.HasCrossingMatrix.nonempty_iso`: the negative crossings.
* `OblomkovRozansky.nonempty_iso_positiveCrossingFactorization`: the positive crossings.
-/

noncomputable section

open CategoryTheory MatrixFactorization FurtherTheory

namespace OblomkovRozansky

variable {n : ℕ}

/-- **The choice of the unit is harmless.**  Every factorization with the Koszul matrix of the unit
is isomorphic to the chosen one up to homotopy. -/
theorem HasUnitMatrix.nonempty_iso
    {X : MixedFactorization (configurationSpace n 2) (potential n)} (h : HasUnitMatrix X) :
    Nonempty ((homotopyClass n).obj X ≅ (homotopyClass n).obj (unitMatrixFactorization n)) :=
  h.isUnitFactorization.nonempty_iso (isUnitFactorization_unitMatrixFactorization n)

variable {i : Fin (n - 1)}

/-- **The choice of the negative crossing is harmless.**  Every factorization with the Koszul matrix
of the crossing, shifted by `(q t)⁻¹`, is isomorphic to the negative crossing up to homotopy. -/
theorem HasCrossingMatrix.nonempty_iso
    {X : MixedFactorization (configurationSpace n 2) (potential n)} (h : HasCrossingMatrix i X) :
    Nonempty ((homotopyClass n).obj
        ((characterTwist ((scaleCharacter _ n 2 * muCharacter _ n 2).comp (strongProj _ n 2))
          (mul_mem scaleCharacter_mem muCharacter_mem).2.1).obj X) ≅
      (homotopyClass n).obj (negativeCrossingFactorization i)) :=
  h.isNegativeCrossing.nonempty_iso (isNegativeCrossing_negativeCrossingFactorization i)

/-- **The choice of the positive crossing is harmless.**  The positive crossing is the shift by
`(q t)⁻¹` of a chosen factorization `X`, a twist of which has the Koszul matrix of the crossing; any
other such `X` gives an isomorphic crossing, up to homotopy. -/
theorem nonempty_iso_positiveCrossingFactorization
    {X : MixedFactorization (configurationSpace n 2) (potential n)}
    (h : HasCrossingMatrix i ((characterTwist
      ((copyEntry _ 0 (leftStrand i))⁻¹ * copyEntry _ 1 (rightStrand i))
      (mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _))).obj X)) :
    Nonempty ((homotopyClass n).obj
        ((characterTwist ((scaleCharacter _ n 2 * muCharacter _ n 2).comp (strongProj _ n 2))
          (mul_mem scaleCharacter_mem muCharacter_mem).2.1).obj X) ≅
      (homotopyClass n).obj (positiveCrossingFactorization i)) := by
  refine IsPositiveCrossing.nonempty_iso ?_ (isPositiveCrossing_positiveCrossingFactorization i)
  let S := characterTwist ((scaleCharacter _ n 2 * muCharacter _ n 2).comp (strongProj _ n 2))
    (mul_mem scaleCharacter_mem muCharacter_mem).2.1 (F := potential n)
  have e : ((characterTwist ((copyEntry _ 0 (leftStrand i))⁻¹ * copyEntry _ 1 (rightStrand i))
      (mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _))).obj (S.obj X)).twist
        (positiveCharacter i) = S.obj X := by
    refine twist_twist_of_mul_eq_one (S.obj X) (χ := FurtherTheory.twistCharacter _
      (mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _))) (ψ := positiveCharacter i) fun g => ?_
    show copyEntry _ 0 (leftStrand i) g * (copyEntry _ 1 (rightStrand i) g)⁻¹ *
      ((copyEntry _ 0 (leftStrand i) g)⁻¹ * copyEntry _ 1 (rightStrand i) g) = 1
    rw [mul_mul_mul_comm, mul_inv_cancel, inv_mul_cancel, one_mul]
  exact ((congrArg (·.twist (positiveCharacter i)) (characterTwist_comm X _ _)).trans e) ▸
    h.isNegativeCrossing.twist_positiveCharacter

end OblomkovRozansky
