/-
The specialisation `σ = σ̄ = s`.
-/
import Canon.Lemmas.SkeinStructure.Deformation.Specialisation
import Canon.Lemmas.SkeinStructure.Parameters
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The diagonal of `ℚ(σ, σ̄, v)`

The substitution of `X₀` for `X₀` and `X₁` and of `X₁` for `X₂` takes `ℚ[X₀, X₁, X₂]` to the field
of fractions of `ℚ[X₀, X₁]`.  On the regular elements of `ℚ(σ, σ̄, v)` it gives `σ` and `σ̄` the
value `s` and `v` the value `v`.

## Main definitions

* `SkeinStructure.Deformation.diagonalEval`: the substitution.

## Main results

* `SkeinStructure.Deformation.specializesTo_diagonalEval`: the values of the three parameters.
* `SkeinStructure.Deformation.exists_fraction_of_specializesTo`: a regular element is a fraction
  whose denominator survives the substitution.
-/

noncomputable section

namespace SkeinStructure.Deformation

open MvPolynomial

variable {R L : Type*} [Field R] [Field L]
  [Algebra (MvPolynomial (Fin 2) ℚ) R] [IsFractionRing (MvPolynomial (Fin 2) ℚ) R]
  [Algebra (MvPolynomial (Fin 3) ℚ) L] [IsFractionRing (MvPolynomial (Fin 3) ℚ) L]

variable (R) in
/-- The substitution `σ = σ̄ = s`, with values in `ℚ(s, v)`. -/
def diagonalEval : MvPolynomial (Fin 3) ℚ →+* R :=
  (algebraMap (MvPolynomial (Fin 2) ℚ) R).comp
    (aeval ![X 0, X 0, X 1] : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ).toRingHom

omit [IsFractionRing (MvPolynomial (Fin 2) ℚ) R] in
/-- The values of the substitution. -/
theorem diagonalEval_apply (P : MvPolynomial (Fin 3) ℚ) :
    diagonalEval R P = algebraMap (MvPolynomial (Fin 2) ℚ) R
      (aeval (![X 0, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) ℚ) P) :=
  rfl

variable (s v : Rˣ) (σ σ' w : Lˣ)
  (hs : (s : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 0))
  (hv : (v : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 1))
  (hσ : (σ : L) = algebraMap (MvPolynomial (Fin 3) ℚ) L (X 0))
  (hσ' : (σ' : L) = algebraMap (MvPolynomial (Fin 3) ℚ) L (X 1))
  (hw : (w : L) = algebraMap (MvPolynomial (Fin 3) ℚ) L (X 2))

omit [IsFractionRing (MvPolynomial (Fin 2) ℚ) R] in
include hs hv hσ hσ' hw in
/-- The values of the three parameters. -/
theorem specializesTo_diagonalEval :
    SpecializesTo (diagonalEval R) (σ : L) (s : R) ∧
      SpecializesTo (diagonalEval R) (σ' : L) (s : R) ∧
      SpecializesTo (diagonalEval R) (w : L) (v : R) := by
  rw [hs, hv, hσ, hσ', hw]
  refine ⟨?_, ?_, ?_⟩ <;>
    · refine (congrArg (SpecializesTo (diagonalEval R) _) ?_).mp (specializesTo_algebraMap _)
      simp [diagonalEval_apply]

omit [IsFractionRing (MvPolynomial (Fin 2) ℚ) R] in
/-- A regular element is a quotient of polynomials whose denominator survives the substitution. -/
theorem exists_fraction_of_specializesTo {x : L} {c : R}
    (h : SpecializesTo (diagonalEval R) x c) :
    ∃ P D : MvPolynomial (Fin 3) ℚ,
      aeval (![X 0, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) ℚ) D ≠ 0 ∧
        x * algebraMap _ L D = algebraMap _ L P ∧
        c = algebraMap _ R (aeval (![X 0, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) ℚ) P) /
          algebraMap _ R (aeval (![X 0, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) ℚ) D) := by
  obtain ⟨P, D, hD, hx, hc⟩ := specializesTo_iff.1 h
  exact ⟨P, D, fun e => hD (by rw [diagonalEval_apply, e, map_zero]), hx, hc⟩

end SkeinStructure.Deformation

end
