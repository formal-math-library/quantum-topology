/-
Without interaction the boundary operator is of first order and squares to zero.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphStates
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorSquare
import Canon.Lemmas.FieldTheory.BVBFV.ClosureDerivation
import Canon.Lemmas.FieldTheoryResults.BVBFV.FreeTheory

/-!
# The boundary operator of abelian BF theory

For an interaction without monomials, abelian BF theory, the boundary operator `Ω` of a space of
residual fields is a constant times the derivation by the de Rham differential of the boundary
fields: it is linear, obeys the graded Leibniz rule and squares to zero.

## Main results

* `QuantisationTheory.BVBFV.OmegaFirstOrder.omega_eq_derivation`: `Ω` is a multiple of a derivation.
* `QuantisationTheory.BVBFV.OmegaFirstOrder.omega_mul`: the Leibniz rule.
* `QuantisationTheory.BVBFV.OmegaFirstOrder.omega_omega`: `Ω ∘ Ω = 0`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.OmegaFirstOrder

variable {n : ℕ} {ι : Type} [Fintype ι] {P : PolarisedManifold n}
  (V : Interaction n P.M ι) [IsEmpty V.Monomial] (W : ResidualSpace P)

/-- The linear field of the differential of the boundary fields of `P`. -/
def differentialField :
    GradedMap (compositeSpace n P.N ι Empty P.aPart Empty.elim)
      (compositeSpace n P.N ι Empty P.aPart Empty.elim) (-1) :=
  boundaryMap (ι := ι) (W.gaugeData.boundaryData W.propagator) P.isClopen_aPart

/-- **Without interaction `Ω` is `(-1)^d i ħ` times the derivation by the differential.** -/
theorem omega_eq_derivation
    (F : List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) :
    W.omega V F = constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 •
      derivation (differentialField W) F := by
  set G₀ : GaugeData n P.M P.N := W.gaugeData.boundaryData W.propagator with hG
  funext l
  have h1 : perturbativeBoundaryOperator V G₀ P.boundaryOrientation F l = 0 :=
    FreeModel.perturbative_eq_zero (n := n) (M := P.M) (N := P.N) (ι := ι) V G₀
      P.boundaryOrientation F l
  have h2 := congrFun (boundaryDeRhamOperator_eq (ι := ι) G₀ P.isClopen_aPart F) l
  show boundaryDeRhamOperator G₀ F l + perturbativeBoundaryOperator V G₀ P.boundaryOrientation F l
    = _
  rw [h1, add_zero, h2]
  rfl

/-- **Abelian BF theory gives an operator of first order:** `Ω` obeys the Leibniz rule with the
sign of an odd derivation. -/
theorem omega_mul
    (f g : List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) :
    W.omega V (mul f g) = mul (W.omega V f) g + mul (twist (-1) f) (W.omega V g) := by
  simp only [omega_eq_derivation, derivation_mul, smul_add, _root_.BVBFV.smul_mul',
    _root_.BVBFV.mul_smul']

/-- It kills the constants. -/
theorem omega_one : W.omega V one = 0 := by
  rw [omega_eq_derivation]
  refine smul_eq_zero_of_right _ (funext fun l => ?_)
  have h0 : ∀ x, insertion x (one : List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point →
      StateRing) = 0 := fun x => funext fun m => by simp [insertion, one]
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [derivation_cons, h0]
    rw [show derivation (differentialField W)
        (0 : List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) = 0 by
      simpa using derivation_smul (differentialField W) (0 : StateRing) 0]
    simp [one]

/-- **It squares to zero** on formal functions. -/
theorem omega_omega {F : List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing}
    (hF : F ∈ formalFunctionals _ StateRing) : W.omega V (W.omega V F) = 0 := by
  rw [omega_eq_derivation, omega_eq_derivation, derivation_smul]
  refine smul_eq_zero_of_right _ (smul_eq_zero_of_right _ ?_)
  exact derivation_boundaryMap_boundaryMap _ P.isClopen_aPart hF

end QuantisationTheory.BVBFV.OmegaFirstOrder

end
