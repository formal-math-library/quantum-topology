/-
Hitchin's explicit formula gives operators of order at most two.
-/
import Canon.Lemmas.FurtherNotions.ExplicitFormula.Proofs.Laws

/-!
# The operators of Hitchin's formula have order at most two

The one-forms on Teichmüller space with values in operators, of
`QuantumRep.SUn.QuantumModuli.IsOperatorForm`, are asked to have order at most two.  Where the
moduli space is a manifold this is no condition on Hitchin's connection: every family of operators
with his explicit formula has this order and all other properties asked there, and Hitchin's
connection is given by the families with the formula, no more being asked of them.

## Main results

* `QuantumRep.SUn.QuantumModuli.HasExplicitFormula.isOperatorForm`
* `QuantumRep.SUn.QuantumModuli.isHitchinOperator_iff_hasExplicitFormula`
-/

open FlatConnection
open scoped MatrixGroups

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)}

/-- Where the moduli space is a manifold, Hitchin's connection is given by exactly the operators
with his explicit formula. -/
theorem isHitchinOperator_iff_hasExplicitFormula (hM : HasSmoothModuli g n d) :
    Q.IsHitchinOperator k u ↔ Q.HasExplicitFormula k u :=
  ⟨fun hu => hu.formula hM, fun hu => isHitchinOperator_iff.2
    ⟨(FurtherNotions.HitchinOperator.hasHeatLaws (hM.imp_left And.right)
      ((FurtherNotions.ExplicitFormula.hasExplicitFormula_iff hM).1 hu)).toIsConnectionForm,
      fun _ => hu⟩⟩

/-- **The operators of Hitchin's formula have order at most two**, and they depend linearly and
smoothly on the tangent vector. -/
theorem HasExplicitFormula.isOperatorForm (hM : HasSmoothModuli g n d)
    (hu : Q.HasExplicitFormula k u) : Q.IsOperatorForm k u :=
  ((isHitchinOperator_iff_hasExplicitFormula hM).2 hu).toIsOperatorForm

end QuantumRep.SUn.QuantumModuli
