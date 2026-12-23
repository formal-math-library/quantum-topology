/-
For the operators of Hitchin's explicit formula the claims on the connection ask nothing of the
order of the operators.
-/
import Canon.Lemmas.QuantumRep.Proofs.FormulaOrder
import Canon.QuantumRep.SUn.HitchinFlatness

/-!
# The claims on Hitchin's connection without conditions on its operators

The claims that `∇̂ᵗ - u` is a connection in the Verlinde bundle, and that its curvature is a
scalar two-form, contain the conditions of `QuantumRep.SUn.QuantumModuli.IsOperatorForm` on the
operators `u(v)`, among them that their order is at most two.  For operators with Hitchin's
explicit formula, over a moduli space that is a manifold, these conditions hold by themselves.  So
the first claim says that covariant derivatives of smooth sections of the bundle lie in the bundle,
and the second that moreover the curvature is scalar.

## Main results

* `QuantumRep.SUn.QuantumModuli.HasExplicitFormula.preservesVerlindeBundle_iff`
* `QuantumRep.SUn.QuantumModuli.HasExplicitFormula.hasScalarCurvature_iff`
-/

open FlatConnection
open scoped MatrixGroups

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)}

/-- For the operators of Hitchin's formula `∇̂ᵗ - u` is a connection in the Verlinde bundle as soon
as the covariant derivatives of its smooth sections lie in it. -/
theorem HasExplicitFormula.preservesVerlindeBundle_iff (hM : HasSmoothModuli g n d)
    (hu : Q.HasExplicitFormula k u) :
    Q.PreservesVerlindeBundle k u ↔ ∀ S, Q.IsSmoothVerlindeSection k S →
      ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ,
        derivSubOperator markingVelocity u S c t ∈ Q.verlindeFibre k (c t) (hc.1 t) :=
  and_iff_right (hu.isOperatorForm hM)

/-- For the operators of Hitchin's formula `∇̂ᵗ - u` is a connection with scalar curvature as soon
as the covariant derivatives of smooth sections lie in the Verlinde bundle and one smooth two-form
gives the curvature on all of them. -/
theorem HasExplicitFormula.hasScalarCurvature_iff (hM : HasSmoothModuli g n d)
    (hu : Q.HasExplicitFormula k u) :
    Q.HasScalarCurvature k u ↔
      (∀ S, Q.IsSmoothVerlindeSection k S → ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ,
        derivSubOperator markingVelocity u S c t ∈ Q.verlindeFibre k (c t) (hc.1 t)) ∧
      HasScalarCurvatureOn IsSmoothMarkingFamily markingVelocity u
        (Q.IsSmoothVerlindeSection k) :=
  and_congr_left' (hu.preservesVerlindeBundle_iff hM)

end QuantumRep.SUn.QuantumModuli
