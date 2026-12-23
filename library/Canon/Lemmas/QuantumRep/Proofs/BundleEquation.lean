/-
Operators that preserve the Verlinde bundle are the solutions of the equation of a connection.
-/
import Canon.Lemmas.FurtherNotions.ProjectiveFlatness.Proofs.Criterion
import Canon.Lemmas.QuantumRep.ConnectionForm

/-!
# The equation of a connection in the Verlinde bundle

Let `u(v)` be differential operators on the sections over the moduli space, one for every tangent
vector `v` of Teichmüller space.  The connection `∇̂ᵗ_v - u(v)` in the trivial bundle preserves the
Verlinde bundle if and only if the operators satisfy `(√-1/2) J'∇¹·⁰ s + ∇⁰·¹(u(v) s) = 0` at the
holomorphic sections `s`, where `J'` is the derivative of the complex structure along `v`.

## Main result

* `QuantumRep.SUn.QuantumModuli.preservesVerlindeBundle_iff_partOneZero`
-/

open FlatConnection
open scoped MatrixGroups

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)}

/-- **The equation of a connection in the Verlinde bundle.**  Let `∇¹·⁰` and `∇⁰·¹ = ∇ - ∇¹·⁰` be
the parts of the covariant derivative for the complex structure `J`, and `J'` the variation of `J`
along a path in Teichmüller space.  Second-order differential operators `u(v)` give a connection
`∇̂ᵗ - u` in the Verlinde bundle if and only if `(√-1/2) ∇¹·⁰_{J'X} s + ∇⁰·¹_X (u(v) s) = 0` for all
holomorphic sections `s` and tangent vectors `X`, where `u(v) s` is to be continuous on the whole
moduli space. -/
theorem preservesVerlindeBundle_iff_partOneZero
    (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0)) :
    Q.PreservesVerlindeBundle k u ↔ Q.IsOperatorForm k u ∧
      ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t, ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t),
        HasContinuousExtension Subtype.val (u (c t) (markingVelocity c t) s) ∧ ∀ p X,
          Complex.I / 2 * partOneZero (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
              (Q.covAlong k s p) (Q.complexStructureVariation c hc t (Q.projIrr p) X) +
            (Q.covAlong k (u (c t) (markingVelocity c t) s) p X -
              partOneZero (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
                (Q.covAlong k (u (c t) (markingVelocity c t) s) p) X) = 0 :=
  (FurtherNotions.ProjectiveFlatness.preservesVerlindeBundle_iff hd).trans
    isConnectionForm_iff_partOneZero

end QuantumRep.SUn.QuantumModuli
