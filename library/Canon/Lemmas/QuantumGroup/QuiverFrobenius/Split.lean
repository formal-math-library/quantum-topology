/-
The algebra of a quiver splits off its lowest arrows.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.IntertwineOperators
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Psi

/-!
# The splitting of `D_q(Mat(Q, d))°`

The operators `Ψ⁺` of the algebra of the upper arrows satisfy the hypotheses of the twisted
representation.

* `QuantumGroup.QuiverFrobenius.splitMap_injective_of_lower`: multiplication of the algebras of an
  upper and a lower set of arrows is injective.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver

namespace QuantumGroup.QuiverFrobenius

set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {q : kˣ} {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {p p' : Q.I₁ → Prop} [DecidablePred p]

/-- **Multiplication of the algebras of an upper and of the lower set of arrows is injective.** -/
theorem splitMap_injective_of_lower (hc : ∀ e, p' e ↔ ¬ p e)
    (hord : ∀ e f, p' e → p f → e < f) : Function.Injective (splitMap q Q d p p') :=
  splitMap_injective hc hord (isExchangeFamily_psi (Q := subquiver Q p) d true)
    (fun x => intertwines_entryOp (fun v => lambdaHom q (subquiver Q p) d v true)
      fun _ => isGauged_gaugeHom_gen _ x)
    (psi_apply_one (Q := subquiver Q p) d true) (psiInv_apply_one (Q := subquiver Q p) d true)

end QuantumGroup.QuiverFrobenius

end
