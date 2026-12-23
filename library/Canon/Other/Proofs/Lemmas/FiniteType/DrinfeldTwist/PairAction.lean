import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.Gauge
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The action of two legs on a tensor product

Two representations `ρ`, `σ` of a Lie algebra `g` give an action of `U(g)^{⊗2}` on the tensor
product of their spaces, a leg on each factor.

## Main definitions

* `Canon.FiniteType.EnvelopingPower.tensorAction`: the action.
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.EnvelopingPower

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g] {V W : Type*}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : g →ₗ⁅k⁆ Module.End k V) (σ : g →ₗ⁅k⁆ Module.End k W)

/-- The action of `U(g)^{⊗2}` on `V ⊗ W`, a leg on each factor. -/
def tensorAction : EnvelopingPower k g 2 →ₐ[k] Module.End k (V ⊗[k] W) :=
  EnvelopingPower.lift
    ![(Module.End.rTensorAlgHom k V W).toLieHom.comp ρ,
      (Module.End.lTensorAlgHom k W V).toLieHom.comp σ]
    fun i j h x y ↦ by
      have hc : ∀ f f', Commute (Module.End.rTensorAlgHom k V W f)
          (Module.End.lTensorAlgHom k W V f') := fun f f' ↦ TensorProduct.ext' fun v w ↦ rfl
      fin_cases i <;> fin_cases j
      · exact absurd rfl h
      · exact hc _ _
      · exact (hc _ _).symm
      · exact absurd rfl h

/-- The first leg acts on the first factor. -/
theorem tensorAction_leg_zero (x : g) :
    tensorAction ρ σ (leg 0 x) = Module.End.rTensorAlgHom k V W (ρ x) :=
  lift_leg _ _ _ _

/-- The second leg acts on the second factor. -/
theorem tensorAction_leg_one (x : g) :
    tensorAction ρ σ (leg 1 x) = Module.End.lTensorAlgHom k W V (σ x) :=
  lift_leg _ _ _ _

end Canon.FiniteType.EnvelopingPower

end
