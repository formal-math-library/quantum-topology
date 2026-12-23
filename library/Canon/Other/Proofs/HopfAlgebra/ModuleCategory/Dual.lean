import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Basic
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The dual of a finite-dimensional module over a Hopf algebra

The dual space is a module through the antipode.
-/

open CategoryTheory MonoidalCategory

namespace Canon.FinDimModule

noncomputable section

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

open HopfAlgebra

/-- The action on the dual space: `h • φ = φ ∘ (S h • ·)`. -/
def dualAction (X : FinDimModule k H) : H →ₐ[k] Module.End k (Module.Dual k X) :=
  AlgHom.ofLinearMap (Module.Dual.transpose ∘ₗ X.action.toLinearMap ∘ₗ antipode k)
    (LinearMap.ext fun φ => LinearMap.ext fun x => by
      show φ (X.action (antipode k (1 : H)) x) = φ x
      simp)
    (fun a b => LinearMap.ext fun φ => LinearMap.ext fun x => by
      show φ (X.action (antipode k (a * b)) x) =
        φ (X.action (antipode k b) (X.action (antipode k a) x))
      simp [antipode_mul_antidistrib])

@[simp] lemma dualAction_apply (X : FinDimModule k H) (h : H) (φ : Module.Dual k X) (x : X) :
    dualAction X h φ x = φ (X.action (antipode k h) x) := rfl

/-- The dual module: the dual space, with `H` acting through the antipode.


-/
def dualModule (X : FinDimModule k H) : FinDimModule k H :=
  ⟨FGModuleCat.FGModuleCatDual k X.toFGModuleCat, dualAction X⟩

end

end Canon.FinDimModule
