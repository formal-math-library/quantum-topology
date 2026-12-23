import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Rigid
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The left dual module

Over a Hopf algebra with bijective antipode the dual space of a finite-dimensional module carries
an action through the inverse of the antipode.
-/

open CategoryTheory HopfAlgebra

namespace Canon.FinDimModule

noncomputable section

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

/-- The inverse of a bijective antipode, a linear map. -/
def inverseAntipode (hS : Function.Bijective (antipode k : H → H)) : H →ₗ[k] H :=
  (LinearEquiv.ofBijective (antipode k (A := H)) hS).symm.toLinearMap

/-- The antipode after its inverse. -/
@[simp] lemma antipode_inverseAntipode (hS : Function.Bijective (antipode k : H → H)) (h : H) :
    antipode k (inverseAntipode hS h) = h :=
  (LinearEquiv.ofBijective (antipode k (A := H)) hS).apply_symm_apply h

/-- The inverse after the antipode. -/
@[simp] lemma inverseAntipode_antipode (hS : Function.Bijective (antipode k : H → H)) (h : H) :
    inverseAntipode hS (antipode k h) = h :=
  (LinearEquiv.ofBijective (antipode k (A := H)) hS).symm_apply_apply h

/-- The inverse of the antipode fixes one. -/
lemma inverseAntipode_one (hS : Function.Bijective (antipode k : H → H)) : inverseAntipode hS 1 = 1 :=
  hS.1 (by rw [antipode_inverseAntipode, antipode_one])

/-- The inverse of the antipode reverses products. -/
lemma inverseAntipode_mul (hS : Function.Bijective (antipode k : H → H)) (a b : H) :
    inverseAntipode hS (a * b) = inverseAntipode hS b * inverseAntipode hS a :=
  hS.1 (by rw [antipode_inverseAntipode, antipode_mul_antidistrib, antipode_inverseAntipode,
    antipode_inverseAntipode])

/-- The action on the dual space through the inverse of the antipode: `h • φ = φ ∘ (S⁻¹ h • ·)`. -/
def leftDualAction (hS : Function.Bijective (antipode k : H → H)) (X : FinDimModule k H) :
    H →ₐ[k] Module.End k (Module.Dual k X) :=
  AlgHom.ofLinearMap (Module.Dual.transpose ∘ₗ X.action.toLinearMap ∘ₗ inverseAntipode hS)
    (LinearMap.ext fun φ => LinearMap.ext fun x => by
      show φ (X.action (inverseAntipode hS 1) x) = φ x
      simp [inverseAntipode_one])
    (fun a b => LinearMap.ext fun φ => LinearMap.ext fun x => by
      show φ (X.action (inverseAntipode hS (a * b)) x) =
        φ (X.action (inverseAntipode hS b) (X.action (inverseAntipode hS a) x))
      simp [inverseAntipode_mul])

/-- The left dual module: the dual space, with `h` in `H` acting as the transpose of the action
of the inverse of the antipode at `h`.


-/
def leftDualModule (hS : Function.Bijective (antipode k : H → H)) (X : FinDimModule k H) :
    FinDimModule k H :=
  ⟨FGModuleCat.FGModuleCatDual k X.toFGModuleCat, leftDualAction hS X⟩

end

end Canon.FinDimModule
