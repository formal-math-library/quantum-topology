import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The commutative case of the quantum torus

If `q ^ ω a b = q ^ ω b a` for all `a`, `b`, the quantum torus is commutative; for the zero
form it is Mathlib's group algebra `AddMonoidAlgebra R Λ`.
-/

namespace Skein

namespace QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- If `q ^ ω a b = q ^ ω b a` for all `a`, `b` (for instance `q = 1`, or `ω` symmetric), the
quantum torus is commutative. -/
theorem mul_comm_of_symm (h : ∀ a b, q ^ ω a b = q ^ ω b a) (x y : QuantumTorus R q ω) :
    x * y = y * x := by
  have key : (LinearMap.mul R (QuantumTorus R q ω)) = (LinearMap.mul R (QuantumTorus R q ω)).flip := by
    apply linearMap_ext
    intro a
    apply linearMap_ext
    intro b
    simp only [LinearMap.mul_apply', LinearMap.flip_apply]
    rw [e_mul_e, e_mul_e, h a b, add_comm]
  exact congrArg (fun f => f x y) key

/-- For the zero form the quantum torus is the group algebra of `Λ`: the algebra map to
Mathlib's `AddMonoidAlgebra R Λ` sending `e a` to `single a 1`. -/
noncomputable def toAddMonoidAlgebra (q : Rˣ) (Λ : Type*) [AddCommGroup Λ] :
    QuantumTorus R q (0 : Λ →+ Λ →+ ℤ) →ₐ[R] AddMonoidAlgebra R Λ :=
  lift (fun a => AddMonoidAlgebra.single a (1 : R))
    (fun a b => by simp [AddMonoidAlgebra.single_mul_single])
    (by simp [AddMonoidAlgebra.one_def])

/-- `toAddMonoidAlgebra` sends `e a` to `single a 1`. -/
theorem toAddMonoidAlgebra_e (a : Λ) :
    toAddMonoidAlgebra q Λ (e q (0 : Λ →+ Λ →+ ℤ) a) = AddMonoidAlgebra.single a (1 : R) :=
  lift_e _ _ _ a

/-- For the zero form the quantum torus is isomorphic to the group algebra `AddMonoidAlgebra R Λ`
of Mathlib, by `e a ↦ single a 1`. -/
noncomputable def equivAddMonoidAlgebra (q : Rˣ) (Λ : Type*) [AddCommGroup Λ] :
    QuantumTorus R q (0 : Λ →+ Λ →+ ℤ) ≃ₐ[R] AddMonoidAlgebra R Λ :=
  AlgEquiv.ofAlgHom (toAddMonoidAlgebra q Λ)
    (AddMonoidAlgebra.lift R (QuantumTorus R q (0 : Λ →+ Λ →+ ℤ)) Λ
      { toFun := fun a => e q 0 a.toAdd
        map_one' := e_zero
        map_mul' := fun a b => by
          rw [e_mul_e]; simp })
    (AddMonoidAlgebra.algHom_ext (fun a => by simp [toAddMonoidAlgebra_e])
      (Subsingleton.elim _ _))
    (algHom_ext fun a => by simp [toAddMonoidAlgebra_e])

/-- The isomorphism with the group algebra sends `e a` to `single a 1`. -/
theorem equivAddMonoidAlgebra_e (a : Λ) :
    equivAddMonoidAlgebra q Λ (e q (0 : Λ →+ Λ →+ ℤ) a) = AddMonoidAlgebra.single a (1 : R) :=
  toAddMonoidAlgebra_e a

end QuantumTorus

end Skein
