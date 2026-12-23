/-
The map from a base change of Lusztig's integral form of a quantum group back to the quantum
group.
-/
import Canon.Lemmas.QuantumGroup.IntegralFormHopf

/-!
# The map from a base change of the integral form back to the quantum group

Let `U_A` be the subalgebra of the quantum group `U` over a field `k` generated over a commutative
ring `A` by the divided powers and the `K_μ`, let `B` be a commutative `A`-algebra and `g : B → k`
a ring homomorphism compatible with the maps from `A`.

* `QuantumGroup.Uq.fiberHom A q R B g hg`: the homomorphism `B ⊗_A U_A → U`, `b ⊗ u ↦ g b • u`.

For `A = ℤ[X, X⁻¹]`, `B = k = ℚ(X)` and `g` the identity it compares the quantum group at the
formal parameter, made from the integral form, with the quantum group over `ℚ(X)`.
-/

namespace QuantumGroup

open scoped TensorProduct

namespace Uq

section Fiber

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] (A : Type*) [CommRing A] {k : Type*} [Field k]
  [Algebra A k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] [algB : Algebra A B] (g : B →+* k)
  (hg : ∀ a : A, g (algebraMap A B a) = algebraMap A k a)

/-- A ring homomorphism `g : B → k` compatible with the maps from `A`, followed by the map from
`k` to the quantum group, as a homomorphism of `A`-algebras. -/
noncomputable def fiberScalarHom : B →ₐ[A] Uq k q R where
  toRingHom := (algebraMap k (Uq k q R)).comp g
  commutes' := fun a => by
    have := isScalarTower A q R
    change algebraMap k (Uq k q R) (g (algebraMap A B a)) = _
    rw [hg, ← IsScalarTower.algebraMap_apply]

/-- The value of `fiberScalarHom` on a scalar `b` is the image of `g b` in the quantum group. -/
theorem fiberScalarHom_apply (b : B) :
    fiberScalarHom A q R B g hg b = algebraMap k (Uq k q R) (g b) :=
  rfl

/-- The map from the base change `B ⊗_A U_A` of the integral form of the quantum group over a
field `k` back to the quantum group, for a ring homomorphism `g : B → k` compatible with the
maps from `A`: it sends `b ⊗ u` to `g b • u`. -/
noncomputable def fiberHom : B ⊗[A] lusztigFormOver A q R →ₐ[A] Uq k q R :=
  Algebra.TensorProduct.lift (fiberScalarHom A q R B g hg) (lusztigFormOver A q R).val
    fun b _ => by
      rw [fiberScalarHom_apply]
      exact Algebra.commute_algebraMap_left (g b) _

/-- The map `fiberHom` sends `b ⊗ u` to `g b • u`. -/
theorem fiberHom_tmul (b : B) (u : lusztigFormOver A q R) :
    fiberHom A q R B g hg (b ⊗ₜ[A] u) = g b • (u : Uq k q R) := by
  rw [fiberHom, Algebra.TensorProduct.lift_tmul, fiberScalarHom_apply, Algebra.smul_def]
  rfl

/-- The map `fiberHom` sends `1 ⊗ u` to `u`. -/
theorem fiberHom_includeRight (u : lusztigFormOver A q R) :
    fiberHom A q R B g hg
      ((Algebra.TensorProduct.includeRight : lusztigFormOver A q R →ₐ[A] B ⊗[A] _) u) = u := by
  rw [Algebra.TensorProduct.includeRight_apply, fiberHom_tmul, map_one, one_smul]

/-- The map `fiberHom` sends the scalar `b` of `B` to the scalar `g b`. -/
theorem fiberHom_algebraMap (b : B) :
    fiberHom A q R B g hg (algebraMap B (B ⊗[A] lusztigFormOver A q R) b) =
      algebraMap k (Uq k q R) (g b) := by
  rw [Algebra.TensorProduct.algebraMap_apply, fiberHom_tmul, OneMemClass.coe_one,
    Algebra.algebraMap_self, RingHom.id_apply, Algebra.algebraMap_eq_smul_one]

end Fiber

end Uq

end QuantumGroup
