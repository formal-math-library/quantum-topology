import Canon.Lemmas.DerivedGeometry.Cotangent.DerivationSections
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Complexes

/-!
# Transport to first order

The fibres of a module over the differential operators at two maps that agree up to a nilpotent are
identified by Taylor's formula. For maps that differ by a vector field times an element of square
zero this is the action of the vector field.

## Main results

* `DerivedGeometry.SmoothCrystals.transport_first_order`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.SmoothCrystals

section

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
  {A : Type*} [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  {B : Type*} [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]
  (M : Type*) [AddCommGroup M] [Module R M] [Module (differentialOperators k R) M]
  (hM : ∀ (r : R) (m : M), (mulOperator r : differentialOperators k R) • m = r • m)

/-- **Transport to first order** is the action of a vector field. -/
theorem transport_first_order (φ : B →ₐ[k] A)
    (hφ : (φ.comp (IsScalarTower.toAlgHom k R B)).toLinearMap ∈ operators k R A) (ε : A)
    (P : differentialOperators k R)
    (h : ∀ r, φ (algebraMap R B r) = algebraMap R A r + ε * algebraMap R A ((P : Module.End k R) r))
    (m : M) : transport M hM φ hφ (1 ⊗ₜ[R] m) = 1 ⊗ₜ[R] m + ε ⊗ₜ[R] (P • m) := by
  let one : operators k R R := ⟨1, (mem_operators k R R).2 ⟨0, fun _ _ => rfl⟩⟩
  let p : operators k R R := ⟨P.1, (mem_operators k R R).2 P.2⟩
  have ht : (1 : A) ⊗ₜ[R] one + ε ⊗ₜ[R] p =
      taylor (φ.comp (IsScalarTower.toAlgHom k R B)) hφ := eq_taylor _ hφ fun r => by
    rw [map_add, LinearMap.add_apply, contractOn_tmul, contractOn_tmul]
    refine Eq.trans ?_ (h r).symm
    change r • (1 : A) + ((P : Module.End k R) r) • ε = _
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_comm ε]
  rw [transport_tmul, map_one, one_smul]
  change LinearMap.lTensor A (actionMap M hM m) (taylor _ hφ) = _
  rw [← ht, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, actionMap_apply,
    actionMap_apply, show toDifferentialOperator k R one = 1 from rfl, one_smul]
  rfl

end

end DerivedGeometry.SmoothCrystals

end
