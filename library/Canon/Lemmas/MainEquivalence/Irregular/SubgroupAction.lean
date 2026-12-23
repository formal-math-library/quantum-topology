/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.MainEquivalence.Irregular.ActionFields
import Canon.RingTheory.HopfAlgebra.Comodule.Cotensor

/-!
# The action of a closed subgroup

A group acts on an affine scheme, so its closed subgroups do.  The action is a flat map, and each
left-invariant field of the group is related by it to the field of the same vector.

## Main results

* `HopfAlgebra.PointDerivation.exists_map_eq`: the Lie algebra of a closed subgroup.
* `RightComodule.IsAlgebraCoaction.corestrict`: the action of a subgroup.
* `RightComodule.IsAlgebraCoaction.flat_algHom`: the action is flat.
* `RightComodule.IsAlgebraCoaction.onSecondFactor_algHom`: related fields.
-/

noncomputable section

open scoped TensorProduct
open HopfAlgebra DerivedGeometry
open HopfAlgebra.PointDerivation (leftInvariant toForm toForm_mul)

variable {k H S R : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing S] [HopfAlgebra k S]
  [CommRing R] [Algebra k R] {P : RightComodule k H R}

namespace HopfAlgebra.PointDerivation

/-- A vector of the Lie algebra that kills the equations of a closed subgroup comes from the
subgroup. -/
theorem exists_map_eq {γ : H →ₐc[k] S} (hγ : Function.Surjective γ) {ξ : PointDerivation k H}
    (hξ : ∀ a, γ a = 0 → toForm k H ξ a = 0) : ∃ η, PointDerivation.map γ η = ξ := by
  let g : H →ₗ[k] S := (γ : H →ₐ[k] S).toLinearMap
  let e : (H ⧸ LinearMap.ker g) ≃ₗ[k] S := g.quotKerEquivOfSurjective hγ
  let f : S →ₗ[k] k := (LinearMap.ker g).liftQ (toForm k H ξ) hξ ∘ₗ e.symm.toLinearMap
  have hf (a : H) : f (γ a) = toForm k H ξ a := by
    have h : e.symm (γ a) = (LinearMap.ker g).mkQ a := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    exact (congrArg ((LinearMap.ker g).liftQ (toForm k H ξ) hξ) h).trans rfl
  refine ⟨.mk f fun a b ↦ ?_, PointDerivation.ext hf⟩
  obtain ⟨a, rfl⟩ := hγ a
  obtain ⟨b, rfl⟩ := hγ b
  rw [← map_mul, hf, hf, hf, toForm_mul, CoalgHomClass.counit_comp_apply,
    CoalgHomClass.counit_comp_apply]

/-- Left-invariant derivations and homomorphisms of groups. -/
theorem leftInvariant_apply_map (γ : H →ₐc[k] S) (η : PointDerivation k S) (a : H) :
    leftInvariant η (γ a) = γ (leftInvariant (PointDerivation.map γ η) a) := by
  rw [leftInvariant_apply, leftInvariant_apply, ← CoalgHomClass.map_comp_comul_apply]
  induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b c => simp

/-- Polynomials in left-invariant derivations and homomorphisms of groups. -/
theorem lift_leftInvariant_apply_map (γ : H →ₐc[k] S) {Ξ : Type*} (η : Ξ → PointDerivation k S)
    (p : FreeAlgebra k Ξ) (a : H) :
    FreeAlgebra.lift k (fun i ↦ (leftInvariant (η i) : S →ₗ[k] S)) p (γ a) =
      γ (FreeAlgebra.lift k
        (fun i ↦ (leftInvariant (PointDerivation.map γ (η i)) : H →ₗ[k] H)) p a) := by
  induction p using FreeAlgebra.induction generalizing a with
  | grade0 c =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact (map_smul γ c a).symm
  | grade1 i =>
    rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    exact leftInvariant_apply_map γ (η i) a
  | mul p q hp hq =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hq, hp]
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hp, hq, map_add]

end HopfAlgebra.PointDerivation

namespace RightComodule.IsAlgebraCoaction

variable (hP : P.IsAlgebraCoaction)
include hP

/-- The action of a closed subgroup. -/
theorem corestrict (γ : H →ₐc[k] S) : (P.corestrict (γ : H →ₗc[k] S)).IsAlgebraCoaction where
  coact_one :=
    map_one ((Algebra.TensorProduct.map (AlgHom.id k R) (γ : H →ₐ[k] S)).comp hP.algHom)
  coact_mul :=
    map_mul ((Algebra.TensorProduct.map (AlgHom.id k R) (γ : H →ₐ[k] S)).comp hP.algHom)

/-- The action of a subgroup as a map of algebras. -/
theorem algHom_corestrict (γ : H →ₐc[k] S) : (hP.corestrict γ).algHom =
    (Algebra.TensorProduct.map (AlgHom.id k R) (γ : H →ₐ[k] S)).comp hP.algHom :=
  rfl

/-- The fields of the action of a subgroup. -/
theorem field_corestrict (γ : H →ₐc[k] S) (η : PointDerivation k S) :
    (hP.corestrict γ).field η = hP.field (PointDerivation.map γ η) :=
  Derivation.ext fun r ↦ congrArg (TensorProduct.rid k R)
    (LinearMap.lTensor_comp_apply R (toForm k S η) (γ : H →ₐ[k] S).toLinearMap (P.coact r)).symm

/-- The action is flat. -/
theorem flat_algHom : hP.algHom.toRingHom.Flat := by
  obtain ⟨e, he⟩ := hP.exists_equiv
  let c := Algebra.TensorProduct.comm k R H
  let i : R ⊗[k] H ≃ₐ[k] R ⊗[k] H := (c.trans (e.restrictScalars k)).trans c.symm
  have h : hP.algHom.toRingHom = i.toRingEquiv.toRingHom.comp (algebraMap R (R ⊗[k] H)) :=
    RingHom.ext fun r ↦ ((congrArg c.symm (he r)).trans (c.symm_apply_apply _)).symm
  rw [h]
  exact ((RingHom.flat_algebraMap_iff).2 inferInstance).comp
    (RingHom.Flat.of_bijective i.bijective)

/-- The field of a vector of the Lie algebra is related to its left-invariant field. -/
theorem onSecondFactor_algHom (ξ : PointDerivation k H) (r : R) :
    (leftInvariant ξ).onSecondFactor (hP.algHom r) = hP.algHom (hP.field ξ r) := by
  let c := Algebra.TensorProduct.comm k R H
  refine c.injective ((hP.pull_field ξ r).trans ?_).symm
  change _ = c ((leftInvariant ξ).toLinearMap.lTensor R (P.coact r))
  rw [pull_apply]
  induction P.coact r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The counit of the group is a left inverse of the action. -/
theorem exists_leftInverse_algHom : ∃ ρ : R ⊗[k] H →+* R, ∀ r, ρ (hP.algHom r) = r :=
  ⟨((Algebra.TensorProduct.rid k k R).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k R) (Bialgebra.counitAlgHom k H))).toRingHom,
    P.rid_lTensor_counit_coact⟩

end RightComodule.IsAlgebraCoaction
