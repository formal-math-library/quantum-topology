import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.RingTheory.BaseChangeMap
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Inverse images of quasi-coherent modules and exactness along flat morphisms

The inverse image restricts to quasi-coherent modules, where it is left adjoint to the direct
image along a quasi-compact quasi-separated morphism; along a flat morphism it is exact.

## Main results

* `RingHom.IsBaseChangeMap.injective_of_flat`
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits TensorProduct

noncomputable section

namespace SatakePackage.RingHom.IsBaseChangeMap

variable {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S} {M N M' N' : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module S M']
  [AddCommGroup N'] [Module S N'] {u : M →+ M'} {v : N →+ N'}

/-- A flat base change of an injective map is injective. -/
theorem injective_of_flat (hφ : φ.Flat) (hu : φ.IsBaseChangeMap u) (hv : φ.IsBaseChangeMap v)
    (a : M →ₗ[R] N) (ha : Function.Injective a) (b : M' →ₗ[S] N')
    (hb : ∀ x, b (u x) = v (a x)) : Function.Injective b := by
  let := φ.toAlgebra
  have : Module.Flat R S := hφ
  let : Module R M' := Module.compHom M' φ
  let : Module R N' := Module.compHom N' φ
  have : IsScalarTower R S M' := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R S N' := .of_algebraMap_smul fun _ _ ↦ rfl
  let ul : M →ₗ[R] M' := { u with map_smul' := hu.map_smul }
  let vl : N →ₗ[R] N' := { v with map_smul' := hv.map_smul }
  have hu' : IsBaseChange S ul := hu.isBaseChange (φ := φ) rfl ul fun _ ↦ rfl
  have hv' : IsBaseChange S vl := hv.isBaseChange (φ := φ) rfl vl fun _ ↦ rfl
  have key : ∀ t, b (hu'.equiv t) = hv'.equiv (a.lTensor S t) := fun t ↦ by
    induction t with
    | zero => simp
    | tmul s m => simp [IsBaseChange.equiv_tmul, ul, vl, hb]
    | add x y hx hy => simp [hx, hy]
  intro x y hxy
  obtain ⟨s, rfl⟩ := hu'.equiv.surjective x
  obtain ⟨t, rfl⟩ := hu'.equiv.surjective y
  rw [key, key] at hxy
  rw [Module.Flat.lTensor_preserves_injective_linearMap a ha (hv'.equiv.injective hxy)]

end SatakePackage.RingHom.IsBaseChangeMap
