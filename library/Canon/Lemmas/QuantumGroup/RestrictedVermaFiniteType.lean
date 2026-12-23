/-
Verma modules of the restricted quantum group in finite type: maps to finite-dimensional
modules.
-/
import Canon.Lemmas.QuantumGroup.RestrictedVermaRankOne
import Canon.Lemmas.Tilting.General.MaximalWeight

/-!
# Verma modules in finite type and finite-dimensional modules

Let `C` be a Cartan datum of finite type, `k` a field of characteristic zero, `ζ` a unit of `k`
and `M(x)` the Verma module of highest weight `x` of the restricted quantum group at `ζ`.

* `VermaModule.ker_toWeylModule_le_ker_of_isFiniteType`: a homomorphism from `M(x)` to a
  finite-dimensional module kills the kernel of the map to the Weyl module.
* `VermaModule.eq_zero_of_finite_of_not_isDominant`: it is zero when `x` is not dominant.
-/

namespace QuantumGroup

namespace RestrictedUq

namespace VermaModule

open Tilting

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k] [Algebra ℚ k]
  {ζ : kˣ} {x : I → ℤ}
variable {V : Type*} [AddCommGroup V] [Module k V]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V]

/-- In finite type over a field of characteristic zero, a homomorphism from the Verma module of
a weight that is not dominant to a finite-dimensional module is zero. -/
theorem eq_zero_of_finite_of_not_isDominant (hC : C.IsFiniteType) [Module.Finite k V]
    (hx : ¬ C.IsDominant x)
    (p : VermaModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] V) : p = 0 := by
  refine hom_ext ?_
  rw [LinearMap.zero_apply]
  by_contra hne
  exact hx (isDominant_and_exists_isRepHom_weylModule C ζ hC (apply_vector_mem_weightSpace p)
    hne (fun i r hr => E_smul_apply_vector p i hr)).1

/-- In finite type over a field of characteristic zero, a homomorphism from the Verma module to
a finite-dimensional module kills the kernel of the map from the Verma module to the Weyl
module. -/
theorem ker_toWeylModule_le_ker_of_isFiniteType (hC : C.IsFiniteType) [Module.Finite k V]
    (p : VermaModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] V) :
    LinearMap.ker (toWeylModule C k ζ x) ≤ LinearMap.ker p := by
  by_cases hne : p (vector C k ζ x) = 0
  · have h0 : p = 0 := hom_ext (by rw [hne, LinearMap.zero_apply])
    rw [h0, LinearMap.ker_zero]
    exact le_top
  · obtain ⟨-, f, hf, hfv⟩ := isDominant_and_exists_isRepHom_weylModule C ζ hC
      (apply_vector_mem_weightSpace p) hne (fun i r hr => E_smul_apply_vector p i hr)
    intro m hm
    obtain ⟨u, rfl⟩ := exists_smul_vector_eq C k ζ x m
    rw [LinearMap.mem_ker, map_smul, toWeylModule_vector] at hm
    have h1 := LinearMap.congr_fun (hf u) (WeylModule.highestWeightVector C k ζ x)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hfv] at h1
    have h2 : WeylModule.action C k ζ x u (WeylModule.highestWeightVector C k ζ x) = 0 := hm
    rw [h2, map_zero] at h1
    rw [LinearMap.mem_ker, map_smul]
    exact h1.symm

end VermaModule

end RestrictedUq

end QuantumGroup
