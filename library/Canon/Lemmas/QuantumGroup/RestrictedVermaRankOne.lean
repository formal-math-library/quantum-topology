/-
Verma modules of the restricted quantum group of rank one: maps to finite-dimensional modules.
-/
import Canon.Lemmas.QuantumGroup.RestrictedVermaWeyl
import Canon.Lemmas.QuantumGroup.RestrictedLeftIdeal
import Canon.Lemmas.Tilting.RankOneFinite
import Canon.Lemmas.Tilting.GenericVerma
import Canon.Lemmas.Tilting.WeylIntegrable

/-!
# Verma modules of quantum `sl₂` and finite-dimensional modules

Let `M(x)` be the Verma module of highest weight `x` of the restricted quantum group `U` at a
unit `ζ` of a commutative ring `B`, and `v` its highest weight vector.

* `VermaModule.vector_mem_weightSpace`, `VermaModule.apply_vector_mem_weightSpace`: `v` and its
  images under homomorphisms are vectors of weight `x`.
* In rank one over a field: a homomorphism from `M(x)` to a finite-dimensional module kills
  the kernel of the map to the Weyl module (`VermaModule.ker_toWeylModule_le_ker`), and it is
  zero when `x` is not dominant (`VermaModule.eq_zero_of_finite_of_neg`).
* In rank one at the generic parameter: no `F^(r)` kills `v`
  (`VermaModule.F_smul_vector_ne_zero`), so `M(x)` is not finite-dimensional
  (`VermaModule.not_finite`) and the map onto the Weyl module is not injective
  (`VermaModule.not_injective_toWeylModule`).
-/

namespace QuantumGroup

namespace RestrictedUq

namespace VermaModule

open Tilting

section General

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ) (x : I → ℤ)

/-- The highest weight vector of the Verma module is a vector of weight `x`. -/
theorem vector_mem_weightSpace :
    vector C B ζ x ∈ weightSpace (Algebra.lsmul B B (VermaModule C B ζ x) :
      RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B (VermaModule C B ζ x)) x :=
  mem_weightSpace_of_smul_eq (K_smul_vector C B ζ x) fun i t => by
    have h := kBinomial_smul_vector C B ζ x i 0 t
    rwa [add_zero] at h

variable {C B ζ x}
variable {V : Type*} [AddCommGroup V] [Module B V]
  [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
  [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) V]

omit [Module B V] [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) V] in
/-- The divided powers `E_i^(r)`, `r ≠ 0`, kill the image of the highest weight vector under a
homomorphism. -/
theorem E_smul_apply_vector
    (p : VermaModule C B ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] V) (i : I) {r : ℕ}
    (hr : r ≠ 0) : E (RootDatum.rootLattice C) B ζ i r • p (vector C B ζ x) = 0 := by
  rw [← map_smul, E_smul_vector C B ζ x i hr, map_zero]

/-- The image of the highest weight vector under a homomorphism is a vector of weight `x`. -/
theorem apply_vector_mem_weightSpace
    (p : VermaModule C B ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] V) :
    p (vector C B ζ x) ∈ weightSpace (Algebra.lsmul B B V :
      RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V) x :=
  mem_weightSpace_of_smul_eq
    (fun μ => by
      rw [← map_smul, K_smul_vector, ← algebraMap_smul_eq, map_smul, algebraMap_smul])
    (fun i t => by
      have h := kBinomial_smul_vector C B ζ x i 0 t
      rw [add_zero] at h
      rw [← map_smul, h, ← algebraMap_smul_eq, map_smul, algebraMap_smul])

end General

section RankOne

variable {I : Type*} [Unique I] {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ} {x : I → ℤ}
variable {V : Type*} [AddCommGroup V] [Module k V]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V]

/-- In rank one over a field, a homomorphism from the Verma module of a weight that is not
dominant to a finite-dimensional module is zero. -/
theorem eq_zero_of_finite_of_neg [Module.Finite k V] (hx : x default < 0)
    (p : VermaModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] V) : p = 0 := by
  refine hom_ext ?_
  rw [LinearMap.zero_apply]
  by_contra hne
  obtain ⟨hdom, -⟩ := exists_linearMap_weylModule_of_highestWeight C ζ
    (apply_vector_mem_weightSpace p) (fun r hr => E_smul_apply_vector p default hr) hne
  exact absurd (hdom default) (not_le.2 hx)

/-- In rank one over a field, a homomorphism from the Verma module to a finite-dimensional
module kills the kernel of the map from the Verma module to the Weyl module. -/
theorem ker_toWeylModule_le_ker [Module.Finite k V]
    (p : VermaModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] V) :
    LinearMap.ker (toWeylModule C k ζ x) ≤ LinearMap.ker p := by
  by_cases hne : p (vector C k ζ x) = 0
  · have h0 : p = 0 := hom_ext (by rw [hne, LinearMap.zero_apply])
    rw [h0, LinearMap.ker_zero]
    exact le_top
  · obtain ⟨-, f, hf⟩ := exists_linearMap_weylModule_of_highestWeight C ζ
      (apply_vector_mem_weightSpace p) (fun r hr => E_smul_apply_vector p default hr) hne
    have h : f ∘ₗ toWeylModule C k ζ x = p :=
      hom_ext (by rw [LinearMap.comp_apply, toWeylModule_vector, hf])
    intro m hm
    rw [LinearMap.mem_ker] at hm ⊢
    rw [← h, LinearMap.comp_apply, hm, map_zero]

end RankOne

section RankOneRing

variable {I : Type*} [Unique I] (C : CartanDatum I)

/-- In rank one, for a dominant weight `n`, the scalars act faithfully on the highest weight
vector of the Verma module. -/
theorem smul_vector_eq_zero_iff (B : Type*) [CommRing B] (ζ : Bˣ) (x : I → ℤ) (n : ℕ)
    (hx : x default = n) (b : B) : b • vector C B ζ x = 0 ↔ b = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  have h1 := congrArg (toWeylModule C B ζ x) h
  rw [← algebraMap_smul_eq, map_smul, toWeylModule_vector, map_zero, algebraMap_smul] at h1
  have h2 := congrFun (congrArg (WeylModule.rankOneCoord C B ζ x n hx) h1) 0
  rwa [map_smul, WeylModule.rankOneCoord_highestWeightVector, map_zero, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply] at h2

/-- At the generic parameter, for quantum `sl₂`, no divided power `F^(r)` kills the highest
weight vector of a Verma module, whatever the weight. -/
theorem F_smul_vector_ne_zero (x : I → ℤ) (r : ℕ) :
    F (RootDatum.rootLattice C) (RatFunc ℚ) (genericParameter ℚ) default r •
      vector C (RatFunc ℚ) (genericParameter ℚ) x ≠ 0 := by
  intro h
  have h1 := congrArg (lift (GenericVerma.vector C x (RatFunc ℚ) (genericParameter ℚ))
    (fun i _ hr => GenericVerma.E_smul_vector C x _ _ i hr)
    (GenericVerma.K_smul_vector C x _ _) (GenericVerma.kBinomial_smul_vector C x _ _)) h
  rw [map_smul, lift_vector, map_zero] at h1
  exact GenericVerma.F_smul_vector_ne_zero C x r h1

/-- At the generic parameter, for quantum `sl₂`, the Verma modules are not
finite-dimensional. -/
theorem not_finite (x : I → ℤ) :
    ¬ Module.Finite (RatFunc ℚ) (VermaModule C (RatFunc ℚ) (genericParameter ℚ) x) := by
  intro hfin
  have hw := finite_setOf_weightSpace_ne_bot
    (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (VermaModule C (RatFunc ℚ) (genericParameter ℚ) x) :
      RestrictedUq (RootDatum.rootLattice C) (RatFunc ℚ) (genericParameter ℚ) →ₐ[RatFunc ℚ]
        Module.End (RatFunc ℚ) (VermaModule C (RatFunc ℚ) (genericParameter ℚ) x))
  have hinj : Function.Injective (fun (s : ℕ) (_ : I) => x default - 2 * (s : ℤ)) := by
    intro s s' h
    have := congrFun h default
    simp only at this
    omega
  refine Set.infinite_of_injective_forall_mem hinj (fun s => ?_) hw
  exact (Submodule.ne_bot_iff _).2 ⟨_, F_apply_mem_weightSpace
    (vector_mem_weightSpace C (RatFunc ℚ) (genericParameter ℚ) x) s, F_smul_vector_ne_zero C x s⟩

/-- At the generic parameter, for quantum `sl₂` and a dominant weight `n`, the map from the
Verma module onto the Weyl module is not injective: it kills `F^(n + 1) v ≠ 0`. -/
theorem not_injective_toWeylModule (x : I → ℤ) (n : ℕ) (hx : x default = n) :
    ¬ Function.Injective (toWeylModule C (RatFunc ℚ) (genericParameter ℚ) x) := by
  intro hinj
  refine F_smul_vector_ne_zero C x (n + 1) (hinj ?_)
  rw [map_smul, toWeylModule_vector, map_zero]
  exact F_smul_highestWeightVector_eq_zero_of_lt C (RatFunc ℚ) (genericParameter ℚ) x default hx
    (Nat.lt_succ_self n)

end RankOneRing

end VermaModule

end RestrictedUq

end QuantumGroup
