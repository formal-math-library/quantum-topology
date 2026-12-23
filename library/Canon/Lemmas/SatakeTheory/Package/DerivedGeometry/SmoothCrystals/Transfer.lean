import Canon.Lemmas.SatakeTheory.Package.DerivedGeometry.SmoothCrystals.Operators

/-!
# Operators along maps of algebras

For a map `R → S` the operators `R → S` of finite order are `S ⊗ D_R`, the transfer bimodule, on
which the operators of `S` act by composition. For a formally étale map, an operator on `R`
extends uniquely to `S`, so that `D_S = S ⊗ D_R` then: the rule that gives the sections of the
sheaf of operators over basic open sets. Transport of the base change of a module is transport
over `R`, as both come from the same maps of points.

## Main results

* `comp_algebraMap_mem_operators`: precomposition with the structure map.
* `restrictOperator_bijOn`: extension along a formally étale map.
-/

noncomputable section

open TensorProduct

namespace SatakePackage.DerivedGeometry.SmoothCrystals

open _root_.DerivedGeometry.SmoothCrystals

section Restriction

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S]
  {N : Type*} [AddCommGroup N] [Module k N] [Module R N] [Module S N] [IsScalarTower k R N]
  [IsScalarTower k S N] [IsScalarTower R S N]

variable (k R S N) in
/-- Precomposition of an operator with the structure map. -/
def restrictOperator : (S →ₗ[k] N) →ₗ[k] (R →ₗ[k] N) :=
  LinearMap.lcomp k N (IsScalarTower.toAlgHom k R S).toLinearMap

omit [Module R N] [Module S N] [IsScalarTower k R N] [IsScalarTower k S N] [IsScalarTower R S N] in
/-- `restrictOperator` evaluates at the image. -/
@[simp]
theorem restrictOperator_apply (P : S →ₗ[k] N) (r : R) :
    restrictOperator k R S N P r = P (algebraMap R S r) :=
  rfl

/-- Precomposition with the structure map keeps the order. -/
theorem comp_algebraMap_mem_operatorsLE {n : ℕ} {P : S →ₗ[k] N}
    (hP : P ∈ operatorsLE k S N n) : restrictOperator k R S N P ∈ operatorsLE k R N n := by
  rw [← (restrictSecond_bijOn n).2] at hP ⊢
  obtain ⟨φ, rfl⟩ := hP
  exact ⟨(φ.restrictScalars R).comp (PrincipalParts.map k R S n).toLinearMap,
    LinearMap.ext fun r => by simp⟩

/-- Precomposition with the structure map keeps finiteness of the order. -/
theorem comp_algebraMap_mem_operators {P : S →ₗ[k] N} (hP : P ∈ operators k S N) :
    restrictOperator k R S N P ∈ operators k R N := by
  obtain ⟨n, hn⟩ := (mem_operators k S N).1 hP
  exact operatorsLE_le k R N n (comp_algebraMap_mem_operatorsLE hn)

variable [Algebra.FormallyEtale R S]

/-- An operator of order at most `n` extends uniquely, with the same order, along a formally
étale map. -/
theorem restrictOperator_bijOn (n : ℕ) :
    Set.BijOn (restrictOperator k R S N) (operatorsLE k S N n : Set (S →ₗ[k] N))
      (operatorsLE k R N n : Set (R →ₗ[k] N)) := by
  let e := PrincipalParts.baseChangeEquiv k R S n
  let r : (PrincipalParts k S n →ₗ[S] N) → (PrincipalParts k R n →ₗ[R] N) := fun φ =>
    (φ.restrictScalars R).comp (PrincipalParts.map k R S n).toLinearMap
  have hr : ∀ φ, r φ = (LinearMap.liftBaseChangeEquiv S).symm (φ.comp e.toLinearMap) := by
    intro φ
    refine LinearMap.ext fun x => ?_
    simp [r, e, PrincipalParts.baseChangeEquiv]
  have hcompat : ∀ φ, restrictOperator k R S N (restrictSecond n φ) = restrictSecond n (r φ) :=
    fun φ => LinearMap.ext fun x => by simp [r]
  refine ⟨fun P hP => comp_algebraMap_mem_operatorsLE hP, fun P hP Q hQ hPQ => ?_, fun P hP => ?_⟩
  · rw [SetLike.mem_coe, ← (restrictSecond_bijOn n).2] at hP hQ
    obtain ⟨φ, rfl⟩ := hP
    obtain ⟨ψ, rfl⟩ := hQ
    rw [hcompat, hcompat] at hPQ
    have := (restrictSecond_bijOn n).1 hPQ
    rw [hr, hr] at this
    refine congrArg _ (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := e.surjective x
    exact DFunLike.congr_fun ((LinearMap.liftBaseChangeEquiv S).symm.injective this) y
  · rw [SetLike.mem_coe, ← (restrictSecond_bijOn n).2] at hP
    obtain ⟨φ, rfl⟩ := hP
    refine ⟨restrictSecond n ((LinearMap.liftBaseChangeEquiv S φ).comp e.symm.toLinearMap), ?_, ?_⟩
    · rw [SetLike.mem_coe, ← (restrictSecond_bijOn n).2]
      exact ⟨_, rfl⟩
    · rw [hcompat, hr]
      congr 1
      rw [LinearEquiv.symm_apply_eq]
      refine LinearMap.ext fun x => ?_
      simp

/-- An operator of finite order extends uniquely along a formally étale map. -/
theorem restrictOperator_bijOn_operators :
    Set.BijOn (restrictOperator k R S N) (operators k S N : Set (S →ₗ[k] N))
      (operators k R N : Set (R →ₗ[k] N)) := by
  refine ⟨fun P hP => comp_algebraMap_mem_operators hP, fun P hP Q hQ hPQ => ?_, fun P hP => ?_⟩
  · obtain ⟨a, ha⟩ := (mem_operators k S N).1 hP
    obtain ⟨b, hb⟩ := (mem_operators k S N).1 hQ
    exact (restrictOperator_bijOn (max a b)).injOn (ha.mono (le_max_left a b))
      (hb.mono (le_max_right a b)) hPQ
  · obtain ⟨n, hn⟩ := (mem_operators k R N).1 hP
    obtain ⟨Q, hQ, hQP⟩ := (restrictOperator_bijOn (R := R) (S := S) (N := N) n).surjOn hn
    exact ⟨Q, operatorsLE_le k S N n hQ, hQP⟩

end Restriction

end SatakePackage.DerivedGeometry.SmoothCrystals
