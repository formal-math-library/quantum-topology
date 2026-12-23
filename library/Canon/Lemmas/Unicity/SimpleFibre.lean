import Canon.Lemmas.Unicity.DimBound
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Modules over a simple Artinian quotient

Let `I` be a two-sided ideal of a ring `R` such that `R ⧸ I` is a simple Artinian ring. Then the
`R`-modules killed by `I` are semisimple and the simple ones among them are all isomorphic.
If `R` is an algebra over an algebraically closed field `k` and `R ⧸ I` is simple, the square
of the dimension of a finite-dimensional simple module killed by `I` is the dimension of
`R ⧸ I` over `k`.
-/

namespace Unicity

section Ring

variable {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] [IsSimpleRing (R ⧸ I)]
  [IsArtinianRing (R ⧸ I)]

/-- Every module killed by a two-sided ideal with simple Artinian quotient is semisimple. -/
theorem isSemisimpleModule_of_isSimpleRing_quotient {M : Type*} [AddCommGroup M] [Module R M]
    (hM : ∀ a ∈ I, ∀ m : M, a • m = 0) : IsSemisimpleModule R M := by
  have htor : Module.IsTorsionBySet R M (I : Set R) := fun m a => hM a.1 a.2 m
  let _ := htor.module
  exact htor.isSemisimpleModule_iff.mp inferInstance

/-- Any two simple modules killed by a two-sided ideal with simple Artinian quotient are
isomorphic. -/
theorem nonempty_linearEquiv_of_isSimpleRing_quotient {M M' : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] [IsSimpleModule R M] [IsSimpleModule R M']
    (hM : ∀ a ∈ I, ∀ m : M, a • m = 0) (hM' : ∀ a ∈ I, ∀ m : M', a • m = 0) :
    Nonempty (M ≃ₗ[R] M') := by
  have htor : Module.IsTorsionBySet R M (I : Set R) := fun m a => hM a.1 a.2 m
  have htor' : Module.IsTorsionBySet R M' (I : Set R) := fun m a => hM' a.1 a.2 m
  let _ := htor.module
  let _ := htor'.module
  have hs : IsSimpleModule (R ⧸ I) M :=
    (htor.semilinearMap.isSimpleModule_iff_of_bijective Function.bijective_id).mp inferInstance
  have hs' : IsSimpleModule (R ⧸ I) M' :=
    (htor'.semilinearMap.isSimpleModule_iff_of_bijective Function.bijective_id).mp inferInstance
  -- both are simple submodules of the product, which is isotypic
  let e₁ : M ≃ₗ[R ⧸ I] LinearMap.range (LinearMap.inl (R ⧸ I) M M') :=
    LinearEquiv.ofInjective _ LinearMap.inl_injective
  let e₂ : M' ≃ₗ[R ⧸ I] LinearMap.range (LinearMap.inr (R ⧸ I) M M') :=
    LinearEquiv.ofInjective _ LinearMap.inr_injective
  have h₁ : IsSimpleModule (R ⧸ I) (LinearMap.range (LinearMap.inl (R ⧸ I) M M')) :=
    IsSimpleModule.congr e₁.symm
  have h₂ : IsSimpleModule (R ⧸ I) (LinearMap.range (LinearMap.inr (R ⧸ I) M M')) :=
    IsSimpleModule.congr e₂.symm
  obtain ⟨e⟩ := IsSimpleRing.isIsotypic (R ⧸ I) (M × M')
    (LinearMap.range (LinearMap.inr (R ⧸ I) M M'))
    (LinearMap.range (LinearMap.inl (R ⧸ I) M M'))
  let f : M ≃ₗ[R ⧸ I] M' := e₁.trans (e.trans e₂.symm)
  exact ⟨{ toFun := f
           invFun := f.symm
           left_inv := f.left_inv
           right_inv := f.right_inv
           map_add' := f.map_add
           map_smul' := fun r m => f.map_smul (Ideal.Quotient.mk I r) m }⟩

end Ring

section Algebra

variable (k : Type*) {R : Type*} [Field k] [IsAlgClosed k] [Ring R] [Algebra k R] (I : Ideal R)
  [I.IsTwoSided] [IsSimpleRing (R ⧸ I)]

/-- Over an algebraically closed field, a finite-dimensional simple module killed by a
two-sided ideal `I` with `R ⧸ I` simple has the square of its dimension equal to the dimension
of `R ⧸ I`. -/
theorem finrank_sq_eq_finrank_quotient_of_isSimpleRing {M : Type*} [AddCommGroup M]
    [Module k M] [Module R M] [IsScalarTower k R M] [IsSimpleModule R M] [FiniteDimensional k M]
    (hM : ∀ a ∈ I, ∀ m : M, a • m = 0) :
    Module.finrank k M ^ 2 = Module.finrank k (R ⧸ I) := by
  have htor : Module.IsTorsionBySet R M (I : Set R) := fun m a => hM a.1 a.2 m
  let _ := htor.module
  have hs : IsSimpleModule (R ⧸ I) M :=
    (htor.semilinearMap.isSimpleModule_iff_of_bijective Function.bijective_id).mp inferInstance
  have : Nontrivial M := IsSimpleModule.nontrivial R M
  let φ : (R ⧸ I) →ₐ[k] Module.End k M := Algebra.lsmul k k M
  have hsurj : Function.Surjective φ := lsmul_surjective k
  have hinj : Function.Injective φ := (φ : (R ⧸ I) →+* Module.End k M).injective
  have e : (R ⧸ I) ≃ₗ[k] Module.End k M :=
    LinearEquiv.ofBijective φ.toLinearMap ⟨hinj, hsurj⟩
  rw [e.finrank_eq, Module.finrank_linearMap, sq]

end Algebra

end Unicity
