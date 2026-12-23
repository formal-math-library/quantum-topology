import Mathlib.Algebra.Polynomial.Module.TensorProduct
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Endomorphisms of polynomial modules with finite dimensional cokernel

For a finite dimensional space `V` an endomorphism of `V[X]`, that is of `ℕ →₀ V` commuting with
the shift of degrees, whose cokernel is finite dimensional is injective: both are free of the same
finite rank over `k[X]`, and the cokernel is a torsion module.
-/

noncomputable section

namespace Canon

open Polynomial

universe u v

variable {k : Type u} {V : Type v} [Field k] [AddCommGroup V] [Module k V]

/-- An endomorphism of a free module of finite rank with torsion cokernel is injective. -/
lemma injective_of_isTorsion_quotient_range {R M : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (ψ : M →ₗ[R] M) (hψ : Module.IsTorsion R (M ⧸ LinearMap.range ψ)) : Function.Injective ψ := by
  have h0 := hψ.finrank_eq_zero
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range ψ)
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.ker ψ)
  rw [ψ.quotKerEquivRange.finrank_eq] at h2
  have h3 : Module.finrank R (LinearMap.ker ψ) = 0 := by omega
  have := (Module.finrank_eq_zero_iff_of_free R (LinearMap.ker ψ)).1 h3
  exact LinearMap.ker_eq_bot.1 (Submodule.eq_bot_of_subsingleton)

/-- An endomorphism of `ℕ →₀ V` that commutes with the shift of degrees and has finite dimensional
cokernel is injective. -/
theorem injective_of_commute_shift [FiniteDimensional k V] (φ : (ℕ →₀ V) →ₗ[k] (ℕ →₀ V))
    (hφ : ∀ f, φ (Finsupp.mapDomain Nat.succ f) = Finsupp.mapDomain Nat.succ (φ f))
    (hq : FiniteDimensional k ((ℕ →₀ V) ⧸ LinearMap.range φ)) : Function.Injective φ := by
  let e := PolynomialModule.coeffLinearEquiv k k (M := V)
  let φ' : PolynomialModule k V →ₗ[k] PolynomialModule k V :=
    (e.symm : (ℕ →₀ V) →ₗ[k] _) ∘ₗ φ ∘ₗ (e : _ →ₗ[k] (ℕ →₀ V))
  have hX : ∀ m, φ' ((X : k[X]) • m) = (X : k[X]) • φ' m := fun m => by
    rw [PolynomialModule.smul_def, PolynomialModule.smul_def, aeval_X]
    simp only [φ', e, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      Finsupp.lmapDomain_apply, hφ]
  let ψ : PolynomialModule k V →ₗ[k[X]] PolynomialModule k V :=
    { toFun := φ'
      map_add' := φ'.map_add
      map_smul' := fun p m => by
        induction p using Polynomial.induction_on generalizing m with
        | C r => rw [RingHom.id_apply, C_eq_algebraMap, algebraMap_smul, algebraMap_smul, map_smul]
        | add p q hp hq => simp_all [add_smul]
        | monomial n r ih =>
          simp only [RingHom.id_apply] at ih ⊢
          rw [pow_succ, ← mul_assoc, mul_smul, ih, hX, ← mul_smul] }
  have : Module.Free k[X] (PolynomialModule k V) :=
    Module.Free.of_equiv (PolynomialModule.polynomialTensorProductLEquivPolynomialModule k V)
  have : Module.Finite k[X] (PolynomialModule k V) :=
    Module.Finite.equiv (PolynomialModule.polynomialTensorProductLEquivPolynomialModule k V)
  suffices hψ : Function.Injective ψ by
    intro f g hfg
    exact e.symm.injective (hψ (show φ' (e.symm f) = φ' (e.symm g) by simp [φ', hfg]))
  refine injective_of_isTorsion_quotient_range ψ ?_
  have hfin : FiniteDimensional k (PolynomialModule k V ⧸ (LinearMap.range ψ).restrictScalars k) :=
    LinearEquiv.finiteDimensional (Submodule.Quotient.equiv (LinearMap.range φ)
      ((LinearMap.range ψ).restrictScalars k) e.symm (by
        ext m
        simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.restrictScalars_mem]
        constructor
        · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
          exact ⟨e.symm f, by simp [ψ, φ']⟩
        · rintro ⟨y, rfl⟩
          exact ⟨φ (e y), ⟨e y, rfl⟩, rfl⟩))
  intro q
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  let g : k[X] →ₗ[k] PolynomialModule k V ⧸ (LinearMap.range ψ).restrictScalars k :=
    (Submodule.mkQ _) ∘ₗ (LinearMap.toSpanSingleton k[X] _ m).restrictScalars k
  have hg : ¬Function.Injective g := fun hinj =>
    Polynomial.not_finite (R := k) (Module.Finite.of_injective g hinj)
  rw [← LinearMap.ker_eq_bot, ← ne_eq, Submodule.ne_bot_iff] at hg
  obtain ⟨p, hp, hp0⟩ := hg
  refine ⟨⟨p, mem_nonZeroDivisors_iff_ne_zero.2 hp0⟩, ?_⟩
  show p • (Submodule.Quotient.mk m : PolynomialModule k V ⧸ LinearMap.range ψ) = 0
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  simpa [g] using hp

end Canon

end
