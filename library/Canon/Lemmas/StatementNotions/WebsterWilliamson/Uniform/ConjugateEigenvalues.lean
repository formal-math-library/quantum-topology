import Canon.AlgebraicGeometry.WeilConjectures.Weight
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Integral

/-!
# The conjugates of an eigenvalue

Let `T` be an endomorphism of a module over a ring `O`, and `α` an eigenvalue of `T` in a field `A`
that is algebraic over `O`. The minimal polynomial of `α` kills an element of the module, not only a
vector with coefficients in `A`, and its other roots are Weil numbers of the same weights.

## Main results

* `WebsterWilliamson.exists_aeval_eq_zero_of_hasEigenvalue`: the polynomial and the element.
-/

open Polynomial TensorProduct

namespace WebsterWilliamson

/-- If an endomorphism of a module has the eigenvalue `α` after an extension of scalars, then a
polynomial whose roots are conjugate to `α` kills an element of the module. -/
theorem exists_aeval_eq_zero_of_hasEigenvalue {O A : Type} [CommRing O] [Field A] [CharZero A]
    [Algebra O A] [FaithfulSMul O A] [Algebra.IsAlgebraic O A] [Module.Flat O A] {X : Type*}
    [AddCommGroup X] [Module O X] {T : Module.End O X} {α : A}
    (hα : Module.End.HasEigenvalue (T.baseChange A) α) :
    ∃ (p : A[X]) (x : X), p ≠ 0 ∧ (1 : A) ⊗ₜ[O] x ≠ 0 ∧ aeval (T.baseChange A) p (1 ⊗ₜ x) = 0 ∧
      ∀ β, p.IsRoot β → ∀ q u, IsWeilNumber q u β → IsWeilNumber q u α := by
  have := IsDomain.of_faithfulSMul O A
  let K := FractionRing O
  let : Algebra K A := FractionRing.liftAlgebra O A
  have : CharZero K := (algebraMap K A).charZero
  have : Algebra.IsAlgebraic K A :=
    IsFractionRing.comap_isAlgebraic_iff.1 ‹Algebra.IsAlgebraic O A›
  have hi : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  let m := IsLocalization.integerNormalization (nonZeroDivisors O) (minpoly K α)
  obtain ⟨c, hc₀, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors O) (minpoly K α)
  have hm₀ : aeval α m = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval K α)
  have hm (y : A ⊗[O] X) : aeval (T.baseChange A) (m.map (algebraMap O A)) y =
      (aeval T m).baseChange A y := by
    rw [aeval_map_algebraMap]
    exact congr($(aeval_algHom_apply (Module.End.baseChangeHom O A X) T m) y)
  obtain ⟨y, hy, hy₀⟩ := hα.exists_hasEigenvector
  have h₁ : (aeval T m).baseChange A y = 0 := by
    rw [← hm, Module.End.aeval_apply_of_hasEigenvector ⟨hy, hy₀⟩, eval_map_algebraMap, hm₀,
      zero_smul]
  have h₂ : ∃ x, aeval T m x = 0 ∧ (1 : A) ⊗ₜ[O] x ≠ 0 := by
    by_contra! h
    obtain ⟨z, rfl⟩ := (Module.Flat.lTensor_exact A (LinearMap.exact_subtype_ker_map _) y).1 h₁
    refine hy₀ ?_
    clear hy hy₀ h₁
    induction z with
    | zero => exact map_zero _
    | add z w hz hw => rw [map_add, hz, hw, add_zero]
    | tmul a x =>
      rw [LinearMap.lTensor_tmul, ← mul_one a, ← smul_eq_mul, ← smul_tmul', Submodule.subtype_apply,
        h _ x.2, smul_zero]
  obtain ⟨x, hx, hx₀⟩ := h₂
  refine ⟨m.map (algebraMap O A), x, ?_, hx₀, ?_, fun β hβ q u h ↦ ?_⟩
  · exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective O A)).2
      ((IsLocalization.integerNormalization_eq_zero_iff le_rfl _).not.2 (minpoly.ne_zero hi))
  · rw [hm, LinearMap.baseChange_tmul, hx, tmul_zero]
  rw [IsRoot, eval_map_algebraMap] at hβ
  have hβ' : aeval β (minpoly K α) = 0 := by
    rw [← aeval_map_algebraMap K β m, hc, ← algebraMap_smul K c, map_smul] at hβ
    exact (smul_eq_zero.1 hβ).resolve_left
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc₀)
  have h' := ((isConjRoot_of_aeval_eq_zero hi hβ').symm).of_isScalarTower (K := ℚ) h.1.isIntegral
  exact ⟨(h'.isIntegral h.1.isIntegral).isAlgebraic, fun z hz ↦ h.2 z ((isConjRoot_def.1 h') ▸ hz)⟩

end WebsterWilliamson
