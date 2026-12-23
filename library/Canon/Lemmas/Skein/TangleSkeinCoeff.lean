/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.TangleDisjointSum
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Skein modules under an extension of the coefficients

Let the ring `R'` be an algebra over `R` with an `R`-linear retraction to `R`.  Two tangles which
have the same class in the skein module over `R'` have the same class in the skein module over
`R`.  This applies to the extension by a square root of a unit.

## Main statements

* `Skein.TangleSkein.mk_eq_mk_algebraMap_iff`: equality of classes over the two rings.
* `Skein.exists_sq_eq_algebraMap`: the extension by a square root of a unit.
-/

open scoped Manifold ContDiff TensorProduct
open Set

universe u

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (X : Set S) (L : Type*) {R : Type*} [CommRing R]

/-- **Equality of classes under an extension of the coefficients.**  Let the ring `R'` be an
algebra over `R` with an `R`-linear retraction to `R`, for instance free with `1` in a basis.
Two tangles have the same class over `R'` exactly when they have the same class over `R`. -/
theorem TangleSkein.mk_eq_mk_algebraMap_iff {R' : Type*} [CommRing R'] [Algebra R R']
    (ρ : R' →ₗ[R] R) (hρ : ρ 1 = 1) {A : Rˣ} {A' : R'ˣ} (hA : (A' : R') = algebraMap R R' A)
    (T T' : StatedTangle I X L) :
    TangleSkein.mk o X L R' A' T = TangleSkein.mk o X L R' A' T' ↔
      TangleSkein.mk o X L R A T = TangleSkein.mk o X L R A T' := by
  have hA' : ((A'⁻¹ : R'ˣ) : R') = algebraMap R R' ((A⁻¹ : Rˣ) : R) := by
    have h1 : A' = Units.map (algebraMap R R' : R →* R') A := Units.ext hA
    rw [h1]
    rfl
  constructor
  · intro h
    have key : ∀ (c : R) (m : TangleSkein o X L R A),
        (1 : R') ⊗ₜ[R] (c • m) = algebraMap R R' c • ((1 : R') ⊗ₜ[R] m) := fun c m => by
      rw [algebraMap_smul, TensorProduct.tmul_smul]
    obtain ⟨F, hF⟩ := TangleSkein.exists_linearMap_of_relations o X L R' A'
      (fun T => (1 : R') ⊗ₜ[R] TangleSkein.mk o X L R A T)
      (fun T T' h => by rw [TangleSkein.mk_eq_of_isotopicB o X L R A h])
      (fun Tp TA TB h => by
        rw [TangleSkein.mk_of_isSkeinTriple o X L R A h, TensorProduct.tmul_add, key, key, hA,
          hA'])
      fun T T' h => by
        rw [TangleSkein.mk_of_isTrivialLoopUnion o X L R A h, TensorProduct.tmul_neg, key, hA,
          hA', map_add, map_mul, map_mul]
    have h1 := congrArg F h
    rw [hF, hF] at h1
    have h2 := congrArg ((TensorProduct.lid R (TangleSkein o X L R A)).toLinearMap ∘ₗ
      ρ.rTensor (TangleSkein o X L R A)) h1
    simpa [hρ] using h2
  · intro h
    let : Module R (TangleSkein o X L R' A') := Module.compHom _ (algebraMap R R')
    have key : ∀ (c : R) (m : TangleSkein o X L R' A'), c • m = algebraMap R R' c • m :=
      fun c m => rfl
    obtain ⟨F, hF⟩ := TangleSkein.exists_linearMap_of_relations o X L R A
      (fun T => TangleSkein.mk o X L R' A' T)
      (fun T T' h => TangleSkein.mk_eq_of_isotopicB o X L R' A' h)
      (fun Tp TA TB h => by
        rw [TangleSkein.mk_of_isSkeinTriple o X L R' A' h, key, key, hA, hA'])
      fun T T' h => by
        rw [TangleSkein.mk_of_isTrivialLoopUnion o X L R' A' h, key, map_add, map_mul, map_mul,
          hA, hA']
    rw [← hF, ← hF, h]

/-- Every unit of a commutative ring has a square root in an extension with a linear retraction. -/
theorem exists_sq_eq_algebraMap {R : Type u} [CommRing R] (A : Rˣ) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (ρ : R' →ₗ[R] R) (r : R'ˣ), ρ 1 = 1 ∧
      ((r ^ 2 : R'ˣ) : R') = algebraMap R R' A := by
  refine ⟨QuadraticAlgebra R (A : R) 0, inferInstance, inferInstance, QuadraticAlgebra.reₗ _ _,
    ⟨⟨0, 1⟩, ⟨0, ((A⁻¹ : Rˣ) : R)⟩, ?_, ?_⟩, rfl, ?_⟩
  · ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  · ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  · rw [Units.val_pow_eq_pow_val, pow_two]
    ext <;> simp

end Skein
