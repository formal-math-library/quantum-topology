import Mathlib.Algebra.Squarefree.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.Unramified.Field

/-!
# Squarefree elements in flat unramified extensions

Let `R` be flat, unramified and essentially of finite type over a factorial ring `A`. A squarefree
element of `A` stays squarefree in `R`: modulo a prime element of `A` the ring `R` is reduced.

## Main results

* `StatementNotions.GenusOne.squarefree_algebraMap`
-/

open TensorProduct

namespace StatementNotions.GenusOne

/-- The kernel of `R → F ⊗ R` for an algebra `F` that contains the quotient by an element. -/
private theorem one_tmul_eq_zero_iff {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    [Module.Flat A R] {p : A} (F : Type*) [CommRing F] [Algebra A F]
    [Algebra (A ⧸ Ideal.span {p}) F] [IsScalarTower A (A ⧸ Ideal.span {p}) F]
    (hF : Function.Injective (algebraMap (A ⧸ Ideal.span {p}) F)) (z : R) :
    (1 ⊗ₜ z : F ⊗[A] R) = 0 ↔ algebraMap A R p ∣ z := by
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := R)
    (IsScalarTower.toAlgHom A (A ⧸ Ideal.span {p}) F).toLinearMap hF
  rw [show (1 ⊗ₜ z : F ⊗[A] R) = LinearMap.rTensor R
      (IsScalarTower.toAlgHom A (A ⧸ Ideal.span {p}) F).toLinearMap (1 ⊗ₜ z) by simp,
    map_eq_zero_iff _ hinj, ← (quotTensorEquivQuotSMul R (Ideal.span {p})).map_eq_zero_iff,
    quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.mk_eq_zero,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp [dvd_def, Algebra.smul_def, eq_comm]

/-- **Squarefree elements stay squarefree in flat unramified extensions.** -/
theorem squarefree_algebraMap {A R : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing R] [IsDomain R] [Algebra A R] [Module.Flat A R] [Algebra.EssFiniteType A R]
    [Algebra.FormallyUnramified A R] {δ : A} (hδ : Squarefree δ) (h0 : algebraMap A R δ ≠ 0) :
    Squarefree (algebraMap A R δ) := by
  have key (δ : A) (hδ : Squarefree δ) (z : R) (hz : algebraMap A R δ ∣ z ^ 2) :
      algebraMap A R δ ∣ z := by
    induction δ using UniqueFactorizationMonoid.induction_on_prime generalizing z with
    | h₁ => exact absurd hδ not_squarefree_zero
    | h₂ x hx => exact (hx.map (algebraMap A R)).dvd
    | h₃ a p ha hp ih =>
      have hpa : ¬ p ∣ a := fun h => hp.not_isUnit (hδ p (mul_dvd_mul_left p h))
      have : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
      let F := FractionRing (A ⧸ Ideal.span {p})
      have hF (z : R) := one_tmul_eq_zero_iff (R := R) (p := p) F (IsFractionRing.injective _ F) z
      have : IsReduced (F ⊗[A] R) := Algebra.FormallyUnramified.isReduced_of_field F _
      rw [map_mul] at hz ⊢
      obtain ⟨w, rfl⟩ := ih (hδ.of_mul_right) z (dvd_of_mul_left_dvd hz)
      refine mul_comm (algebraMap A R a) _ ▸ mul_dvd_mul_left _ ((hF w).1 ?_)
      have ha' : algebraMap A F a ≠ 0 := by
        rwa [IsScalarTower.algebraMap_apply A (A ⧸ Ideal.span {p}) F, Ne,
          map_eq_zero_iff _ (IsFractionRing.injective _ F), Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine (smul_eq_zero.1 (?_ : algebraMap A F a • (1 ⊗ₜ w : F ⊗[A] R) = 0)).resolve_left ha'
      rw [algebraMap_smul, ← TensorProduct.tmul_smul, Algebra.smul_def]
      refine pow_eq_zero_iff two_ne_zero |>.1 ?_
      rw [Algebra.TensorProduct.tmul_pow, one_pow]
      exact (hF _).2 (dvd_of_mul_right_dvd hz)
  intro x ⟨c, hc⟩
  obtain ⟨d, hd⟩ := key δ hδ (x * c) ⟨c, by rw [hc]; ring⟩
  rw [hc] at hd h0
  have hxc : x * c ≠ 0 := right_ne_zero_of_mul (mul_assoc x x c ▸ h0)
  exact IsUnit.of_mul_eq_one d (mul_left_cancel₀ hxc (by linear_combination -hd))

end StatementNotions.GenusOne
