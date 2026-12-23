import Canon.Lemmas.ClassicalLanglands.Bundle.Pencil.Converse
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.Amplitude

/-!
# Maps of projective modules that are injective on fibres

A map of finitely generated projective modules that is injective modulo every maximal ideal has a
retraction, and then its cokernel is projective.

## Main results

* `StatementNotions.exists_retraction_of_forall_mem_smul_top`.
* `StatementNotions.projective_quotient_range_of_retraction`.
-/

open TensorProduct

namespace StatementNotions

variable {R : Type*} [CommRing R] {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q]
  [Module R Q]

/-- An element vanishes modulo an ideal exactly when it is a combination with coefficients in the
ideal. -/
theorem one_tmul_eq_zero_iff_mem_smul_top (I : Ideal R) (x : P) :
    (1 : R ⧸ I) ⊗ₜ[R] x = 0 ↔ x ∈ I • (⊤ : Submodule R P) := by
  rw [← (TensorProduct.quotTensorEquivQuotSMul P I).map_eq_zero_iff,
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.mk_eq_zero]

/-- A map of projective modules that is injective modulo every maximal ideal has a retraction. -/
theorem exists_retraction_of_forall_mem_smul_top [Module.Finite R P] [Module.Projective R P]
    [Module.Projective R Q] (δ : P →ₗ[R] Q)
    (h : ∀ m : Ideal R, m.IsMaximal → ∀ z, δ z ∈ m • (⊤ : Submodule R Q) →
      z ∈ m • (⊤ : Submodule R P)) : ∃ r : Q →ₗ[R] P, r ∘ₗ δ = LinearMap.id := by
  refine Module.exists_retraction_of_forall_maximal δ fun m hm ↦ ?_
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  obtain ⟨p, rfl⟩ := TensorProduct.mk_surjective R P (R ⧸ m) Ideal.Quotient.mk_surjective z
  exact (one_tmul_eq_zero_iff_mem_smul_top m p).2
    (h m hm p ((one_tmul_eq_zero_iff_mem_smul_top m _).1 hz))

/-- The cokernel of a map with a retraction to a projective module is projective. -/
theorem projective_quotient_range_of_retraction [Module.Projective R Q] {δ : P →ₗ[R] Q}
    {r : Q →ₗ[R] P} (hr : r ∘ₗ δ = LinearMap.id) :
    Module.Projective R (Q ⧸ LinearMap.range δ) := by
  refine .of_split ((LinearMap.range δ).liftQ (LinearMap.id - δ ∘ₗ r) ?_) (LinearMap.range δ).mkQ ?_
  · rintro _ ⟨p, rfl⟩
    have h1 : r (δ p) = p := LinearMap.congr_fun hr p
    simp [h1]
  · ext q
    simp

end StatementNotions
