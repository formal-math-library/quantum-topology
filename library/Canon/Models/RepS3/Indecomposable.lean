import Canon.Lemmas.RepS3.Dimension
import Canon.Lemmas.RepS3.Semisimple

universe w v u

namespace CategoryTheory.RepS3

open MonoidalCategory Limits Module

section Indec

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- `X` is indecomposable: nonzero, and its only idempotent endomorphisms are `0` and `𝟙` (the
idempotent form; Mathlib's `Indecomposable` is the biproduct form). -/
def IsIndec (X : C) : Prop := ¬ IsZero X ∧ ∀ p : X ⟶ X, p ≫ p = p → p = 0 ∨ p = 𝟙 X

/-- An indecomposable object is isomorphic to one summand of a finite biproduct decomposition. -/
theorem IsIndec.exists_iso {X : C} (hX : IsIndec X) {J : Type w} [Finite J] (Y : J → C)
    [HasBiproduct Y] (e : X ≅ ⨁ Y) : ∃ j, Nonempty (X ≅ Y j) := by
  have := Fintype.ofFinite J
  let p : J → (X ⟶ X) := fun j => e.hom ≫ biproduct.π Y j ≫ biproduct.ι Y j ≫ e.inv
  have hp : ∀ j, p j ≫ p j = p j := fun j => by simp [p]
  by_cases h : ∃ j, p j = 𝟙 X
  · obtain ⟨j, hj⟩ := h
    exact ⟨j, ⟨Iso.mk (e.hom ≫ biproduct.π Y j) (biproduct.ι Y j ≫ e.inv)
      (by simpa [p] using hj) (by simp)⟩⟩
  · push Not at h
    have h0 : ∀ j, p j = 0 := fun j => (hX.2 _ (hp j)).resolve_right (h j)
    have hπ : ∀ j, e.hom ≫ biproduct.π Y j = 0 := fun j => by
      simpa [p] using congrArg (· ≫ e.hom ≫ biproduct.π Y j) (h0 j)
    exact (hX.1 ((IsZero.iff_id_eq_zero X).2 (by
      rw [← e.hom_inv_id, biproduct.hom_ext (e.hom) 0 fun j => by simpa using hπ j,
        Limits.zero_comp]))).elim

/-- Simple objects are indecomposable. -/
theorem isIndec_of_simple [HasKernels C] {X : C} (hX : Simple X) : IsIndec X :=
  ⟨Simple.not_isZero X, fun p hp => by
    by_cases h0 : p = 0
    · exact Or.inl h0
    · have := isIso_of_hom_simple h0
      exact Or.inr ((cancel_epi p).1 (hp.trans (Category.comp_id p).symm))⟩

end Indec

/-- Each of `𝟙, sgn, std` admits a nonzero map `Xᵢ ⟶ std ⊗ std`. The statement gives only
existence (positive hom dimension), not multiplicity one. -/
theorem exists_hom_std_tensor_std_ne_zero (i : Fin 3) :
    ∃ f : simples i ⟶ simples 2 ⊗ simples 2, f ≠ 0 :=
  Module.finrank_pos_iff_exists_ne_zero.1 (by rw [finrank_hom_tensor]; fin_cases i <;> decide)

/-- `std` is not isomorphic to `𝟙`. -/
theorem not_iso_tensorUnit_std : ¬ Nonempty (simples 2 ≅ 𝟙_ RepS3) :=
  not_iso_simples (i := 2) (j := 0) (by decide)

/-- `std` is indecomposable (it is simple). -/
theorem isIndec_std : IsIndec (simples 2) :=
  isIndec_of_simple (simple_simples 2)

end CategoryTheory.RepS3
