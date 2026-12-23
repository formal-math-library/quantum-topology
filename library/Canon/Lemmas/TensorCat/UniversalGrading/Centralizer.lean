/-
The adjoint part and the pointed part of a non-degenerate braided fusion category.
-/
import Canon.Lemmas.TensorCat.AdjointCentralizer
import Canon.Lemmas.TensorCat.UniversalGrading

/-!
# The adjoint part and the pointed part centralize each other

Let `C` be a braided fusion category with trivial Müger centre over an algebraically closed
field of characteristic zero.

* `TensorCat.centralizer_adjointPart`: the centralizer of the adjoint part is the maximal
  pointed subcategory.
* `TensorCat.centralizer_maximalPointedSubcategory`: the centralizer of the maximal pointed
  subcategory is the adjoint part.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- The centralizer of the maximal pointed subcategory is the adjoint part, and conversely. -/
private theorem centralizer_aux (hC : HasTrivialMugerCenter C) :
    centralizer (maximalPointedSubcategory k C) = adjointPart k C ∧
      centralizer (adjointPart k C) = maximalPointedSubcategory k C := by
  let S : ObjectProperty C := fun Z =>
    ∃ (Y Y' : C) (_ : ExactPairing Y Y'), Simple Y ∧ Nonempty (Z ≅ Y ⊗ Y')
  have hS : ∀ Y : C, Simple Y → ∃ (Y' : C) (_ : ExactPairing Y Y'), S (Y ⊗ Y') := fun Y hY => by
    obtain ⟨Y', ⟨p⟩⟩ := IsMultitensor.exists_rightDual k Y
    exact ⟨Y', p, Y, Y', p, hY, ⟨Iso.refl _⟩⟩
  have hclosure : fusionClosure k S = adjointPart k C := by
    have := isThickMonoidal_adjointPart k (C := C)
    refine fusionClosure_eq_adjointPart k S ?_ fun a P _ hP => ?_
    · rintro Z ⟨Y, Y', _, hY, ⟨e⟩⟩
      exact IsThickMonoidal.prop_of_iso _ e.symm (adjointPart_tensor_of_exactPairing k Y Y')
    · obtain ⟨q⟩ := SimpleClass.nonempty_exactPairing_out_dual k a
      exact hP _ ⟨_, _, q, inferInstance, ⟨Iso.refl _⟩⟩
  rw [← hclosure]
  exact centralizer_maximalPointedSubcategory_of_adjointGenerators k hC hS fun _ h => h

/-- **The centralizer of the pointed part is the adjoint part**, in a non-degenerate braided
fusion category. -/
theorem centralizer_maximalPointedSubcategory (hC : HasTrivialMugerCenter C) :
    centralizer (maximalPointedSubcategory k C) = adjointPart k C :=
  (centralizer_aux k hC).1

/-- **The centralizer of the adjoint part is the pointed part**, in a non-degenerate braided
fusion category. -/
theorem centralizer_adjointPart (hC : HasTrivialMugerCenter C) :
    centralizer (adjointPart k C) = maximalPointedSubcategory k C :=
  (centralizer_aux k hC).2

end TensorCat
