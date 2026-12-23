/-
Left duals of projective objects.
-/
import Canon.Lemmas.TensorCat.DualProjective

/-!
# Left duals of projective objects

## Main results

* `TensorCat.projective_of_exactPairing_left`: a left dual of a projective object is
  projective.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Opposite

universe v u v₁ u₁ v₂ u₂

section Dual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A left dual of a projective object is projective: in a monoidal category in which every
object has a left dual, if `Q` is a left dual of a projective object `P` and `P` has a right
dual, then `Q` is projective. A morphism from `Q` to `Z'` is a morphism from the unit object
to `Z' ⊗ P`, which lifts along an epimorphism `Z ⊗ P ⟶ Z' ⊗ P` because the object `Z' ⊗ P` is
projective. -/
theorem projective_of_exactPairing_left (P Q : C) [Projective P] [ExactPairing Q P]
    (hr : ∃ X : C, Nonempty (ExactPairing P X))
    (hl : ∀ Z : C, ∃ Z' : C, Nonempty (ExactPairing Z' Z)) : Projective Q := by
  refine ⟨fun {E Z'} f e _ => ?_⟩
  obtain ⟨W, ⟨_⟩⟩ := hl Z'
  obtain ⟨W', ⟨_⟩⟩ := hl W
  obtain ⟨X, ⟨_⟩⟩ := hr
  have : Projective (Z' ⊗ P) := by
    have := Functor.preservesEpimorphisms_of_adjunction (tensorLeftAdjunction W' W)
    exact (tensorLeftAdjunction W Z').map_projective P inferInstance
  have := epi_whiskerRight_of_exactPairing P X e
  refine ⟨(λ_ Q).inv ≫ (tensorRightHomEquiv (𝟙_ C) Q P E).symm
    (tensorRightHomEquiv (𝟙_ C) Q P Z' ((λ_ Q).hom ≫ f) ≫
      Projective.factorThru (𝟙 (Z' ⊗ P)) (e ▷ P)), ?_⟩
  have h := tensorRightHomEquiv_naturality (X := 𝟙_ C) (Y := Q) (Y' := P)
    ((tensorRightHomEquiv (𝟙_ C) Q P E).symm
      (tensorRightHomEquiv (𝟙_ C) Q P Z' ((λ_ Q).hom ≫ f) ≫
        Projective.factorThru (𝟙 (Z' ⊗ P)) (e ▷ P))) e
  rw [Equiv.apply_symm_apply, Category.assoc, Projective.factorThru_comp, Category.comp_id,
    Equiv.apply_eq_iff_eq] at h
  rw [Category.assoc, h, Iso.inv_hom_id_assoc]

end Dual

end TensorCat
