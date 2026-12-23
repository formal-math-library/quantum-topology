/-
A monoidal functor out of a monoidal category with duals is faithful as soon as it is so on the
morphisms out of the unit object.
-/
import Canon.Lemmas.TensorCat.FullOfUnit

/-!
# Faithfulness of a monoidal functor on the morphisms out of the unit object

If `X` has a right dual `Y`, the morphisms `X ⟶ Z` correspond to the morphisms `𝟙 ⟶ Z ⊗ Y`, and a
monoidal functor is compatible with this. Hence it is faithful as soon as it is injective on the
morphisms out of the unit object.

## Main results

* `TensorCat.faithful_of_faithful_unit`: the criterion for faithfulness.
-/

open CategoryTheory MonoidalCategory

universe v₁ u₁ v₂ u₂

namespace TensorCat

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

attribute [local instance] Functor.Monoidal.mapExactPairing

/-- **Faithfulness on the morphisms out of the unit object suffices.** A monoidal functor whose
source has right duals is faithful as soon as it is injective on the morphisms out of the unit
object. -/
theorem faithful_of_faithful_unit (hdual : ∀ X : C, ∃ Y : C, Nonempty (ExactPairing X Y))
    (hF : ∀ (Z : C) (h h' : 𝟙_ C ⟶ Z), F.map h = F.map h' → h = h') : F.Faithful where
  map_injective {X Z} f g e := by
    obtain ⟨Y, ⟨_⟩⟩ := hdual X
    have hf (f : X ⟶ Z) : ∃ h, f = (λ_ X).inv ≫ (tensorRightHomEquiv (𝟙_ C) X Y Z).symm h :=
      ⟨tensorRightHomEquiv (𝟙_ C) X Y Z ((λ_ X).hom ≫ f), by simp⟩
    obtain ⟨h, rfl⟩ := hf f
    obtain ⟨h', rfl⟩ := hf g
    rw [map_tensorRightHomEquiv_symm, map_tensorRightHomEquiv_symm, cancel_epi,
      Equiv.apply_eq_iff_eq, cancel_epi, cancel_mono] at e
    rw [hF _ h h' e]

end TensorCat
