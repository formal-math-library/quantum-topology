/-
An exact module category over a category with enough projectives has enough projectives.
-/
import Canon.TensorCat.ModuleCategory
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# Exact module categories have enough projectives

Let `M` be an exact module category over a `k`-linear monoidal category `C` with enough
projectives. For a projective object `P` of `C` with an epimorphism `P ⟶ 𝟙_ C` and an object `X`
of `M`, the object `P ⊙ₗ X` is projective and the morphism `P ⊙ₗ X ⟶ 𝟙_ C ⊙ₗ X ≅ X` is an
epimorphism, the action being right exact in its first variable. So `M` has enough
projectives.

* `TensorCat.IsExactModuleCategory.enoughProjectives`: the statement.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

/-- An exact module category over a linear monoidal category with enough projectives has
enough projectives: every object `X` is a quotient of `P ⊙ₗ X`, for a projective object `P`
that maps onto the unit object. -/
theorem IsExactModuleCategory.enoughProjectives (k : Type w) [Field k] (C : Type u₁)
    [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [EnoughProjectives C]
    (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [IsExactModuleCategory k C M] : EnoughProjectives M := by
  refine ⟨fun X => ⟨?_⟩⟩
  have h1 := IsModuleCategory.preservesFiniteColimits_actionRight (k := k) (C := C) X
  have h2 : Epi ((actionRight C X).map (Projective.π (𝟙_ C))) := inferInstance
  have h3 : Epi (Projective.π (𝟙_ C) ⊵ₗ X) := h2
  exact
    { p := Projective.over (𝟙_ C) ⊙ₗ X
      projective := IsExactModuleCategory.projective_actionObj (k := k) _ X inferInstance
      f := Projective.π (𝟙_ C) ⊵ₗ X ≫ (λₗ X).hom
      epi := epi_comp _ _ }

end TensorCat
