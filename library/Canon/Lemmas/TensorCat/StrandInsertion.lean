/-
Every projective object is a retract of its product with one fixed projective object.
-/
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Inserting a strand beside a projective strand

If the unit receives an epimorphism from a projective object `G`, tensoring it with an object
keeps it an epimorphism, the tensor product by an object with a left dual being a left adjoint.
So every projective `A` is a retract of `A ⊗ G`: in a diagram a strand of colour `A` can be
given a parallel strand of colour `G` between two coupons without changing the value.

## Main results

* `TensorCat.exists_projective_insertion`.
-/

open CategoryTheory MonoidalCategory

namespace TensorCat

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- In a left rigid category with enough projectives there is one projective object `G` such
that every projective object `A` splits off from `A ⊗ G`. -/
theorem exists_projective_insertion [LeftRigidCategory C] [EnoughProjectives C] :
    ∃ G : C, Projective G ∧
      ∀ A : C, Projective A → ∃ (f : A ⟶ A ⊗ G) (g : A ⊗ G ⟶ A), f ≫ g = 𝟙 A := by
  refine ⟨Projective.over (𝟙_ C), inferInstance, fun A hA => ?_⟩
  have : (tensorLeft A).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (tensorLeftAdjunction (ᘁA : C) A)
  have : Epi (A ◁ Projective.π (𝟙_ C)) := (tensorLeft A).map_epi (Projective.π (𝟙_ C))
  exact ⟨Projective.factorThru (𝟙 A) ((A ◁ Projective.π (𝟙_ C)) ≫ (ρ_ A).hom),
    (A ◁ Projective.π (𝟙_ C)) ≫ (ρ_ A).hom, Projective.factorThru_comp _ _⟩

end TensorCat
