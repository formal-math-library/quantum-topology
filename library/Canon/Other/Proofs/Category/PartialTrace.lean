import Canon.Other.Proofs.Category.Pivotal

/-!
# Partial traces in pivotal categories

In a pivotal category every object `W` has, besides Mathlib's evaluation
`ε_ W Wᘁ : Wᘁ ⊗ W ⟶ 𝟙_ C` and coevaluation `η_ W Wᘁ : 𝟙_ C ⟶ W ⊗ Wᘁ`, an evaluation and a
coevaluation on the other side, made with the pivotal isomorphism. With them one closes up the
last or the first tensor factor of a morphism.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C]

/-- The evaluation of a pivotal category on the other side, `W ⊗ Wᘁ ⟶ 𝟙_ C`: the pivotal
isomorphism followed by the evaluation of `Wᘁ`.

-/
def pivotalEvaluation (W : C) : W ⊗ Wᘁ ⟶ 𝟙_ C :=
  (PivotalCategory.pivotalIso W).hom ▷ Wᘁ ≫ ε_ Wᘁ (Wᘁ)ᘁ

/-- The coevaluation of a pivotal category on the other side, `𝟙_ C ⟶ Wᘁ ⊗ W`: the coevaluation
of `Wᘁ` followed by the inverse of the pivotal isomorphism.

-/
def pivotalCoevaluation (W : C) : 𝟙_ C ⟶ Wᘁ ⊗ W :=
  η_ Wᘁ (Wᘁ)ᘁ ≫ Wᘁ ◁ (PivotalCategory.pivotalIso W).inv

/-- The right partial trace with respect to `W` of a morphism `f : X ⊗ W ⟶ Y ⊗ W`: the morphism
`X ⟶ Y` got by closing up the factor `W` on the right, with the coevaluation of `W` below and the
pivotal evaluation above.

-/
def rightPartialTrace {X Y : C} (W : C) (f : X ⊗ W ⟶ Y ⊗ W) : X ⟶ Y :=
  (ρ_ X).inv ≫ X ◁ η_ W Wᘁ ≫ (α_ X W Wᘁ).inv ≫ f ▷ Wᘁ ≫ (α_ Y W Wᘁ).hom ≫
    Y ◁ pivotalEvaluation W ≫ (ρ_ Y).hom

/-- The left partial trace with respect to `W` of a morphism `f : W ⊗ X ⟶ W ⊗ Y`: the morphism
`X ⟶ Y` got by closing up the factor `W` on the left, with the pivotal coevaluation below and the
evaluation of `W` above.

-/
def leftPartialTrace {X Y : C} (W : C) (f : W ⊗ X ⟶ W ⊗ Y) : X ⟶ Y :=
  (λ_ X).inv ≫ pivotalCoevaluation W ▷ X ≫ (α_ Wᘁ W X).hom ≫ Wᘁ ◁ f ≫ (α_ Wᘁ W Y).inv ≫
    ε_ W Wᘁ ▷ Y ≫ (λ_ Y).hom

end Canon
