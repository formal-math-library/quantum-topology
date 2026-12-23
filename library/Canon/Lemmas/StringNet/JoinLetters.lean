import Canon.Lemmas.StringNet.EdgeErase
import Canon.Lemmas.StringNet.FaceLetters

/-!
# Two vertices joined along a strand, in terms of letters

The word of a vertex is the product of the letters of its face, the signs and labels of the sides.
Two vertices at the ends of a strand are joined along it; the strand is the first leg of both, or
the last leg of both.

## Main definitions

* `StringNet.joinFirstWords`: two vertices joined along their first legs.
* `StringNet.joinLastWords`: two vertices joined along their last legs.
-/

universe v u

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Two vertices joined along their first legs, the two ends of one strand. -/
def joinFirstWords (s : Bool) (Z : C) (A B : List (Bool × C))
    (φ₁ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) ((s, Z) :: A))
    (φ₂ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) ((!s, Z) :: B)) :
    𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (A ++ B) :=
  φ₂ ≫ contractLeg (signedPairing s Z) φ₁ ▷ listObj (fun p : Bool × C => signed p.1 p.2) B ≫
    (appIso (fun p : Bool × C => signed p.1 p.2) A B).inv

/-- Two vertices joined along their last legs, for any pairing of these legs. -/
def joinLast {A B P Q : C} (e : Q ⊗ P ⟶ 𝟙_ C) (φ₁ : 𝟙_ C ⟶ A ⊗ Q) (φ₂ : 𝟙_ C ⟶ B ⊗ P) :
    𝟙_ C ⟶ B ⊗ A :=
  φ₂ ≫ B ◁ ((λ_ P).inv ≫ φ₁ ▷ P ≫ (α_ A Q P).hom ≫ A ◁ e ≫ (ρ_ A).hom)

/-- Two vertices joined along their last legs, the two ends of one strand. -/
def joinLastWords (s : Bool) (Z : C) (A B : List (Bool × C))
    (φ₁ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (A ++ [(!s, Z)]))
    (φ₂ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (B ++ [(s, Z)])) :
    𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (B ++ A) :=
  joinLast (signedPairing s Z)
      (φ₁ ≫ (appIso (fun p : Bool × C => signed p.1 p.2) A [(!s, Z)]).hom ≫ _ ◁ (ρ_ _).hom)
      (φ₂ ≫ (appIso (fun p : Bool × C => signed p.1 p.2) B [(s, Z)]).hom ≫ _ ◁ (ρ_ _).hom) ≫
    (appIso (fun p : Bool × C => signed p.1 p.2) B A).inv

end StringNet
