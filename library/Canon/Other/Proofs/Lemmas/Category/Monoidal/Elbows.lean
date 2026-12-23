import Canon.Other.Proofs.Lemmas.Category.Monoidal.Exchanges

/-!
# Elbows in a symmetric monoidal category

Two elbows on the objects `A`, `B` satisfying the two zigzag equations, applied to the first two
factors of a product. They commute with morphisms of the other factors, pass through a further
factor by two exchanges, and cancel against each other along the two zigzags.

## Main definitions

* `MonoidalElbows.evFirst`, `MonoidalElbows.coevFirst`: the elbows on the first two factors.
* `MonoidalElbows.IsZigzag`: the two zigzag equations.
-/

namespace Canon.MonoidalElbows

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {A B : C}

/-- A morphism from two factors to the unit, applied to the first two factors. -/
def evFirst (e : A ⊗ B ⟶ 𝟙_ C) (X : C) : A ⊗ (B ⊗ X) ⟶ X :=
  (α_ A B X).inv ≫ e ▷ X ≫ (λ_ X).hom

/-- A morphism from the unit to two factors, inserting them in front. -/
def coevFirst (c : 𝟙_ C ⟶ A ⊗ B) (X : C) : X ⟶ A ⊗ (B ⊗ X) :=
  (λ_ X).inv ≫ c ▷ X ≫ (α_ A B X).hom

/-- The zigzag equations, with the coevaluation turned by the braiding. -/
structure IsZigzag (e : A ⊗ B ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ A ⊗ B) : Prop where
  /-- The zigzag of the first object. -/
  fst : (ρ_ A).inv ≫ A ◁ (c ≫ (β_ A B).hom) ≫ (α_ A B A).inv ≫ e ▷ A ≫ (λ_ A).hom = 𝟙 A
  /-- The zigzag of the second object. -/
  snd : (λ_ B).inv ≫ (c ≫ (β_ A B).hom) ▷ B ≫ (α_ B A B).hom ≫ B ◁ e ≫ (ρ_ B).hom = 𝟙 B

variable (e : A ⊗ B ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ A ⊗ B)

omit [SymmetricCategory C] in
/-- The evaluation commutes with morphisms of the other factors. -/
@[reassoc]
theorem evFirst_naturality {X X' : C} (f : X ⟶ X') :
    A ◁ B ◁ f ≫ evFirst e X' = evFirst e X ≫ f := by
  simp only [evFirst, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

omit [SymmetricCategory C] in
/-- The coevaluation commutes with morphisms of the other factors. -/
@[reassoc]
theorem coevFirst_naturality {X X' : C} (f : X ⟶ X') :
    coevFirst c X ≫ A ◁ B ◁ f = f ≫ coevFirst c X' := by
  simp only [coevFirst, Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc]
  simp

/-- The evaluation passes through a factor by two exchanges. -/
theorem whiskerLeft_evFirst (Z X : C) :
    Z ◁ evFirst e X = swap Z A (B ⊗ X) ≫ A ◁ swap Z B X ≫ evFirst e (Z ⊗ X) := by
  have h : Z ◁ e ≫ (ρ_ Z).hom ≫ (λ_ Z).inv = (β_ Z (A ⊗ B)).hom ≫ e ▷ Z := by
    rw [← braiding_tensorUnit_right, BraidedCategory.braiding_naturality_right]
  calc Z ◁ evFirst e X = 𝟙 _ ⊗≫ (Z ◁ e ≫ (ρ_ Z).hom ≫ (λ_ Z).inv) ▷ X ⊗≫ 𝟙 _ := by
        simp only [evFirst]; monoidal
    _ = _ := by
      rw [h, BraidedCategory.braiding_tensor_right_hom]
      simp only [evFirst, swap]
      monoidal

/-- The coevaluation passes through a factor by two exchanges. -/
theorem whiskerLeft_coevFirst (Z X : C) :
    Z ◁ coevFirst c X = coevFirst c (Z ⊗ X) ≫ A ◁ swap B Z X ≫ swap A Z (B ⊗ X) := by
  have h : (λ_ Z).hom ≫ (ρ_ Z).inv ≫ Z ◁ c = c ▷ Z ≫ (β_ (A ⊗ B) Z).hom := by
    rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left, Category.assoc]
  calc Z ◁ coevFirst c X = 𝟙 _ ⊗≫ ((λ_ Z).hom ≫ (ρ_ Z).inv ≫ Z ◁ c) ▷ X ⊗≫ 𝟙 _ := by
        simp only [coevFirst]; monoidal
    _ = _ := by
      rw [h, BraidedCategory.braiding_tensor_left_hom]
      simp only [coevFirst, swap]
      monoidal

/-- Turning the coevaluation exchanges the two inserted factors. -/
theorem coevFirst_swap (X : C) :
    coevFirst c X ≫ swap A B X = coevFirst (c ≫ (β_ A B).hom) X := by
  simp [coevFirst, swap]

variable {e c}

/-- The zigzag on the second factor, behind the inserted pair. -/
theorem IsZigzag.coev_swap_ev (h : IsZigzag e c) (X : C) :
    coevFirst c (B ⊗ X) ≫ A ◁ swap B B X ≫ evFirst e (B ⊗ X) = 𝟙 (B ⊗ X) := by
  have h₁ : A ◁ swap B B X ≫ evFirst e (B ⊗ X) = swap A B (B ⊗ X) ≫ B ◁ evFirst e X := by
    rw [whiskerLeft_evFirst, swap_swap_assoc]
  rw [h₁, ← Category.assoc, coevFirst_swap]
  calc _ = 𝟙 _ ⊗≫ ((λ_ B).inv ≫ (c ≫ (β_ A B).hom) ▷ B ≫ (α_ B A B).hom ≫ B ◁ e ≫
          (ρ_ B).hom) ▷ X ⊗≫ 𝟙 _ := by
        simp only [coevFirst, evFirst]; monoidal
    _ = _ := by rw [h.snd]; monoidal

/-- The zigzag on the first factor, behind the inserted pair. -/
theorem IsZigzag.coev_swap_swap_ev (h : IsZigzag e c) (X : C) :
    A ◁ coevFirst c X ≫ A ◁ swap A B X ≫ evFirst e (A ⊗ X) = 𝟙 (A ⊗ X) := by
  rw [← whiskerLeft_comp_assoc, coevFirst_swap]
  calc _ = 𝟙 _ ⊗≫ ((ρ_ A).inv ≫ A ◁ (c ≫ (β_ A B).hom) ≫ (α_ A B A).inv ≫ e ▷ A ≫
          (λ_ A).hom) ▷ X ⊗≫ 𝟙 _ := by
        simp only [coevFirst, evFirst]; monoidal
    _ = _ := by rw [h.fst]; monoidal

/-- An inserted pair whose legs leave by different strands is a removed pair followed by an
inserted one. -/
theorem evFirst_coevFirst (X : C) :
    coevFirst c (A ⊗ (B ⊗ X)) ≫ A ◁ swap B A (B ⊗ X) ≫ swap A A (B ⊗ (B ⊗ X)) ≫
        A ◁ A ◁ swap B B X ≫ A ◁ swap A B (B ⊗ X) ≫ evFirst e (A ⊗ (B ⊗ X)) =
      evFirst e X ≫ coevFirst c X := by
  rw [← coevFirst_naturality c (evFirst e X), whiskerLeft_evFirst e B X, whiskerLeft_comp,
    whiskerLeft_comp, whiskerLeft_evFirst e A (B ⊗ X)]
  rw [swap_naturality_assoc]

end Canon.MonoidalElbows
