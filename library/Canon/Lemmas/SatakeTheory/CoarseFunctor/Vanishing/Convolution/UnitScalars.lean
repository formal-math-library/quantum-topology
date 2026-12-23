import Mathlib.CategoryTheory.Center.Linear
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Linear structures from endomorphisms of the unit

The endomorphisms of the unit of a monoidal category act on all objects.  So a homomorphism from a
ring to the endomorphisms of the unit of an additive monoidal category makes the category linear
over this ring, and if the category is braided the tensor product is linear in both factors.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.unitCenter`: the action of the endomorphisms of the unit.
* `SatakeTheory.CoarseFunctor.linearOfUnit`, `SatakeTheory.CoarseFunctor.monoidalLinear_linearOfUnit`:
  the linear structure.
-/

universe w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- The action of an endomorphism of the unit of a monoidal category on an object. -/
def unitScalar (a : End (𝟙_ D)) (X : D) : End X :=
  (λ_ X).inv ≫ a ▷ X ≫ (λ_ X).hom

theorem comp_unitScalar (a : End (𝟙_ D)) {X Y : D} (f : X ⟶ Y) :
    f ≫ unitScalar a Y = unitScalar a X ≫ f := by
  simp only [unitScalar, Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

theorem unitScalar_whiskerRight (a : End (𝟙_ D)) (X Y : D) :
    unitScalar a X ▷ Y = unitScalar a (X ⊗ Y) := by
  simp [unitScalar]

theorem whiskerLeft_unitScalar [BraidedCategory D] (a : End (𝟙_ D)) (X Y : D) :
    X ◁ unitScalar a Y = unitScalar a (X ⊗ Y) := by
  rw [← cancel_mono (β_ X Y).hom, BraidedCategory.braiding_naturality_right,
    unitScalar_whiskerRight, comp_unitScalar]

end

variable {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D] [MonoidalPreadditive D]

variable (D) in
/-- The endomorphisms of the unit act on all objects of a monoidal category. -/
def unitCenter : End (𝟙_ D) →+* CatCenter D where
  toFun a :=
    { app := unitScalar a
      naturality _ _ := comp_unitScalar a }
  map_one' := CatCenter.ext _ _ fun X => by
    change (λ_ X).inv ≫ 𝟙 _ ▷ X ≫ (λ_ X).hom = 𝟙 X
    simp
  map_mul' a b := CatCenter.ext _ _ fun X => by
    change (λ_ X).inv ≫ (b ≫ a) ▷ X ≫ (λ_ X).hom = unitScalar b X ≫ unitScalar a X
    simp [unitScalar]
  map_zero' := CatCenter.ext _ _ fun X => by
    change (λ_ X).inv ≫ 0 ▷ X ≫ (λ_ X).hom = 0
    simp
  map_add' a b := CatCenter.ext _ _ fun X =>
    (congrArg (fun f => (λ_ X).inv ≫ f ≫ (λ_ X).hom)
      (MonoidalPreadditive.add_whiskerRight a b)).trans
        ((congrArg _ (Preadditive.add_comp _ _ _ _ _ _)).trans (Preadditive.comp_add _ _ _ _ _ _))

variable {K : Type w} [Ring K] (ρ : K →+* End (𝟙_ D))

/-- **The linear structure** of a ring that acts on the unit. -/
abbrev linearOfUnit : Linear K D :=
  Linear.ofRingMorphism ((unitCenter D).comp ρ)

/-- **The tensor product is linear** for the structure of a ring that acts on the unit. -/
theorem monoidalLinear_linearOfUnit [BraidedCategory D] :
    letI := linearOfUnit ρ
    MonoidalLinear K D :=
  letI := linearOfUnit ρ
  { whiskerLeft_smul X Y Z c f := by
      change X ◁ (unitScalar (ρ c) Y ≫ f) = unitScalar (ρ c) (X ⊗ Y) ≫ X ◁ f
      rw [MonoidalCategory.whiskerLeft_comp, whiskerLeft_unitScalar]
    smul_whiskerRight c Y Z f X := by
      change (unitScalar (ρ c) Y ≫ f) ▷ X = unitScalar (ρ c) (Y ⊗ X) ≫ f ▷ X
      rw [comp_whiskerRight, unitScalar_whiskerRight] }

end SatakeTheory.CoarseFunctor

end
