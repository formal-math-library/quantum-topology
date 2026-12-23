import Canon.TensorCat.Unitary
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Conjugates in a monoidal category acting on itself

A monoidal category `C` acts on itself by its tensor product. For objects `X` and `Y` of `C`
with morphisms `R̄ : 𝟙 ⟶ X ⊗ Y` and `R : 𝟙 ⟶ Y ⊗ X`, this file gives the functor `c ↦ c ⊗ Y`
with its module structure, the two families `c ⟶ (c ⊗ X) ⊗ Y` and `c ⟶ (c ⊗ Y) ⊗ X` made from
`R̄` and `R`, and the alternating products `X ⊗ Y ⊗ X ⊗ ⋯` with their partial traces, written
with the tensor product of `C` alone.

* `TensorCat.actionRightLinear C X`: the functor `c ↦ c ⊙ₗ X` commutes with the action.
* `TensorCat.selfConj C Y`: the functor `c ↦ c ⊗ Y`.
* `TensorCat.selfCup R̄`, `TensorCat.selfCap R`: the two families.
* `TensorCat.selfObj X Y j`: the product `((𝟙 ⊗ X) ⊗ Y) ⊗ X ⋯` with `j` factors;
  `TensorCat.selfTail X Y i n`: the product of the factors in positions `i + 1, …, i + n`;
  `TensorCat.selfSplit X Y i n`: the isomorphism `selfObj (i + n) ≅ selfObj i ⊗ selfTail i n`.
* `TensorCat.selfCupAt R̄ R j`: the morphism `selfObj j ⟶ selfObj (j + 2)` that inserts `R̄` or
  `R` after the first `j` factors; `TensorCat.selfTrace R̄ R j`: the iterated partial trace.
-/

universe v u v' u'

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory

section Action

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] {M : Type u'} [Category.{v'} M]
  [MonoidalLeftAction C M]

/-- The functor `c ↦ c ⊙ₗ X` from `C` to a category `M` on which `C` acts commutes with the
actions of `C`, through the associator of the action. -/
@[instance_reducible]
def actionRightLinear (X : M) : (actionRight C X).LeftLinear C where
  μₗ c c' := (αₗ c c' X).inv
  δₗ c c' := (αₗ c c' X).hom
  μₗ_naturality_left {c c'} f d := by
    change f ⊵ₗ (d ⊙ₗ X) ≫ (αₗ c' d X).inv = (αₗ c d X).inv ≫ (f ▷ d) ⊵ₗ X
    simp
  μₗ_naturality_right c {d d'} f := by
    change c ⊴ₗ (f ⊵ₗ X) ≫ (αₗ c d' X).inv = (αₗ c d X).inv ≫ (c ◁ f) ⊵ₗ X
    simp
  μₗ_associativity c c' d := by
    change (αₗ (c ⊗ c') d X).inv ≫ (α_ c c' d).hom ⊵ₗ X =
      (αₗ c c' (d ⊙ₗ X)).hom ≫ c ⊴ₗ (αₗ c' d X).inv ≫ (αₗ c (c' ⊗ d) X).inv
    rw [Iso.inv_comp_eq, ← associator_actionHom_assoc]
    simp
  μₗ_unitality d := by
    change (λₗ (d ⊙ₗ X)).hom = (αₗ (𝟙_ C) d X).inv ≫ (λ_ d).hom ⊵ₗ X
    simp
  δₗ_naturality_left {c c'} f d := by
    change (f ▷ d) ⊵ₗ X ≫ (αₗ c' d X).hom = (αₗ c d X).hom ≫ f ⊵ₗ (d ⊙ₗ X)
    simp
  δₗ_naturality_right c {d d'} f := by
    change (c ◁ f) ⊵ₗ X ≫ (αₗ c d' X).hom = (αₗ c d X).hom ≫ c ⊴ₗ (f ⊵ₗ X)
    simp
  δₗ_associativity c c' d := by
    change (αₗ (c ⊗ c') d X).hom ≫ (αₗ c c' (d ⊙ₗ X)).hom =
      (α_ c c' d).hom ⊵ₗ X ≫ (αₗ c (c' ⊗ d) X).hom ≫ c ⊴ₗ (αₗ c' d X).hom
    simp
  δₗ_unitality_inv d := by
    change (λₗ (d ⊙ₗ X)).inv = (λ_ d).inv ⊵ₗ X ≫ (αₗ (𝟙_ C) d X).hom
    rw [← cancel_mono (λₗ (d ⊙ₗ X)).hom, Iso.inv_hom_id, Category.assoc, ← leftUnitor_actionHom,
      inv_hom_actionHomLeft]
  μₗ_comp_δₗ _ _ := Iso.inv_hom_id _
  δₗ_comp_μₗ _ _ := Iso.hom_inv_id _

end Action

section Self

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The functor `c ↦ c ⊗ Y` of a monoidal category `C`, for the action of `C` on itself by
tensoring on the left. -/
def selfConj (Y : C) : C ⥤ C :=
  actionRight C Y

/-- The functor `c ↦ c ⊗ Y` commutes with tensoring on the left, through the associator. -/
instance selfConjLinear (Y : C) : (selfConj C Y).LeftLinear C :=
  actionRightLinear C Y

variable {C} {X Y : C}

/-- The family `c ⟶ (c ⊗ X) ⊗ Y` made from a morphism `R̄ : 𝟙 ⟶ X ⊗ Y`. -/
def selfCup (Rbar : 𝟙_ C ⟶ X ⊗ Y) : 𝟭 C ⟶ actionRight C X ⋙ selfConj C Y where
  app c := (ρ_ c).inv ≫ c ◁ Rbar ≫ (α_ c X Y).inv
  naturality {c c'} f := by
    change f ≫ (ρ_ c').inv ≫ c' ◁ Rbar ≫ (α_ c' X Y).inv =
      ((ρ_ c).inv ≫ c ◁ Rbar ≫ (α_ c X Y).inv) ≫ (f ▷ X) ▷ Y
    rw [Category.assoc, Category.assoc, ← associator_inv_naturality_left,
      whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

/-- The family `c ⟶ (c ⊗ Y) ⊗ X` made from a morphism `R : 𝟙 ⟶ Y ⊗ X`. -/
def selfCap (R : 𝟙_ C ⟶ Y ⊗ X) : 𝟭 C ⟶ selfConj C Y ⋙ actionRight C X where
  app c := (ρ_ c).inv ≫ c ◁ R ≫ (α_ c Y X).inv
  naturality {c c'} f := by
    change f ≫ (ρ_ c').inv ≫ c' ◁ R ≫ (α_ c' Y X).inv =
      ((ρ_ c).inv ≫ c ◁ R ≫ (α_ c Y X).inv) ≫ (f ▷ Y) ▷ X
    rw [Category.assoc, Category.assoc, ← associator_inv_naturality_left,
      whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

/-- The component of `selfCup Rbar` at `c` is `c ◁ Rbar`, from `c` to `(c ⊗ X) ⊗ Y` through the
right unitor and the associator. -/
theorem selfCup_app (Rbar : 𝟙_ C ⟶ X ⊗ Y) (c : C) :
    (selfCup Rbar).app c = (ρ_ c).inv ≫ c ◁ Rbar ≫ (α_ c X Y).inv :=
  rfl

/-- The component of `selfCap R` at `c` is `c ◁ R`, from `c` to `(c ⊗ Y) ⊗ X` through the right
unitor and the associator. -/
theorem selfCap_app (R : 𝟙_ C ⟶ Y ⊗ X) (c : C) :
    (selfCap R).app c = (ρ_ c).inv ≫ c ◁ R ≫ (α_ c Y X).inv :=
  rfl

variable (X Y)

/-- The factor in position `j + 1` of the alternating product: `X` for even `j` and `Y` for
odd `j`. -/
def selfFactor : ℕ → C
  | 0 => X
  | 1 => Y
  | j + 2 => selfFactor j

/-- The alternating product `((𝟙 ⊗ X) ⊗ Y) ⊗ X ⋯` with `j` factors. -/
def selfObj : ℕ → C
  | 0 => 𝟙_ C
  | j + 1 => selfObj j ⊗ selfFactor X Y j

/-- The alternating product of the `n` factors in positions `i + 1, …, i + n`. -/
def selfTail (i : ℕ) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => selfTail i n ⊗ selfFactor X Y (i + n)

/-- The alternating product of `i + n` factors is the product of the first `i` factors with the
product of the last `n` factors. -/
def selfSplit (i : ℕ) : (n : ℕ) → (selfObj X Y (i + n) ≅ selfObj X Y i ⊗ selfTail X Y i n)
  | 0 => (ρ_ _).symm
  | n + 1 => whiskerRightIso (selfSplit i n) (selfFactor X Y (i + n)) ≪≫ α_ _ _ _

variable {X Y}

/-- The morphism `𝟙 ⟶ Z ⊗ Z'` for the factors `Z`, `Z'` in positions `j + 1` and `j + 2`: `R̄`
for even `j` and `R` for odd `j`. -/
def selfCoev (Rbar : 𝟙_ C ⟶ X ⊗ Y) (R : 𝟙_ C ⟶ Y ⊗ X) :
    (j : ℕ) → (𝟙_ C ⟶ selfFactor X Y j ⊗ selfFactor X Y (j + 1))
  | 0 => Rbar
  | 1 => R
  | j + 2 => selfCoev Rbar R j

/-- The morphism from the alternating product of `j` factors to that of `j + 2` factors that
inserts `R̄` or `R` at the end. -/
def selfCupAt (Rbar : 𝟙_ C ⟶ X ⊗ Y) (R : 𝟙_ C ⟶ Y ⊗ X) (j : ℕ) :
    selfObj X Y j ⟶ selfObj X Y (j + 2) :=
  (ρ_ _).inv ≫ selfObj X Y j ◁ selfCoev Rbar R j ≫ (α_ _ _ _).inv

end Self

section Trace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] {X Y : C}

/-- The partial trace over the last factor of the alternating product of `j + 1` factors. -/
def selfPartialTrace (Rbar : 𝟙_ C ⟶ X ⊗ Y) (R : 𝟙_ C ⟶ Y ⊗ X) (j : ℕ)
    (f : End (selfObj X Y (j + 1))) : End (selfObj X Y j) :=
  selfCupAt Rbar R j ≫ f ▷ selfFactor X Y (j + 1) ≫ dagger (selfCupAt Rbar R j)

/-- The iterated partial trace of an endomorphism of the alternating product of `j` factors, an
endomorphism of the unit object. -/
def selfTrace (Rbar : 𝟙_ C ⟶ X ⊗ Y) (R : 𝟙_ C ⟶ Y ⊗ X) :
    (j : ℕ) → End (selfObj X Y j) → End (𝟙_ C)
  | 0, f => f
  | j + 1, f => selfTrace Rbar R j (selfPartialTrace Rbar R j f)

end Trace

end TensorCat
