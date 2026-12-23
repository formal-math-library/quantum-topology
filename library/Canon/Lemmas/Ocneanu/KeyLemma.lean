/-
First-order changes of the constraints of a monoidal category and first-order gauges.
-/
import Canon.TensorCat.Basic

/-!
# First-order changes of the constraints and first-order gauges

`TensorCat.Ocneanu.Change.IsCocycle` is the linearised pentagon and triangle for a first-order
change `(a, l, r)` of the constraints of a monoidal category;
`TensorCat.Ocneanu.Change.IsCoboundaryOf` says that the change is produced by a first-order
gauge `(m, e)`.  The statement that every cocycle is a coboundary (infinitesimal rigidity, the
vanishing of the third Davydov-Yetter cohomology with units) is
`TensorCat.Ocneanu.exists_gauge_of_isCocycle` in `Canon/Lemmas/Ocneanu/Rigidity.lean`.
-/

namespace TensorCat.Ocneanu

open CategoryTheory MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- A first-order change of the associativity and unit constraints: families of morphisms,
natural in all variables. -/
@[ext]
structure Change (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- change of the associator -/
  a : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)
  /-- change of the left unitor -/
  l : ∀ X : C, 𝟙_ C ⊗ X ⟶ X
  /-- change of the right unitor -/
  r : ∀ X : C, X ⊗ 𝟙_ C ⟶ X
  a_naturality : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃),
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ a Y₁ Y₂ Y₃ = a X₁ X₂ X₃ ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃))
  l_naturality : ∀ {X Y : C} (f : X ⟶ Y), (𝟙_ C ◁ f) ≫ l Y = l X ≫ f
  r_naturality : ∀ {X Y : C} (f : X ⟶ Y), (f ▷ 𝟙_ C) ≫ r Y = r X ≫ f

/-- The linearised pentagon and triangle identities. -/
structure Change.IsCocycle (c : Change C) : Prop where
  pentagon : ∀ W X Y Z : C,
    c.a W X Y ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom +
      (α_ W X Y).hom ▷ Z ≫ c.a W (X ⊗ Y) Z ≫ W ◁ (α_ X Y Z).hom +
      (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ c.a X Y Z =
    c.a (W ⊗ X) Y Z ≫ (α_ W X (Y ⊗ Z)).hom + (α_ (W ⊗ X) Y Z).hom ≫ c.a W X (Y ⊗ Z)
  triangle : ∀ X Y : C,
    c.a X (𝟙_ C) Y ≫ X ◁ (λ_ Y).hom + (α_ X (𝟙_ C) Y).hom ≫ X ◁ c.l Y = c.r X ▷ Y

/-- A first-order gauge: a natural family of endomorphisms of `X ⊗ Y` and an endomorphism of
the unit object. -/
@[ext]
structure Gauge (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- the family -/
  m : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y
  /-- the endomorphism of the unit -/
  e : 𝟙_ C ⟶ 𝟙_ C
  m_naturality : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
    (f ⊗ₘ g) ≫ m Y₁ Y₂ = m X₁ X₂ ≫ (f ⊗ₘ g)

/-- The change `c` is the one produced by the first-order gauge `g`. -/
structure Change.IsCoboundaryOf (c : Change C) (g : Gauge C) : Prop where
  a_eq : ∀ X Y Z : C,
    g.m X Y ▷ Z ≫ (α_ X Y Z).hom + g.m (X ⊗ Y) Z ≫ (α_ X Y Z).hom + c.a X Y Z =
      (α_ X Y Z).hom ≫ X ◁ g.m Y Z + (α_ X Y Z).hom ≫ g.m X (Y ⊗ Z)
  l_eq : ∀ X : C, g.e ▷ X ≫ (λ_ X).hom + g.m (𝟙_ C) X ≫ (λ_ X).hom + c.l X = 0
  r_eq : ∀ X : C, X ◁ g.e ≫ (ρ_ X).hom + g.m X (𝟙_ C) ≫ (ρ_ X).hom + c.r X = 0

end TensorCat.Ocneanu
