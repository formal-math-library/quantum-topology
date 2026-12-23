/-
The induction of a fusion category to its Drinfeld centre as a module functor with a section.
-/
import Canon.TensorCat.DrinfeldCenter

/-!
# Induction sections

An induction section of a monoidal category `D` is a functor `J : D ⥤ Z(D)` which commutes with
the tensor action of the centre on `D`, together with maps `η : x ⟶ U (J x)` and
`κ : U (J x) ⟶ x` of module functors whose composite is the identity: the identity of `D` is a
retract of `U ∘ J` as a module functor over the centre. Moreover the endomorphism of an object
`d` obtained from `η` and `κ` at the unit object through the half-braiding of `J 𝟙` is a finite
sum of morphisms through the unit object.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace TensorCat.MoritaCentre

open DrinfeldCenter (forget halfBraiding)

/-- A functor `J` from `D` to its Drinfeld centre that commutes with tensoring by objects of the
centre, with `η : x ⟶ U (J x)` and `κ : U (J x) ⟶ x` compatible with this structure,
`η ≫ κ = 𝟙`, and such that the loop `d ⟶ d` they form with the half-braiding of `J 𝟙` is a sum
of morphisms through the unit object. -/
structure InductionSection (k : Type w) [Semiring k] (D : Type u) [Category.{v} D]
    [Preadditive D] [MonoidalCategory D] [MonoidalPreadditive D] [Linear k D]
    [MonoidalLinear k D] where
  /-- The functor to the centre. -/
  J : D ⥤ DrinfeldCenter D
  J_additive : J.Additive
  J_linear : J.Linear k
  /-- The inclusion of an object in its image. -/
  η (x : D) : x ⟶ (forget D).obj (J.obj x)
  /-- The projection of the image of an object onto it. -/
  κ (x : D) : (forget D).obj (J.obj x) ⟶ x
  η_naturality {x y : D} (f : x ⟶ y) : f ≫ η y = η x ≫ (forget D).map (J.map f)
  κ_naturality {x y : D} (f : x ⟶ y) : (forget D).map (J.map f) ≫ κ y = κ x ≫ f
  η_κ (x : D) : η x ≫ κ x = 𝟙 x
  hom_ext {x : D} {Y : DrinfeldCenter D} (f g : J.obj x ⟶ Y)
    (h : η x ≫ (forget D).map f = η x ≫ (forget D).map g) : f = g
  /-- The commutation with the action of the centre. -/
  θ (Z : DrinfeldCenter D) (x : D) : J.obj ((forget D).obj Z ⊗ x) ≅ Z ⊗ J.obj x
  θ_naturality_left {Z Z' : DrinfeldCenter D} (f : Z ⟶ Z') (x : D) :
    J.map ((forget D).map f ▷ x) ≫ (θ Z' x).hom = (θ Z x).hom ≫ f ▷ J.obj x
  θ_naturality_right (Z : DrinfeldCenter D) {x y : D} (g : x ⟶ y) :
    J.map ((forget D).obj Z ◁ g) ≫ (θ Z y).hom = (θ Z x).hom ≫ Z ◁ J.map g
  θ_tensor (Z Z' : DrinfeldCenter D) (x : D) :
    (θ (Z ⊗ Z') x).hom = J.map (α_ ((forget D).obj Z) ((forget D).obj Z') x).hom ≫
      (θ Z ((forget D).obj Z' ⊗ x)).hom ≫ Z ◁ (θ Z' x).hom ≫ (α_ Z Z' (J.obj x)).inv
  θ_unit (x : D) :
    (θ (𝟙_ (DrinfeldCenter D)) x).hom = J.map (λ_ x).hom ≫ (λ_ (J.obj x)).inv
  η_θ (Z : DrinfeldCenter D) (x : D) :
    η ((forget D).obj Z ⊗ x) ≫ (forget D).map (θ Z x).hom = (forget D).obj Z ◁ η x
  θ_κ (Z : DrinfeldCenter D) (x : D) :
    (forget D).map (θ Z x).hom ≫ (forget D).obj Z ◁ κ x = κ ((forget D).obj Z ⊗ x)
  exists_loop_eq_sum (d : D) : ∃ (n : ℕ) (a : Fin n → (d ⟶ 𝟙_ D)) (b : Fin n → (𝟙_ D ⟶ d)),
    (λ_ d).inv ≫ η (𝟙_ D) ▷ d ≫ (halfBraiding (J.obj (𝟙_ D)) d).hom ≫ d ◁ κ (𝟙_ D) ≫
      (ρ_ d).hom = ∑ j, a j ≫ b j

end TensorCat.MoritaCentre
