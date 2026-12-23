/-
Half-braidings twisted by an automorphism of the identity functor.
-/
import Canon.CategoryTheory.Monoidal.Center.Lagrangian
import Canon.Lemmas.CategoryTheory.CenterLift
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Twisted half-braidings

Let `θ` be a monoidal automorphism of order two of the identity functor of a monoidal category, and
let `X` be an object with a half-braiding and a decomposition `1 = p + q` into orthogonal
idempotents that commute with it. Then `X` has another half-braiding, in which the image of `q`
passes an object `Y` with the automorphism `θ` of `Y`.

* `Published5.twistedHalfBraiding`: this half-braiding.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory

universe v u

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {X : D}

/-- An endomorphism of `X` that commutes with a half-braiding passes an object `Y`. -/
theorem whiskerRight_halfBraiding_tensorHom (b : HalfBraiding X) {r : X ⟶ X}
    (hr : ∀ Y, r ▷ Y ≫ (b.β Y).hom = (b.β Y).hom ≫ Y ◁ r) {Y Z Z' : D} (f : Z ⟶ Z') :
    (b.β Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (r ⊗ₘ f) =
      (α_ X Y Z).hom ≫ (r ⊗ₘ Y ◁ f) ≫ (α_ X Y Z').inv ≫ (b.β Y).hom ▷ Z' ≫ (α_ Y X Z').hom := by
  have h1 : Y ◁ (r ⊗ₘ f) = Y ◁ (r ▷ Z) ≫ Y ◁ X ◁ f := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp]
  rw [h1, ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← hr]
  rw [MonoidalCategory.tensorHom_def, comp_whiskerRight_assoc, ← associator_naturality_right,
    Category.assoc, ← associator_naturality_left_assoc, ← associator_naturality_right_assoc,
    Iso.hom_inv_id_assoc, whisker_exchange_assoc]

variable [Preadditive D] [MonoidalPreadditive D]

/-- The endomorphism of `X ⊗ Y` that is the identity where `p` is and `θ` where `q` is. -/
def twist (p q : X ⟶ X) (θ : ∀ Y : D, Y ⟶ Y) (Y : D) : X ⊗ Y ⟶ X ⊗ Y :=
  p ▷ Y + (q ⊗ₘ θ Y)

theorem zero_tensorHom {Y Z : D} (f : Y ⟶ Z) : (0 : X ⟶ X) ⊗ₘ f = 0 := by
  simp [MonoidalCategory.tensorHom_def]

variable {p q : X ⟶ X} {θ : ∀ Y : D, Y ⟶ Y} (hp : p ≫ p = p) (hpq : p ≫ q = 0) (hqp : q ≫ p = 0)
  (hq : q ≫ q = q) (h : p + q = 𝟙 X)

include hp hpq hqp hq

theorem add_tensorHom_comp {Y : D} (f g : Y ⟶ Y) :
    (p ▷ Y + (q ⊗ₘ f)) ≫ (p ▷ Y + (q ⊗ₘ g)) = p ▷ Y + (q ⊗ₘ f ≫ g) := by
  simp only [Preadditive.add_comp, Preadditive.comp_add, ← comp_whiskerRight, hp,
    whiskerRight_comp_tensorHom, tensorHom_comp_whiskerRight, hpq, hqp, tensorHom_comp_tensorHom,
    hq, zero_tensorHom, add_zero, zero_add]

include h in
theorem twist_twist (hθ : ∀ Y, θ Y ≫ θ Y = 𝟙 Y) (Y : D) :
    twist p q θ Y ≫ twist p q θ Y = 𝟙 _ := by
  rw [twist, add_tensorHom_comp hp hpq hqp hq, hθ, MonoidalCategory.tensorHom_id,
    ← MonoidalPreadditive.add_whiskerRight, h, id_whiskerRight]

variable (b : HalfBraiding X) (hpb : ∀ Y, p ▷ Y ≫ (b.β Y).hom = (b.β Y).hom ≫ Y ◁ p)
  (hqb : ∀ Y, q ▷ Y ≫ (b.β Y).hom = (b.β Y).hom ≫ Y ◁ q)

/-- The half-braiding in which the image of `q` passes an object `Y` with the automorphism `θ` of
`Y`. -/
def twistedHalfBraiding (hn : ∀ {Y Z : D} (f : Y ⟶ Z), f ≫ θ Z = θ Y ≫ f)
    (hθ : ∀ Y, θ Y ≫ θ Y = 𝟙 Y) (ht : ∀ Y Z, θ (Y ⊗ Z) = θ Y ⊗ₘ θ Z) : HalfBraiding X where
  β Y :=
    { hom := twist p q θ Y ≫ (b.β Y).hom
      inv := (b.β Y).inv ≫ twist p q θ Y
      hom_inv_id := by
        rw [Category.assoc, Iso.hom_inv_id_assoc, twist_twist hp hpq hqp hq h hθ]
      inv_hom_id := by
        rw [Category.assoc, reassoc_of% twist_twist hp hpq hqp hq h hθ Y, Iso.inv_hom_id] }
  monoidal Y Z := by
    have h1 : (b.β Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ twist p q θ Z =
        (α_ X Y Z).hom ≫ (p ▷ (Y ⊗ Z) + (q ⊗ₘ Y ◁ θ Z)) ≫ (α_ X Y Z).inv ≫ (b.β Y).hom ▷ Z ≫
          (α_ Y X Z).hom := by
      have h2 := whiskerRight_halfBraiding_tensorHom b hpb (Y := Y) (𝟙 Z)
      have h3 := whiskerRight_halfBraiding_tensorHom b hqb (Y := Y) (θ Z)
      simp only [twist, MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add, h3,
        Preadditive.add_comp]
      simpa using h2
    have h4 : twist p q θ Y ▷ Z ≫ (α_ X Y Z).hom =
        (α_ X Y Z).hom ≫ (p ▷ (Y ⊗ Z) + (q ⊗ₘ θ Y ▷ Z)) := by
      rw [twist, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add,
        associator_naturality_left]
      congr 1
      rw [← MonoidalCategory.tensorHom_id, associator_naturality, MonoidalCategory.tensorHom_id]
    have h5 : twist p q θ (Y ⊗ Z) = (α_ _ _ _).inv ≫ twist p q θ Y ▷ Z ≫ (α_ X Y Z).hom ≫
        (p ▷ (Y ⊗ Z) + (q ⊗ₘ Y ◁ θ Z)) := by
      rw [reassoc_of% h4, Iso.inv_hom_id_assoc, add_tensorHom_comp hp hpq hqp hq, twist, ht,
        MonoidalCategory.tensorHom_def (θ Y)]
    dsimp only
    rw [b.monoidal, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, h5]
    simp only [Category.assoc]
    rw [reassoc_of% h1]
  naturality {Y Z} f := by
    have h1 : X ◁ f ≫ twist p q θ Z = twist p q θ Y ≫ X ◁ f := by
      rw [twist, twist, Preadditive.comp_add, Preadditive.add_comp, whisker_exchange,
        whiskerLeft_comp_tensorHom, tensorHom_comp_whiskerLeft, hn]
    rw [reassoc_of% h1, b.naturality, Category.assoc]

end Published5

end
