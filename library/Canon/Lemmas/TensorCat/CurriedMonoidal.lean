/-
The laws of a monoidal functor on a product category, in curried form.
-/
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Monoidal functors on a product category, in curried form

Let `F : C × D ⥤ E` be a monoidal functor, the product `C × D` carrying the componentwise
tensor product. The comultiplication of `F` compares `F (a₁ ⊗ m, a₂ ⊗ n)` with
`F (a₁, a₂) ⊗ F (m, n)`. Its naturality, its associativity and its unit laws are restated
here for the curried functor `C ⥤ D ⥤ E`, in the form in which they are the laws of an
external product of identity bimodule categories. Two lemmas on functors of two variables
come first: their values on pairs of morphisms compose componentwise.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

section Bifunctor

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] (B : C ⥤ D ⥤ E)

/-- The values of a functor of two variables on pairs of morphisms compose componentwise. -/
theorem curry_map_comp {x x' x'' : C} {y y' y'' : D} (a : x ⟶ x') (a' : x' ⟶ x'')
    (b : y ⟶ y') (b' : y' ⟶ y'') :
    ((B.map a).app y ≫ (B.obj x').map b) ≫ (B.map a').app y' ≫ (B.obj x'').map b' =
      (B.map (a ≫ a')).app y ≫ (B.obj x'').map (b ≫ b') := by
  rw [Category.assoc, ← Category.assoc ((B.obj x').map b), (B.map a').naturality b,
    Category.assoc, ← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp,
    ← Functor.map_comp]

/-- A functor of two variables carries a pair of commutative squares to a commutative
square. -/
theorem curry_map_square {x₁ x₂ x₃ x₄ : C} {y₁ y₂ y₃ y₄ : D} {a : x₁ ⟶ x₂} {a' : x₂ ⟶ x₄}
    {c : x₁ ⟶ x₃} {c' : x₃ ⟶ x₄} {b : y₁ ⟶ y₂} {b' : y₂ ⟶ y₄} {d : y₁ ⟶ y₃} {d' : y₃ ⟶ y₄}
    (ha : a ≫ a' = c ≫ c') (hb : b ≫ b' = d ≫ d') :
    ((B.map a).app y₁ ≫ (B.obj x₂).map b) ≫ (B.map a').app y₂ ≫ (B.obj x₄).map b' =
      ((B.map c).app y₁ ≫ (B.obj x₃).map d) ≫ (B.map c').app y₃ ≫ (B.obj x₄).map d' := by
  rw [curry_map_comp, curry_map_comp, ha, hb]

end Bifunctor

section MonoidalFunctor

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- A functor out of a product category takes a morphism of pairs to the composite of its
values on the two components. -/
theorem map_mkHom_comp (F : C × D ⥤ E) {m m' : C} {n n' : D} (g : m ⟶ m') (h : n ⟶ n') :
    F.map (Prod.mkHom g (𝟙 n)) ≫ F.map (Prod.mkHom (𝟙 m') h) = F.map (Prod.mkHom g h) := by
  rw [← Functor.map_comp]
  congr 1
  simp

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  (F : C × D ⥤ E) [F.Monoidal]

/-- Naturality of the comultiplication of a monoidal functor on a product category, in
curried form, with the first pair of variables acting. -/
theorem curry_δ_naturality_left {a₁ a₁' m m' : C} {a₂ a₂' n n' : D} (f₁ : a₁ ⟶ a₁')
    (f₂ : a₂ ⟶ a₂') (g : m ⟶ m') (h : n ⟶ n') :
    ((Functor.curry.obj F).map (f₁ ⊗ₘ g)).app (a₂ ⊗ n) ≫
        ((Functor.curry.obj F).obj (a₁' ⊗ m')).map (f₂ ⊗ₘ h) ≫
          (Functor.Monoidal.μIso F (a₁', a₂') (m', n')).inv =
      (Functor.Monoidal.μIso F (a₁, a₂) (m, n)).inv ≫
        (F.map (Prod.mkHom f₁ f₂) ⊗ₘ
          (((Functor.curry.obj F).map g).app n ≫ ((Functor.curry.obj F).obj m').map h)) := by
  have h1 := δ_natural F (X := (a₁, a₂)) (Y := (a₁', a₂')) (X' := (m, n)) (Y' := (m', n'))
    (Prod.mkHom f₁ f₂) (Prod.mkHom g h)
  simp only [Functor.curry_obj_map_app, Functor.curry_obj_obj_map, Functor.Monoidal.μIso_inv]
  rw [map_mkHom_comp, h1, ← Category.assoc, map_mkHom_comp]
  rfl

/-- Naturality of the comultiplication of a monoidal functor on a product category, in
curried form, with the second pair of variables acting. -/
theorem curry_δ_naturality_right {m m' b₁ b₁' : C} {n n' b₂ b₂' : D} (g : m ⟶ m')
    (h : n ⟶ n') (f₁ : b₁ ⟶ b₁') (f₂ : b₂ ⟶ b₂') :
    ((Functor.curry.obj F).map (g ⊗ₘ f₁)).app (n ⊗ b₂) ≫
        ((Functor.curry.obj F).obj (m' ⊗ b₁')).map (h ⊗ₘ f₂) ≫
          (Functor.Monoidal.μIso F (m', n') (b₁', b₂')).inv =
      (Functor.Monoidal.μIso F (m, n) (b₁, b₂)).inv ≫
        ((((Functor.curry.obj F).map g).app n ≫ ((Functor.curry.obj F).obj m').map h) ⊗ₘ
          F.map (Prod.mkHom f₁ f₂)) := by
  have h1 := δ_natural F (X := (m, n)) (Y := (m', n')) (X' := (b₁, b₂)) (Y' := (b₁', b₂'))
    (Prod.mkHom g h) (Prod.mkHom f₁ f₂)
  simp only [Functor.curry_obj_map_app, Functor.curry_obj_obj_map, Functor.Monoidal.μIso_inv]
  rw [map_mkHom_comp, h1, ← Category.assoc, map_mkHom_comp]
  rfl

/-- The associativity law of the comultiplication of a monoidal functor on a product
category, in curried form. -/
theorem curry_δ_associativity (a₁ a₁' m : C) (a₂ a₂' n : D) :
    ((Functor.curry.obj F).map (α_ a₁ a₁' m).hom).app ((a₂ ⊗ a₂') ⊗ n) ≫
        ((Functor.curry.obj F).obj (a₁ ⊗ a₁' ⊗ m)).map (α_ a₂ a₂' n).hom ≫
          (Functor.Monoidal.μIso F (a₁, a₂) (a₁' ⊗ m, a₂' ⊗ n)).inv ≫
            (F.obj (a₁, a₂) ◁ (Functor.Monoidal.μIso F (a₁', a₂') (m, n)).inv) =
      (Functor.Monoidal.μIso F (a₁ ⊗ a₁', a₂ ⊗ a₂') (m, n)).inv ≫
        (δ F (a₁, a₂) (a₁', a₂') ▷ F.obj (m, n)) ≫
          (α_ (F.obj (a₁, a₂)) (F.obj (a₁', a₂')) (F.obj (m, n))).hom := by
  have h1 := Functor.OplaxMonoidal.associativity F (a₁, a₂) (a₁', a₂') (m, n)
  simp only [Functor.curry_obj_map_app, Functor.curry_obj_obj_map, Functor.Monoidal.μIso_inv]
  rw [← Category.assoc, map_mkHom_comp]
  exact h1.symm

/-- The associativity law of the comultiplication of a monoidal functor on a product
category, in curried form, with the associators inverted. -/
theorem curry_δ_associativity_inv (m b₁ b₁' : C) (n b₂ b₂' : D) :
    ((Functor.curry.obj F).map (α_ m b₁ b₁').inv).app (n ⊗ b₂ ⊗ b₂') ≫
        ((Functor.curry.obj F).obj ((m ⊗ b₁) ⊗ b₁')).map (α_ n b₂ b₂').inv ≫
          (Functor.Monoidal.μIso F (m ⊗ b₁, n ⊗ b₂) (b₁', b₂')).inv ≫
            ((Functor.Monoidal.μIso F (m, n) (b₁, b₂)).inv ▷ F.obj (b₁', b₂')) =
      (Functor.Monoidal.μIso F (m, n) (b₁ ⊗ b₁', b₂ ⊗ b₂')).inv ≫
        (F.obj (m, n) ◁ δ F (b₁, b₂) (b₁', b₂')) ≫
          (α_ (F.obj (m, n)) (F.obj (b₁, b₂)) (F.obj (b₁', b₂'))).inv := by
  have h1 := Functor.OplaxMonoidal.associativity_inv F (m, n) (b₁, b₂) (b₁', b₂')
  simp only [Functor.curry_obj_map_app, Functor.curry_obj_obj_map, Functor.Monoidal.μIso_inv]
  rw [← Category.assoc, map_mkHom_comp]
  exact h1.symm

/-- The left unit law of the comultiplication of a monoidal functor on a product category,
in curried form. -/
theorem curry_δ_left_unitality (m : C) (n : D) :
    (Functor.Monoidal.μIso F (𝟙_ C, 𝟙_ D) (m, n)).inv ≫
        (η F ▷ F.obj (m, n)) ≫ (λ_ (F.obj (m, n))).hom =
      ((Functor.curry.obj F).map (λ_ m).hom).app (𝟙_ D ⊗ n) ≫
        ((Functor.curry.obj F).obj m).map (λ_ n).hom := by
  have h1 := Functor.OplaxMonoidal.left_unitality_hom F (m, n)
  simp only [Functor.curry_obj_map_app, Functor.curry_obj_obj_map, Functor.Monoidal.μIso_inv]
  rw [map_mkHom_comp]
  exact h1

/-- The right unit law of the comultiplication of a monoidal functor on a product
category, in curried form. -/
theorem curry_δ_right_unitality (m : C) (n : D) :
    (Functor.Monoidal.μIso F (m, n) (𝟙_ C, 𝟙_ D)).inv ≫
        (F.obj (m, n) ◁ η F) ≫ (ρ_ (F.obj (m, n))).hom =
      ((Functor.curry.obj F).map (ρ_ m).hom).app (n ⊗ 𝟙_ D) ≫
        ((Functor.curry.obj F).obj m).map (ρ_ n).hom := by
  have h1 := Functor.OplaxMonoidal.right_unitality_hom F (m, n)
  simp only [Functor.curry_obj_map_app, Functor.curry_obj_obj_map, Functor.Monoidal.μIso_inv]
  rw [map_mkHom_comp]
  exact h1

end MonoidalFunctor

end TensorCat
