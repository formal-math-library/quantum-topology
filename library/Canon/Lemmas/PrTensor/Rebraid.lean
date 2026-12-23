/-
A functor to the Drinfeld centre with its half-braidings replaced.
-/
import Canon.TensorCat.ProdBraided
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Replacing the half-braidings of a functor to the Drinfeld centre

For a functor `T : P ⥤ Center M` and a family `b` of half-braidings of the underlying objects
of its values with which the underlying morphisms of `T` commute,
`PrTensorLemmas.rebraid T b hmap` is the functor to the centre with the same underlying
objects and morphisms and the half-braidings `b`. When the underlying morphisms of the unit
map and of the tensorators of a monoidal `T` also commute with the half-braidings `b`, the
functor `rebraid T b hmap` is monoidal with the same underlying unit map and tensorators
(`rebraidMonoidal`), and it is braided in two variables as soon as the braiding condition
holds for the half-braidings `b` (`isProdBraided_rebraid`).
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {P : Type u₁} [Category.{v₁} P] {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M]

/-- A two-sided inverse of the underlying morphism of a morphism of the Drinfeld centre
commutes with the half-braidings. -/
theorem Center.comm_of_inverse {X Y : Center M} (f : X ⟶ Y) (g : Y.1 ⟶ X.1)
    (h₁ : f.f ≫ g = 𝟙 X.1) (h₂ : g ≫ f.f = 𝟙 Y.1) (U : M) :
    (g ▷ U) ≫ (X.2.β U).hom = (Y.2.β U).hom ≫ (U ◁ g) := by
  calc (g ▷ U) ≫ (X.2.β U).hom
      = (g ▷ U) ≫ ((X.2.β U).hom ≫ (U ◁ f.f)) ≫ (U ◁ g) := by
        rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h₁,
          MonoidalCategory.whiskerLeft_id, Category.comp_id]
    _ = (g ▷ U) ≫ ((f.f ▷ U) ≫ (Y.2.β U).hom) ≫ (U ◁ g) := by rw [f.comm U]
    _ = (Y.2.β U).hom ≫ (U ◁ g) := by
        rw [Category.assoc, ← comp_whiskerRight_assoc, h₂, id_whiskerRight, Category.id_comp]

section Rebraid

variable (T : P ⥤ Center M) (b : ∀ p, HalfBraiding (T.obj p).1)
  (hmap : ∀ {p q : P} (f : p ⟶ q) (U : M),
    ((T.map f).f ▷ U) ≫ ((b q).β U).hom = ((b p).β U).hom ≫ (U ◁ (T.map f).f))

/-- The functor to the Drinfeld centre with the underlying objects and morphisms of `T` and
the half-braidings `b`. -/
def rebraid : P ⥤ Center M where
  obj p := ⟨(T.obj p).1, b p⟩
  map f := ⟨(T.map f).f, hmap f⟩
  map_id p := Center.ext _ _ (congrArg Center.Hom.f (T.map_id p) :)
  map_comp f g := Center.ext _ _ (congrArg Center.Hom.f (T.map_comp f g) :)

variable [MonoidalCategory P] [T.Monoidal]
  (hε : ∀ U : M, ((ε T).f ▷ U) ≫ ((b (𝟙_ P)).β U).hom =
    ((𝟙_ (Center M)).2.β U).hom ≫ (U ◁ (ε T).f))
  (hμ : ∀ (p q : P) (U : M), ((μ T p q).f ▷ U) ≫ ((b (p ⊗ q)).β U).hom =
    ((α_ (T.obj p).1 (T.obj q).1 U).hom ≫ ((T.obj p).1 ◁ ((b q).β U).hom) ≫
      (α_ (T.obj p).1 U (T.obj q).1).inv ≫ (((b p).β U).hom ▷ (T.obj q).1) ≫
        (α_ U (T.obj p).1 (T.obj q).1).hom) ≫ (U ◁ (μ T p q).f))

/-- The unit isomorphism of `rebraid T b hmap`, with the underlying morphism of that of
`T`. -/
def rebraidεIso : 𝟙_ (Center M) ≅ (rebraid T b hmap).obj (𝟙_ P) where
  hom := ⟨(ε T).f, hε⟩
  inv := ⟨(η T).f, Center.comm_of_inverse (X := 𝟙_ (Center M))
    (Y := (rebraid T b hmap).obj (𝟙_ P)) ⟨(ε T).f, hε⟩ (η T).f
    (congrArg Center.Hom.f (Functor.Monoidal.ε_η T) :)
    (congrArg Center.Hom.f (Functor.Monoidal.η_ε T) :)⟩
  hom_inv_id := Center.ext _ _ (congrArg Center.Hom.f (Functor.Monoidal.ε_η T) :)
  inv_hom_id := Center.ext _ _ (congrArg Center.Hom.f (Functor.Monoidal.η_ε T) :)

/-- The tensorator isomorphisms of `rebraid T b hmap`, with the underlying morphisms of
those of `T`. -/
def rebraidμIso (p q : P) :
    (rebraid T b hmap).obj p ⊗ (rebraid T b hmap).obj q ≅ (rebraid T b hmap).obj (p ⊗ q) where
  hom := ⟨(μ T p q).f, hμ p q⟩
  inv := ⟨(δ T p q).f, Center.comm_of_inverse
    (X := (rebraid T b hmap).obj p ⊗ (rebraid T b hmap).obj q)
    (Y := (rebraid T b hmap).obj (p ⊗ q)) ⟨(μ T p q).f, hμ p q⟩ (δ T p q).f
    (congrArg Center.Hom.f (Functor.Monoidal.μ_δ T p q) :)
    (congrArg Center.Hom.f (Functor.Monoidal.δ_μ T p q) :)⟩
  hom_inv_id := Center.ext _ _ (congrArg Center.Hom.f (Functor.Monoidal.μ_δ T p q) :)
  inv_hom_id := Center.ext _ _ (congrArg Center.Hom.f (Functor.Monoidal.δ_μ T p q) :)

/-- The functor `rebraid T b hmap` is monoidal, with the underlying unit map and tensorators
of `T`, when these commute with the half-braidings `b`. -/
@[instance_reducible]
noncomputable def rebraidMonoidal : (rebraid T b hmap).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := rebraidεIso T b hmap hε
      μIso := rebraidμIso T b hmap hμ
      μIso_hom_natural_left := fun f X' =>
        Center.ext _ _ (congrArg Center.Hom.f (μ_natural_left T f X') :)
      μIso_hom_natural_right := fun X' f =>
        Center.ext _ _ (congrArg Center.Hom.f (μ_natural_right T X' f) :)
      associativity := fun X Y Z =>
        Center.ext _ _ (congrArg Center.Hom.f (Functor.LaxMonoidal.associativity T X Y Z) :)
      left_unitality := fun X =>
        Center.ext _ _ (congrArg Center.Hom.f (Functor.LaxMonoidal.left_unitality T X) :)
      right_unitality := fun X =>
        Center.ext _ _ (congrArg Center.Hom.f (Functor.LaxMonoidal.right_unitality T X) :) }

end Rebraid

section Braided

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D] [BraidedCategory D]
  (T : C × D ⥤ Center M) [T.Monoidal] (b : ∀ p, HalfBraiding (T.obj p).1)
  (hmap : ∀ {p q : C × D} (f : p ⟶ q) (U : M),
    ((T.map f).f ▷ U) ≫ ((b q).β U).hom = ((b p).β U).hom ≫ (U ◁ (T.map f).f))
  (hε : ∀ U : M, ((ε T).f ▷ U) ≫ ((b (𝟙_ (C × D))).β U).hom =
    ((𝟙_ (Center M)).2.β U).hom ≫ (U ◁ (ε T).f))
  (hμ : ∀ (p q : C × D) (U : M), ((μ T p q).f ▷ U) ≫ ((b (p ⊗ q)).β U).hom =
    ((α_ (T.obj p).1 (T.obj q).1 U).hom ≫ ((T.obj p).1 ◁ ((b q).β U).hom) ≫
      (α_ (T.obj p).1 U (T.obj q).1).inv ≫ (((b p).β U).hom ▷ (T.obj q).1) ≫
        (α_ U (T.obj p).1 (T.obj q).1).hom) ≫ (U ◁ (μ T p q).f))

/-- The functor `rebraid T b hmap` of two variables is braided for the direct product
braiding when the tensorators of `T` intertwine the images of the pairs of braidings with the
half-braidings `b`. -/
theorem isProdBraided_rebraid
    (hbr : ∀ (X X' : C) (Y Y' : D),
      (μ T (X, Y) (X', Y')).f ≫ (T.map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom)).f =
        ((b (X, Y)).β (T.obj (X', Y')).1).hom ≫ (μ T (X', Y') (X, Y)).f) :
    letI := rebraidMonoidal T b hmap hε hμ
    TensorCat.IsProdBraided (rebraid T b hmap) :=
  fun X X' Y Y' => Center.ext _ _ (hbr X X' Y Y')

end Braided

end PrTensorLemmas
