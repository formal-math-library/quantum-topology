import Canon.Other.Proofs.HigherCategory.BraidedMorita.Central
import Canon.Other.Proofs.HigherCategory.TensorMorita.Bimodule

/-!
# Centred bimodule categories

A centred structure on a bimodule category identifies the actions of a braided category through
the central functors of the two acting tensor categories. Bimodule functors that commute with
centred structures are the 3-morphisms of the Morita 4-category of braided tensor categories.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v v₁ v₂ v₃ v₄ v₅ u u₁ u₂ u₃ u₄ u₅

section

variable (k : Type w) [CommRing k]
  {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  (F : A ⥤ DrinfeldCenter C) [F.Monoidal] (G : A ⥤ DrinfeldCenter D) [G.Monoidal]
  (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- A centred structure on a `C`-`D`-bimodule category `M`, for central functors `F` and `G` of
`A` in `C` and `D`: natural isomorphisms `F a ⊙ₗ m ≅ m ⊙ᵣ G a` compatible with the half-braidings
and multiplicative in `a`.


-/
structure CenteredStructure where
  /-- The comparison of the two actions of an object of `A`. -/
  iso (a : A) (m : M) : (F.obj a).1 ⊙ₗ m ≅ m ⊙ᵣ (G.obj a).1
  /-- Naturality in the object of `A`. -/
  naturality_left {a a' : A} (f : a ⟶ a') (m : M) :
    (F.map f).f ⊵ₗ m ≫ (iso a' m).hom = (iso a m).hom ≫ m ⊴ᵣ (G.map f).f
  /-- Naturality in the object of `M`. -/
  naturality_right (a : A) {m m' : M} (g : m ⟶ m') :
    (F.obj a).1 ⊴ₗ g ≫ (iso a m').hom = (iso a m).hom ≫ g ⊵ᵣ (G.obj a).1
  /-- Compatibility with the half-braiding in `C`. -/
  iso_left_action (a : A) (c : C) (m : M) :
    (iso a (c ⊙ₗ m)).hom =
      (actionAssocIso (F.obj a).1 c m).inv ≫ ((F.obj a).2.β c).hom ⊵ₗ m ≫
        (actionAssocIso c (F.obj a).1 m).hom ≫ c ⊴ₗ (iso a m).hom ≫
          (BimoduleCategory.middle k c m (G.obj a).1).inv
  /-- Compatibility with the half-braiding in `D`. -/
  iso_right_action (a : A) (m : M) (d : D) :
    (iso a (m ⊙ᵣ d)).hom =
      (BimoduleCategory.middle k (F.obj a).1 m d).inv ≫ (iso a m).hom ⊵ᵣ d ≫
        (actionAssocIso m (G.obj a).1 d).inv ≫ m ⊴ᵣ ((G.obj a).2.β d).hom ≫
          (actionAssocIso m d (G.obj a).1).hom
  /-- Multiplicativity in the object of `A`. -/
  iso_tensor (a b : A) (m : M) :
    (iso (a ⊗ b) m).hom =
      (δ F a b).f ⊵ₗ m ≫ (actionAssocIso (F.obj a).1 (F.obj b).1 m).hom ≫
        (F.obj a).1 ⊴ₗ (iso b m).hom ≫
          (BimoduleCategory.middle k (F.obj a).1 m (G.obj b).1).inv ≫
            (iso a m).hom ⊵ᵣ (G.obj b).1 ≫
              (actionAssocIso m (G.obj a).1 (G.obj b).1).inv ≫ m ⊴ᵣ (μ G a b).f

variable {k F G M}
  {N : Type u₄} [Category.{v₄} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory k C D N]

open Functor.LaxLeftLinear Functor.LaxRightLinear in
/-- A bimodule functor is centred if it carries one centred structure to the other.

-/
def BimoduleFunctor.IsCentered (T : BimoduleFunctor k C D M N) (η : CenteredStructure k F G M)
    (η' : CenteredStructure k F G N) : Prop :=
  ∀ (a : A) (m : M),
    μₗ T.toFunctor (F.obj a).1 m ≫ T.toFunctor.map (η.iso a m).hom =
      (η'.iso a (T.toFunctor.obj m)).hom ≫ μᵣ T.toFunctor m (G.obj a).1

end

end Canon
