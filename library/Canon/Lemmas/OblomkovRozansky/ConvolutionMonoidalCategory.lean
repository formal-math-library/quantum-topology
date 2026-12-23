/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CategoryTheory.MonoidalOfUnit
import Canon.Lemmas.OblomkovRozansky.ConvolutionMonoidalPentagon

/-!
# The convolution on the homotopy category

The associator of the convolution descends to the homotopy category of factorizations of the
potential of `𝒳_2`, with its naturality and the pentagon; so an object whose convolutions on both
sides are naturally isomorphic to the identity makes the category monoidal.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.convolutionAssociator`: the associator on the homotopy category.
* `OblomkovRozansky.exists_monoidalCategory_convolution`: the monoidal structure.
-/

noncomputable section

open CategoryTheory MatrixFactorization
open CategoryTheory.MonoidalOfUnit (tmap)

namespace OblomkovRozansky

variable {n : ℕ}

/-- The homotopy category of factorizations of the potential of `𝒳_2`. -/
abbrev ConvolutionCategory (n : ℕ) : Type _ :=
  LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)

/-- The passage to the homotopy category. -/
abbrev homotopyClass (n : ℕ) :
    MixedFactorization (configurationSpace n 2) (potential n) ⥤ ConvolutionCategory n :=
  CategoryTheory.Quotient.functor _

/-- The associator of the convolution on the homotopy category. -/
def convolutionAssociator (X Y Z : ConvolutionCategory n) :
    (convolution n).obj ((convolution n).obj (X, Y), Z) ≅
      (convolution n).obj (X, (convolution n).obj (Y, Z)) :=
  (homotopyClass n).mapIso (associatorConstant X.as Y.as Z.as).iso

theorem convolutionAssociator_naturality {X Y Z X' Y' Z' : ConvolutionCategory n} (f : X ⟶ X')
    (g : Y ⟶ Y') (k : Z ⟶ Z') :
    tmap (convolution n) (tmap (convolution n) f g) k ≫ (convolutionAssociator X' Y' Z').hom =
      (convolutionAssociator X Y Z).hom ≫
        tmap (convolution n) f (tmap (convolution n) g k) := by
  obtain ⟨f, rfl⟩ := (homotopyClass n).map_surjective f
  obtain ⟨g, rfl⟩ := (homotopyClass n).map_surjective g
  obtain ⟨k, rfl⟩ := (homotopyClass n).map_surjective k
  show (homotopyClass n).map (convolutionHom (convolutionHom f g) k) ≫
      (homotopyClass n).map (associatorConstant X'.as Y'.as Z'.as).iso.hom =
    (homotopyClass n).map (associatorConstant X.as Y.as Z.as).iso.hom ≫
      (homotopyClass n).map (convolutionHom f (convolutionHom g k))
  rw [← Functor.map_comp, ← Functor.map_comp, (natural_associatorConstant f g k).iso_comm]

theorem convolutionAssociator_pentagon (W X Y Z : ConvolutionCategory n) :
    tmap (convolution n) (convolutionAssociator W X Y).hom (𝟙 Z) ≫
        (convolutionAssociator W ((convolution n).obj (X, Y)) Z).hom ≫
          tmap (convolution n) (𝟙 W) (convolutionAssociator X Y Z).hom =
      (convolutionAssociator ((convolution n).obj (W, X)) Y Z).hom ≫
        (convolutionAssociator W X ((convolution n).obj (Y, Z))).hom := by
  show (homotopyClass n).map (convolutionHom (associatorConstant W.as X.as Y.as).iso.hom
        (ConstantIso.refl Z.as).iso.hom) ≫
      (homotopyClass n).map (associatorConstant W.as (convolutionObj X.as Y.as) Z.as).iso.hom ≫
        (homotopyClass n).map (convolutionHom (ConstantIso.refl W.as).iso.hom
          (associatorConstant X.as Y.as Z.as).iso.hom) =
    (homotopyClass n).map (associatorConstant (convolutionObj W.as X.as) Y.as Z.as).iso.hom ≫
      (homotopyClass n).map (associatorConstant W.as X.as (convolutionObj Y.as Z.as)).iso.hom
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, convolutionHom_iso_hom,
    convolutionHom_iso_hom, ← ConstantIso.iso_hom_trans, ← ConstantIso.iso_hom_trans,
    ← ConstantIso.iso_hom_trans]
  exact congrArg _ (ConstantIso.iso_hom_ext fun u =>
    (associatorConstant_pentagon u).symm)

/-- An object whose convolutions on both sides are naturally isomorphic to the identity makes the
homotopy category monoidal for the convolution, with this object as the unit. -/
theorem exists_monoidalCategory_convolution (E : ConvolutionCategory n)
    (l : Prod.sectR E (ConvolutionCategory n) ⋙ convolution n ≅ 𝟭 _)
    (r : Prod.sectL (ConvolutionCategory n) E ⋙ convolution n ≅ 𝟭 _) :
    ∃ M : MonoidalCategory (ConvolutionCategory n),
      Nonempty (@MonoidalCategory.tensor _ _ M ≅ convolution n) ∧
        Nonempty (M.tensorUnit ≅ E) :=
  CategoryTheory.exists_monoidalCategory_of_unit convolutionAssociator
    convolutionAssociator_naturality convolutionAssociator_pentagon E l r

end OblomkovRozansky
