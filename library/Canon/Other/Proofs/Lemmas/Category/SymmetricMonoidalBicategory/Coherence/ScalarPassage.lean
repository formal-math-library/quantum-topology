import Canon.Other.Proofs.Lemmas.Category.Bicategory.Layers
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.EvSlideNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.SlideLayers

/-!
# A factor slides past an endomorphism of the unit object

An endomorphism `s` of the unit object acts on each object through the left unitor. A factor in
front slides past this action by three layers: the exchanges with an inserted and a removed unit
and, between them, the naturality of the exchange at `s`.

## Main definitions

* `scalarAt`, `scalarNat`: the action of `s` and its square in a 1-morphism.
* `scalarSlide`: a factor slides past the action.

## Main results

* `scalarSlide_natural`: the slide is natural in both factors.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M]

section

variable [SymmetricMonoidalBicategoryData M] (s : (unit : M) ⟶ unit)

/-- The action of an endomorphism of the unit object through the left unitor. -/
abbrev scalarAt (z : M) : z ⟶ z :=
  (leftUnitor z).inv ≫ tensorHom s (𝟙 z) ≫ (leftUnitor z).hom

/-- The action commutes with a 1-morphism. -/
abbrev scalarNat {z z' : M} (h : z ⟶ z') : BicatSquare (scalarAt s z) (scalarAt s z') h h :=
  BicatSquare.paste (leftUnitorNat h).mate
    (BicatSquare.paste (BicatSquare.tensor (BicatSquare.idSides s) (BicatSquare.id h))
      (leftUnitorNat h))

/-- A factor slides past the action in three layers. -/
def scalarSlide (x z : M) : tensorHom (𝟙 x) (scalarAt s z) ≅ scalarAt s (tensorObj x z) :=
  (comp₃TensorLeft x _ _ _).symm ≪≫
    threeLayers (leftUnitorInvSwapHead x z) (coevPassSquare s x z) (swapHeadLeftUnitor x z).symm

end

variable [SymmetricMonoidalBicategory M] (s : (unit : M) ⟶ unit)

/-- The slide past the action is natural. -/
theorem scalarSlide_natural {x x' z z' : M} (f : x ⟶ x') (k : z ⟶ z') :
    IsCompatible (BicatSquare.tensor (BicatSquare.id f) (scalarNat s k))
      (scalarNat s (tensorHom f k)) (scalarSlide s x z) (scalarSlide s x' z') := by
  have hR : IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id f)
          (BicatSquare.tensor (BicatSquare.idSides s) (BicatSquare.id k)))
        (swapHeadNat f (𝟙 unit) k))
      (BicatSquare.paste (swapHeadNat f (𝟙 unit) k)
        (BicatSquare.tensor (BicatSquare.idSides s) (BicatSquare.id (tensorHom f k))))
      (coevPassSquare s x z) (coevPassSquare s x' z') :=
    (isCompatible_swapHeadNat_squares _ _ _).trans
      (((isCompatible_refl _).tensor (isCompatible_tensor_id f k)).pasteLeft _)
  exact (isCompatible_comp₃TensorLeft f _ _ _).symm.trans
    (isCompatible_threeLayers (leftUnitorInvSwapHead_natural f k) hR
      (swapHeadLeftUnitor_natural f k).symm)

end Canon.SymmetricMonoidalBicategoryData
