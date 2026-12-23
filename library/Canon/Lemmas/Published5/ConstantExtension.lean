/-
The extension data all of whose components are the given category.
-/
import Canon.Lemmas.TensorCat.Dual.InducedAdjoint
import Canon.Published5.ExtensionData
import Canon.TensorCat.Picard.BrauerPicard

/-!
# The constant extension data

* `Published5.ExtensionData.constant C G`: every component is `C`, and the product is the tensor
  product of `C`. The extension that it gives is the direct sum of copies of `C`, one for every
  element of `G`.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory TensorCat

universe w

/-- The constant extension data: every component is `C`, and the product is the tensor product. -/
def ExtensionData.constant {k : Type w} [Field k] (C : FinTensorCat.{w, w, w + 1} k) (G : Type w)
    [Group G] : ExtensionData C G where
  component _ := FinBimodCat.regular C
  product _ := FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)
  assoc _ _ _ _ := BimodClass.leftUnitAssocIso (FinBimodCat.regular C)
  pentagon _ _ _ _ _ _ _ _ _ _ (a : C.carrier) (b : C.carrier) (c : C.carrier) (d : C.carrier) :=
    MonoidalCategory.pentagon a b c d
  unit := 𝟙 (FinBimodCat.regular C)
  unit_isEquivalence := inferInstanceAs (𝟭 C.carrier).IsEquivalence
  leftUnit _ _ := Iso.refl _
  isInducedIso_leftUnit _ := FinBimodCat.Composite.isInducedIso_refl _
  rightUnit _ _ := Iso.refl _
  isInducedIso_rightUnit _ := FinBimodCat.Composite.isInducedIso_refl _
  triangle _ (a : C.carrier) (b : C.carrier) (c : C.carrier) :=
    show 𝟙 (a ⊗ b) ▷ c ≫ (α_ a b c).hom = (α_ a b c).hom ≫ a ◁ 𝟙 (b ⊗ c) by simp

end Published5

end
