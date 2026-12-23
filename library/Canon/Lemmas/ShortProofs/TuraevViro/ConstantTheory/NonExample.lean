/-
The constant homomorphism is not the extended Turaev–Viro theory.
-/
import Canon.Lemmas.Supplements.TuraevViro.ConstantCircle
import Canon.TuraevViro.ExtendedTheory

/-!
# A homomorphism that is not the extended Turaev–Viro theory

The constant homomorphism at the unit category is a symmetric monoidal homomorphism out of the
bordism bicategory.  The twist of its balanced category of the circle is trivial, so it is not the
extended Turaev–Viro theory of a category whose Drinfeld centre has an invertible object with a
non-trivial twist.

* `ShortProofs.TuraevViroConstant.not_isExtendedTheory_constHom`: the non-example.
-/

universe v u

open CategoryTheory Limits MonoidalCategory BordismB TensorCat
open BordismPresentation.DeligneUnit

noncomputable section

namespace ShortProofs.TuraevViroConstant

variable {k : Type} [Field k] [IsAlgClosed k]
  (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The constant homomorphism at the unit category is not the extended Turaev–Viro theory of a
category whose Drinfeld centre has an invertible object with a scalar different from `1` as its
twist: colours are twisted on the circle as in the centre. -/
theorem not_isExtendedTheory_constHom
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) {X Y : DrinfeldCenter C}
    (i : X ⊗ Y ≅ 𝟙_ (DrinfeldCenter C)) {c : k} (hc : c ≠ 1)
    (hX : (TuraevViro.centreTwist C).hom.app X = c • 𝟙 X) :
    ¬ TuraevViro.IsExtendedTheory
      (constHom.{_, _, _, v, max u v} k (BordismBicat 1)) C r D := by
  rintro ⟨⟨⟨P, hP⟩, h⟩, -⟩
  exact Supplements.ConstantCircle.not_exists_preservesTwist P i hc hX (h P hP)

end ShortProofs.TuraevViroConstant
