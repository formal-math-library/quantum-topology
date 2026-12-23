import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.CancelNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Robust
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Congruence

/-!
# Robust cells form a congruence

The cells that stay compatible with reduction under letters in front form a congruence on paths of
layers with elbows.

## Main results

* `PairNormal.isLayerCongruence_isRobust`.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

/-- Robust cells form a congruence on paths of layers with elbows. -/
theorem PairNormal.isLayerCongruence_isRobust (H : GaugeCoherent obj c) (hab : a ≠ b) :
    IsLayerCongruence (obj := obj) (hom := ElbowLayer.eval obj e c)
      (fun {_ _ _ _} m => PairNormal.IsRobust φ m) where
  refl p := PairNormal.isRobust_refl H (cancelNatural H φ) p
  symm h := h.symm H
  trans h h' := h.trans hab h'
  prepend f _ _ _ h := h.prepend H (cancelNatural H φ) hab f
  append r h := h.append H (cancelNatural H φ) hab r
  lift x _ _ _ _ _ h := h.lift x

end Canon.SymmetricMonoidalBicategoryData
