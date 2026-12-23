import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.CancellationZigzag
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowMoves

/-!
# A letter slides past an inserted and removed pair

A factor in front of an inserted and removed pair slides behind it: the removal is turned into
exchanges and a removal behind the factor, and the exchanges are absorbed by the insertion.

## Main definitions

* `circleSlide`, `circleSlideTwice`: one, or two factors, slide past a circle.
* `ElbowMove.circleSlide`: the move of one letter.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M] {a b : M}

/-- A factor slides past an inserted and removed pair. -/
def circleSlide (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj a b) (x z : M) :
    tensorHom (𝟙 x) (coevHead c z ≫ evHead e z) ≅
      coevHead c (tensorObj x z) ≫ evHead e (tensorObj x z) :=
  (compTensorLeft x (coevHead c z) (evHead e z)).symm ≪≫
    whiskerLeftIso _ ((evHeadSlide e x z).symm ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (coevHeadSlide c x z) _

/-- Two factors slide past an inserted and removed pair. -/
def circleSlideTwice (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj a b) (x y z : M) :
    tensorHom (𝟙 x) (tensorHom (𝟙 y) (coevHead c z ≫ evHead e z)) ≅
      coevHead c (tensorObj x (tensorObj y z)) ≫ evHead e (tensorObj x (tensorObj y z)) :=
  tensorIso (Iso.refl _) (circleSlide e c y z) ≪≫ circleSlide e c x (tensorObj y z)

/-- A letter in front of an inserted and removed pair slides behind it. -/
def ElbowMove.circleSlide {O : Type o} {a b : O} (x : O) (L : List O) :
    ElbowMove a b (.cons (.cons x (.of (.coev L))) (.single (.cons x (.of (.ev L)))))
      (.cons (.of (.coev (x :: L))) (.single (.of (.ev (x :: L))))) :=
  .trans (.prepend (.cons x (.of (.coev L))) (.symm (.slideEv x L)))
    (.append (.slideCoev x L) (.single (.of (.ev (x :: L)))))

variable {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

/-- The move names the slide, up to the units of paths. -/
theorem eval_circleSlide (φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a))
    (φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)) (x : O) (L : List O) :
    (ElbowMove.circleSlide (a := a) (b := b) x L).eval (ElbowIsos.ofCusps φ' φ) =
      whiskerLeftIso _ (ρ_ _) ≪≫ compTensorLeft (obj x) _ _ ≪≫
        SymmetricMonoidalBicategoryData.circleSlide e c (obj x) (nest obj L) ≪≫
        whiskerLeftIso _ (ρ_ _).symm := by
  ext
  simp [ElbowMove.circleSlide, ElbowMove.eval, SymmetricMonoidalBicategoryData.circleSlide,
    ElbowIsos.ofCusps, Layers.evalAppend]
  dsimp [Layers.eval, Layer.eval]
  bicategory

end Canon.SymmetricMonoidalBicategoryData
