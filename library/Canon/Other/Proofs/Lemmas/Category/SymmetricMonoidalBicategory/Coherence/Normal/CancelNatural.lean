import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.CancellationNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.CancelRegauge

/-!
# The cancellation of crossed pairs is natural in words

When parallel moves name one 2-cell, every move carrying a word through a crossing names the square
of the crossing, and the cancellation of crossed pairs is natural in the word.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} (obj : O → M)

/-- A square of words with a letter put in front. -/
@[reducible]
def SwapMove.liftSquare (x : O) {L₁ L₂ L₃ L₄ : List O} {f : SwapWord L₁ L₂} {g : SwapWord L₂ L₄}
    {u : SwapWord L₁ L₃} {k : SwapWord L₃ L₄} (m : SwapMove (.comp f g) (.comp u k)) :
    SwapMove (.comp (.lift x f) (.lift x g)) (.comp (.lift x u) (.lift x k)) :=
  .trans (.liftComp x f g) (.trans (.lift x m) (.symm (.liftComp x u k)))

/-- Two squares of words pasted. -/
@[reducible]
def SwapMove.pasteSquares {L₁ L₂ L₃ L₄ L₅ L₆ : List O} {f : SwapWord L₁ L₂}
    {u : SwapWord L₁ L₃} {v : SwapWord L₂ L₄} {g : SwapWord L₃ L₄} {u' : SwapWord L₃ L₅}
    {v' : SwapWord L₄ L₆} {h : SwapWord L₅ L₆} (m : SwapMove (.comp f v) (.comp u g))
    (n : SwapMove (.comp g v') (.comp u' h)) :
    SwapMove (.comp f (.comp v v')) (.comp (.comp u u') h) :=
  .trans (.symm (.assoc f v v')) (.trans (.whiskerRight m v') (.trans (.assoc u g v')
    (.trans (.whiskerLeft u n) (.symm (.assoc u u' h)))))

/-- A lifted square of words names the tensor product of its square with an identity. -/
theorem SwapMove.eval_liftSquare (x : O) {L₁ L₂ L₃ L₄ : List O} {f : SwapWord L₁ L₂}
    {g : SwapWord L₂ L₄} {u : SwapWord L₁ L₃} {k : SwapWord L₃ L₄}
    (m : SwapMove (.comp f g) (.comp u k)) :
    (SwapMove.liftSquare x m).eval obj =
      BicatSquare.tensor (BicatSquare.id (𝟙 (obj x)))
        (u := 𝟙 (obj x)) (v := 𝟙 (obj x)) (f := 𝟙 (obj x)) (g := 𝟙 (obj x))
        (m.eval obj : BicatSquare (u.eval obj) (g.eval obj) (f.eval obj) (k.eval obj)) := by
  ext
  simp only [SwapMove.eval, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc, unitors_equal]
  erw [← reassoc_of% (HomFunctor.tensorHom₂_comp (B := M)),
    ← reassoc_of% (HomFunctor.tensorHom₂_comp (B := M))]
  simp

variable {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

/-- The move carrying a word through the crossing of two pairs at the head. -/
@[reducible]
def crossSlideMove (a b : O) {K K' : List O} (v : SwapWord K K') :
    SwapMove (.comp (.lift a (.lift b (.lift a (.lift b v)))) (pairCross a b K'))
      (.comp (pairCross a b K) (.lift a (.lift b (.lift a (.lift b v))))) :=
  SwapMove.liftSquare a (SwapMove.pasteSquares (.symm (.slide b a (.lift b v)))
    (SwapMove.pasteSquares (SwapMove.liftSquare a (.symm (.slide b b v)))
      (.symm (.slide a b (.lift b v)))))

/-- The move carrying a word through a crossing names the square of the crossing. -/
theorem eval_crossSlideMove {K K' : List O} (v : SwapWord K K') :
    (crossSlideMove a b v).eval obj = crossHeadNat (obj a) (obj b) (v.eval obj) := by
  simp only [crossSlideMove, SwapMove.eval_liftSquare]
  rw [show (SwapMove.pasteSquares (.symm (.slide b a (.lift b v)))
      (SwapMove.pasteSquares (SwapMove.liftSquare a (.symm (.slide b b v)))
        (.symm (.slide a b (.lift b v))))).eval obj =
      BicatSquare.paste (swapHeadNat (𝟙 (obj b)) (𝟙 (obj a)) ((SwapWord.lift b v).eval obj))
        (BicatSquare.paste ((SwapMove.liftSquare a (.symm (.slide b b v))).eval obj)
          (swapHeadNat (𝟙 (obj a)) (𝟙 (obj b)) ((SwapWord.lift b v).eval obj))) from rfl,
    SwapMove.eval_liftSquare]
  rfl

variable {obj}

/-- When parallel moves name one 2-cell, the cancellation of crossed pairs is natural in words. -/
theorem cancelNatural (H : GaugeCoherent obj c)
    (φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)) : CancelNatural φ := by
  intro K K' v k
  rw [H.thin k (crossSlideMove a b v), eval_crossSlideMove]
  exact (pairCancel_natural φ (v.eval obj)).trans_id

end Canon.SymmetricMonoidalBicategoryData
