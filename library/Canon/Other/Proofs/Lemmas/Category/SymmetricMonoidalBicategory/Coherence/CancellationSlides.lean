import Canon.Other.Proofs.Lemmas.Category.Bicategory.Pseudofunctor.Contraction
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Cancellation
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.Inverse
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.TensorLeftThree
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Thin

/-!
# The cancellation of crossed pairs as slides around a zigzag

The cancellation of two crossed pairs is the first letter of the inserted pair slid past the other
pair and back, around the zigzag on the second letter with that letter in front. The words of
exchanges differ by a move, and any move will do.

## Main results

* `pairCancel_eq_slides`: the cancellation in this form.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory SymmetricMonoidalHomomorphism

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

/-- The word of exchanges which carries two crossed pairs through the slides of their first
letter. -/
abbrev crossSlideWord (a b : O) (Z : List O) :
    SwapWord (a :: b :: a :: b :: Z) (a :: b :: a :: b :: Z) :=
  .comp (.comp (.lift a (.swap b a (b :: Z))) (.swap a a (b :: b :: Z)))
    (.comp (.lift a (.swap a b (b :: Z)))
      (.comp (.lift a (.comp (.swap b a (b :: Z)) (.lift a (.swap b b Z))))
        (.comp (.swap a a (b :: b :: Z)) (.lift a (.swap a b (b :: Z))))))

/-- The cancellation of crossed pairs is the zigzag with a letter in front, between slides. -/
theorem pairCancel_eq_slides
    (φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)) (Z : List O)
    (ν : SwapMove (pairCross a b Z) (crossSlideWord a b Z)) :
    (pairCancel φ (nest obj Z)).hom =
      𝟙 _ ⊗≫ coevHead c _ ◁ (ν.eval obj).hom ▷ evHead e (nest obj (a :: b :: Z)) ⊗≫
        (coevHeadShift c (obj a) (nest obj (b :: Z))).inv ▷
          ((SwapWord.comp (.lift a (.swap a b (b :: Z)))
            (.comp (.lift a (.comp (.swap b a (b :: Z)) (.lift a (.swap b b Z))))
              (.comp (.swap a a (b :: b :: Z)) (.lift a (.swap a b (b :: Z)))))).eval obj ≫
            evHead e (nest obj (a :: b :: Z))) ⊗≫
        tensorHom (𝟙 (obj a)) (coevHead c (nest obj (b :: Z))) ◁
          (tensorHom (𝟙 (obj a)) (swapHead (obj a) (obj b) (nest obj (b :: Z)))) ◁
          (tensorHom (𝟙 (obj a)) ((SwapWord.comp (.swap b a (b :: Z))
            (.lift a (.swap b b Z))).eval obj) ◁
              (evHeadSlide e (obj a) (nest obj (b :: Z))).hom ≫
            (compTensorLeft (obj a) _ _).hom ≫
            tensorHom₂ (𝟙 (𝟙 (obj a))) ((α_ _ _ _).hom ≫
              (evHeadSlide e (obj b) (nest obj Z)).hom)) ⊗≫
        ((comp₃TensorLeft (obj a) _ _ _).hom ≫
          tensorHom₂ (𝟙 (𝟙 (obj a))) (cuspSndHead φ (nest obj Z)).hom ≫
          (tensorId (obj a) _).hom) := by
  have key := cancel_eq_shift (leftTensoring (obj a)) (coevHead c (nest obj (b :: Z)))
    (swapHead (obj a) (obj b) (nest obj (b :: Z))) (swapHead (obj b) (obj a) (nest obj (b :: Z)))
    (tensorHom (𝟙 (obj a)) (swapHead (obj b) (obj b) (nest obj Z)))
    (evHead e (nest obj (b :: Z))) (tensorHom (𝟙 (obj b)) (evHead e (nest obj Z)))
    (leftUnitor (nest obj (a :: b :: Z))).inv (tensorHom c (𝟙 (nest obj (a :: b :: Z))))
    (associator (obj a) (obj b) (nest obj (a :: b :: Z))).hom (evHead e (nest obj (a :: b :: Z)))
    (associator (obj a) (obj a) (nest obj (b :: b :: Z))).inv
    (tensorHom (braiding (obj a) (obj a)) (𝟙 (nest obj (b :: b :: Z))))
    (associator (obj a) (obj a) (nest obj (b :: b :: Z))).hom
    (swapHeadInvolution (obj a) (obj b) (nest obj (b :: Z)))
    (evHeadSlide e (obj b) (nest obj Z)) (cuspSndHead φ (nest obj Z))
    (coevHeadSlide c (obj a) (nest obj (b :: Z))) (evHeadSlide e (obj a) (nest obj (b :: Z)))
    (swapHeadNat (𝟙 (obj a)) (𝟙 (obj a)) (swapHead (obj b) (obj b) (nest obj Z))).symm
    (swapHeadInvolution (obj a) (obj a) (nest obj (b :: b :: Z)))
    (ν.eval obj) ?hh
  case hh =>
    let Sab : SwapWord (a :: b :: b :: Z) (b :: a :: b :: Z) := .swap a b (b :: Z)
    let Sbb : SwapWord (a :: b :: b :: Z) (a :: b :: b :: Z) := .lift a (.swap b b Z)
    let Sba : SwapWord (b :: a :: b :: Z) (a :: b :: b :: Z) := .swap b a (b :: Z)
    let Saa : SwapWord (a :: a :: b :: b :: Z) (a :: a :: b :: b :: Z) := .swap a a (b :: b :: Z)
    let mL : SwapMove (.comp Saa (.comp (.lift a Sab) (pairCross a b Z)))
        (.comp (.lift a Sab) (.comp (.lift a Sba)
          (.comp (.lift a Sbb) (.comp Saa (.lift a Sab))))) :=
      (SwapMove.whiskerLeft Saa ((SwapMove.liftComp a Sab (.comp Sba (.comp Sbb Sab))).trans
        ((SwapMove.lift a ((SwapMove.assoc Sab Sba (.comp Sbb Sab)).symm.trans
          ((SwapMove.whiskerRight (.involution a b (b :: Z)) _).trans (.leftUnit _)))).trans
          (SwapMove.liftComp a Sbb Sab).symm))).trans
      ((SwapMove.assoc _ _ _).symm.trans
      ((SwapMove.whiskerRight (SwapMove.slide a a (.swap b b Z)) (.lift a Sab)).trans
      ((SwapMove.assoc _ _ _).trans
      ((SwapMove.leftUnit _).symm.trans
      ((SwapMove.whiskerRight ((SwapMove.liftId a _).symm.trans
        ((SwapMove.lift a (SwapMove.involution a b (b :: Z)).symm).trans
          (SwapMove.liftComp a Sab Sba).symm)) _).trans
        (SwapMove.assoc _ _ _))))))
    let mR : SwapMove (.comp Saa (.comp (.lift a Sab) (pairCross a b Z)))
        (.comp (.lift a Sab) (.comp (.lift a Sba)
          (.comp (.lift a Sbb) (.comp Saa (.lift a Sab))))) :=
      (SwapMove.whiskerLeft Saa (SwapMove.whiskerLeft (.lift a Sab) ν)).trans
      ((SwapMove.whiskerLeft Saa ((SwapMove.whiskerLeft (.lift a Sab) (.assoc _ _ _)).trans
        (SwapMove.assoc _ _ _).symm)).trans
      ((SwapMove.whiskerLeft Saa ((SwapMove.whiskerRight ((SwapMove.liftComp a Sab Sba).trans
        ((SwapMove.lift a (.involution a b (b :: Z))).trans (.liftId a _))) _).trans
          (.leftUnit _))).trans
      ((SwapMove.assoc _ _ _).symm.trans
      ((SwapMove.whiskerRight (.involution a a (b :: b :: Z)) _).trans
      ((SwapMove.leftUnit _).trans
      ((SwapMove.whiskerLeft (.lift a Sab) (SwapMove.whiskerRight
        (SwapMove.liftComp a Sba Sbb).symm _)).trans
        (SwapMove.whiskerLeft (.lift a Sab) (.assoc _ _ _))))))))
    have h := SwapMove.eval_eq obj mL mR
    have hmap : ∀ {p q : M} {f g : p ⟶ q} (η : f ≅ g),
        tensorIso (Iso.refl (𝟙 (obj a))) η = (leftTensoring (obj a)).map₂Iso η := fun η => rfl
    have hc : ∀ {L L' L'' : List O} (u : SwapWord L L') (u' : SwapWord L' L''),
        compTensorLeft (obj a) (u.eval obj) (u'.eval obj) =
          ((leftTensoring (obj a)).mapComp (u.eval obj) (u'.eval obj)).symm :=
      fun u u' => SymmetricMonoidalHomomorphism.compTensorLeft_eq _ _ _
    simp only [mL, mR, Sab, Sba, Sbb, Saa, SwapMove.eval, hc, hmap, ← leftTensoring_mapId] at h
    simp only [SwapWord.eval] at h
    exact h
  simp only [pairCancel, pairCancelSnd, coevHeadShift, comp₃TensorLeft_eq_map₃Iso,
    SymmetricMonoidalHomomorphism.compTensorLeft_eq, ← leftTensoring_mapId]
  exact key

end Canon.SymmetricMonoidalBicategoryData
