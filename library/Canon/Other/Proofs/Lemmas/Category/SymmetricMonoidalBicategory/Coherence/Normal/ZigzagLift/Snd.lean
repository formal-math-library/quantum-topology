import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ExchangeMoves
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.RobustMoves
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.SlideMoves
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ZigzagLift.Cells

/-!
# Zigzags on the second letter with letters in front

With a letter in front, the zigzag on the second letter of a pair is straightened behind the
passage of that letter, so it is robust as soon as it is compatible with reduction at the head.

## Main definitions

* `ElbowMove.shiftZigzagSnd`: the straightening with a letter in front, by slides.

## Main results

* `eval_shiftZigzagSnd`: the two straightenings agree.
* `PairNormal.isRobust_zigzagSnd_of_compatible`: the straightening is robust.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O}

/-- A letter passes the zigzag on the second letter of a pair by slides and a braid move. -/
def ElbowMove.zigzagSndPass (a b x : O) (L : List O) :
    ElbowMove a b
      (.cons (.cons x (.of (.coev (b :: L)))) (.cons (.cons x (.swap a b (b :: L)))
        (.cons (.cons x (.cons b (.of (.ev L)))) (.single (.swap x b L)))))
      (.cons (.swap x b L) (.cons (.of (.coev (b :: x :: L)))
        (.cons (.swap a b (b :: x :: L)) (.single (.cons b (.of (.ev (x :: L)))))))) :=
  let C : Layer (ElbowLayer a b) _ _ := .cons x (.of (.coev (b :: L)))
  let W : Layer (ElbowLayer a b) _ _ := .cons x (.swap a b (b :: L))
  let S₀ : Layer (ElbowLayer a b) _ _ := .swap x a (b :: b :: L)
  let S₁ : Layer (ElbowLayer a b) _ _ := .cons a (.swap x b (b :: L))
  let E : Layer (ElbowLayer a b) _ _ := .cons b (.of (.ev (x :: L)))
  .trans
    (.prepend C (.prepend W
      (.ofMove (.symm (.slide x b (.of (ElbowLayer.ev (a := a) (b := b) L)))))))
    (.trans (.prepend C (.prepend W (.prepend (.swap x b (a :: b :: L))
        (.lift b (.symm (.slideEv x L))))))
      (.trans (.prepend C (.append (.ofMove (.symm (.braid x a b (b :: L))))
          (.cons (.cons b (.cons a (.swap x b L))) (.single E))))
        (.trans (.prepend C (.prepend S₀ (.prepend S₁
            (.append (.ofMove (.slide a b (.swap x b L))) (.single E)))))
          (.trans (.append (.slideCoev x (b :: L))
              (.cons (.cons a (.cons b (.swap x b L)))
                (.cons (.swap a b (b :: x :: L)) (.single E))))
            (.append (.symm (.natCoev (.swap x b L)))
              (.cons (.swap a b (b :: x :: L)) (.single E)))))))

/-- The straightened zigzag on the second letter of a pair, with a letter in front, by slides. -/
def ElbowMove.shiftZigzagSnd (a b x : O) (L : List O) :
    ElbowMove a b
      (.cons (.cons x (.of (.coev (b :: L)))) (.cons (.cons x (.swap a b (b :: L)))
        (.single (.cons x (.cons b (.of (.ev L)))))))
      (.nil (x :: b :: L)) :=
  .trans
    (.prepend (.cons x (.of (.coev (b :: L)))) (.prepend (.cons x (.swap a b (b :: L)))
      (.prepend (.cons x (.cons b (.of (.ev L)))) (.symm (.ofMove (.involution x b L))))))
    (.trans (.append (.zigzagSndPass a b x L) (.single (.swap b x L)))
      (.trans (.prepend (.swap x b L) (.append (.zigzagSnd (x :: L)) (.single (.swap b x L))))
        (.ofMove (.involution x b L))))

variable {e : tensorObj (obj a) (obj b) ⟶ unit} {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

/-- The slide past a removed pair, undone and with a letter in front. -/
theorem eval_liftSlideEv (y x : O) (L : List O) :
    (ElbowMove.lift y (.symm (.slideEv x L)) : ElbowMove a b _ _).eval (ElbowIsos.ofCusps φ' φ) =
      ρ_ _ ≪≫ tensorIso (Iso.refl _) (evHeadSlide e (obj x) (nest obj L)).symm ≪≫
        (comp₃TensorLeft (obj y) _ _ _).symm ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)).symm := by
  ext
  simp only [ElbowMove.eval, Layers.evalLift_triple, evalLift_single]
  simp only [ElbowIsos.ofCusps, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc]
  congr 1
  simp
  erw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
  simp

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- The passage of a zigzag by slides is the composite of the passages of its layers. -/
theorem eval_zigzagSndPass (x : O) (L : List O) :
    (ElbowMove.zigzagSndPass a b x L).eval (ElbowIsos.ofCusps φ' φ) =
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫ (α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (comp₃TensorLeft (obj x) _ _ _) _ ≪≫
        BicatSquare.passComp (coevHeadPassage c (obj x) (obj b) (nest obj L))
          (BicatSquare.passComp
            (pairExchangeHead (obj x) (obj a) (obj b) (obj b) (nest obj L))
            (evUnderPassage e (obj x) (obj b) (nest obj L))) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _).symm)) := by
  generalize hG : BicatSquare.passComp (coevHeadPassage c (obj x) (obj b) (nest obj L)) _ = G
  have h₁ := eval_liftSlideEv (φ' := φ') (φ := φ) b x L
  simp only [ElbowMove.eval] at h₁
  have hP := zigzagPass_conj (compTensorLeft (obj x) _ _) (compTensorLeft (obj x) _ _)
    (tensorId (obj b) (tensorObj (obj x) (nest obj L))) (compTensorLeft (obj a) _ _)
    (compTensorLeft (obj b) _ _)
    (swapHeadNat (𝟙 (obj x)) (𝟙 (obj b)) (evHead e (nest obj L)))
    (tensorIso (Iso.refl (𝟙 (obj b))) (evHeadSlide e (obj x) (nest obj L)).symm ≪≫
      (comp₃TensorLeft (obj b) _ _ _).symm)
    (swapHeadBraid (obj x) (obj a) (obj b) (tensorObj (obj b) (nest obj L)))
    (swapHeadNat (𝟙 (obj a)) (𝟙 (obj b)) (swapHead (obj x) (obj b) (nest obj L))).symm
    (coevHeadSlide c (obj x) (tensorObj (obj b) (nest obj L)))
    (coevHeadNat c (swapHead (obj x) (obj b) (nest obj L)))
  rw [coevHeadPassage_eq, evUnderPassage_eq] at hG
  have hG' := (congrArg (whiskerRightIso (comp₃TensorLeft (obj x) _ _ _) _ ≪≫ ·) hG.symm).trans hP
  rw [← Iso.trans_assoc (whiskerRightIso _ _) G]
  erw [hG']
  ext
  simp only [ElbowMove.zigzagSndPass, ElbowMove.eval]
  rw [h₁]
  generalize comp₃TensorLeft (obj b) (swapHead (obj x) (obj a) (tensorObj (obj b) (nest obj L)))
    (tensorHom (𝟙 (obj a)) (swapHead (obj x) (obj b) (nest obj L)))
    (evHead e (tensorObj (obj x) (nest obj L))) = K₃
  generalize tensorIso (Iso.refl (𝟙 (obj b))) (evHeadSlide e (obj x) (nest obj L)).symm = η
  simp only [ElbowIsos.ofCusps, Move.eval, Layers.evalAppend, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom]
  dsimp only [Layers.eval, Layer.eval, ElbowLayer.eval, nest]
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  bicategory

/-- With a letter in front, the straightened zigzag is the shifted move. -/
theorem eval_shiftZigzagSnd (x : O) (L : List O) :
    (ElbowMove.lift x (.zigzagSnd L) : ElbowMove a b _ _).eval (ElbowIsos.ofCusps φ' φ) =
      (ElbowMove.shiftZigzagSnd a b x L).eval (ElbowIsos.ofCusps φ' φ) := by
  have h := isNatural_pass_cuspSndHead φ (obj x) (nest obj L)
  generalize hG : BicatSquare.passComp (coevHeadPassage c (obj x) (obj b) (nest obj L)) _ = G at h
  have hc := straighten_conj (comp₃TensorLeft (obj x) _ _ _)
    (tensorIso (Iso.refl (𝟙 (obj x))) (cuspSndHead φ (nest obj L)) ≪≫ tensorId (obj x) _)
    (cuspSndHead φ (tensorObj (obj x) (nest obj L)))
    (swapHeadInvolution (obj x) (obj b) (nest obj L)) G
    (by
      simp only [BicatSquare.IsNatural] at h
      rw [← h]
      simp)
  have hpass := eval_zigzagSndPass (φ' := φ') (φ := φ) (a := a) (b := b) x L
  rw [hG] at hpass
  simp only [ElbowMove.shiftZigzagSnd, ElbowMove.eval, Layers.evalLift_triple] at hpass ⊢
  rw [hpass]
  have hnil : (Layers.nil (G := ElbowLayer a b) (b :: L)).evalLift obj
      (ElbowLayer.eval obj e c) x = (tensorId (obj x) (nest obj (b :: L))).symm := rfl
  rw [hnil]
  have k : tensorIso (Iso.refl (𝟙 (obj x)))
        (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _))).symm ≪≫
      tensorIso (Iso.refl (𝟙 (obj x)))
        (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫ cuspSndHead φ (nest obj L)) ≪≫
      (tensorId (obj x) (nest obj (b :: L))).symm.symm =
      tensorIso (Iso.refl (𝟙 (obj x))) (cuspSndHead φ (nest obj L)) ≪≫ tensorId (obj x) _ := by
    ext
    simp
    erw [← tensor.map₂_comp_assoc]
    simp
  simp only [ElbowIsos.ofCusps]
  rw [Iso.trans_assoc, Iso.trans_assoc]
  erw [k]
  erw [hc]
  generalize cuspSndHead φ (tensorObj (obj x) (nest obj L)) = θ
  generalize comp₃TensorLeft (obj x) (coevHead c (tensorObj (obj b) (nest obj L)))
    (swapHead (obj a) (obj b) (tensorObj (obj b) (nest obj L)))
    (tensorHom (𝟙 (obj b)) (evHead e (nest obj L))) = K
  ext
  simp only [Move.eval, Layers.evalAppend, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom]
  dsimp only [Layers.eval, Layer.eval, ElbowLayer.eval, nest]
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  bicategory

namespace PairNormal

/-- The passage of a zigzag on the second letter is robust. -/
theorem isRobust_zigzagSndPass (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (hev : SlideTwiceEv obj e) (hcoev : SlideTwiceCoev obj c) (x : O) (L : List O) :
    IsRobust φ ((ElbowMove.zigzagSndPass a b x L).eval (ElbowIsos.ofCusps φ' φ)) := by
  have hM : ∀ {K K' : List O} {p q : Layers (ElbowLayer a b) K K'} (m : Move p q),
      IsRobust φ ((ElbowMove.ofMove m).eval (ElbowIsos.ofCusps φ' φ)) :=
    fun m => isRobust_ofMove H hφ hab hev hcoev m
  exact ((((hM _).movePrepend H hφ hab _).movePrepend H hφ hab _)).moveTrans hab
    ((((((isRobust_slideEv H hφ hab x L).moveSymm H).moveLift b).movePrepend H hφ hab
      _).movePrepend H hφ hab _).movePrepend H hφ hab _ |>.moveTrans hab
    ((((hM _).moveAppend H hφ hab _).movePrepend H hφ hab _).moveTrans hab
    ((((((hM _).moveAppend H hφ hab _).movePrepend H hφ hab _).movePrepend H hφ hab
      _).movePrepend H hφ hab _).moveTrans hab
    (((isRobust_slideCoev H hφ hab x (b :: L)).moveAppend H hφ hab _).moveTrans hab
    (((isRobust_natCoev H hφ hab (IsExchangeLayer.swap (e := e) (c := c) x b L) _).moveSymm
      H).moveAppend H hφ hab _)))))

/-- Zigzags on the second letter compatible with reduction at the head are robust. -/
theorem isRobust_zigzagSnd_of_compatible (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b) (hev : SlideTwiceEv obj e) (hcoev : SlideTwiceCoev obj c)
    (h : ∀ L, Compatible φ
      ((ElbowMove.zigzagSnd (a := a) (b := b) L).eval (ElbowIsos.ofCusps φ' φ)))
    (L : List O) :
    IsRobust φ ((ElbowMove.zigzagSnd (a := a) (b := b) L).eval (ElbowIsos.ofCusps φ' φ)) := by
  intro n
  induction n generalizing L with
  | zero => exact h L
  | succ n ih =>
    intro x
    refine cast (congrArg (IsCompatibleUnder φ n) (eval_shiftZigzagSnd x L).symm) ?_
    have hinv := isRobust_ofMove H hφ hab hev hcoev (Move.involution (G := ElbowLayer a b) x b L)
    refine IsCompatibleUnder.trans hab n ?_ (IsCompatibleUnder.trans hab n ?_
      (IsCompatibleUnder.trans hab n ?_ (hinv n)))
    · exact IsCompatibleUnder.prepend H hφ hab n _ (IsCompatibleUnder.prepend H hφ hab n _
        (IsCompatibleUnder.prepend H hφ hab n _ (IsCompatibleUnder.symm H n (hinv n))))
    · exact IsCompatibleUnder.append H hφ hab n
        (isRobust_zigzagSndPass H hφ hab hev hcoev x L n) _
    · exact IsCompatibleUnder.prepend H hφ hab n _
        (IsCompatibleUnder.append H hφ hab n (ih (x :: L)) _)

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
