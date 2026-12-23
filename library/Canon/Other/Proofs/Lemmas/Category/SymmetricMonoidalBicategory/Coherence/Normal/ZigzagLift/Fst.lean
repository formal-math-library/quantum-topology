import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ExchangeMoves
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.RobustMoves
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.SlideMoves
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ZigzagLift.CellsFst

/-!
# Zigzags on the first letter with letters in front

With a letter in front, the zigzag on the first letter of a pair is straightened behind the
passage of that letter, so it is robust as soon as it is compatible with reduction at the head.

## Main definitions

* `ElbowMove.shiftZigzagFst`: the straightening with a letter in front, by slides.

## Main results

* `eval_shiftZigzagFst`: the two straightenings agree.
* `PairNormal.isRobust_zigzagFst_of_compatible`: the straightening is robust.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O}

/-- A letter passes the zigzag on the first letter of a pair by slides and a braid move. -/
def ElbowMove.zigzagFstPass (a b x : O) (L : List O) :
    ElbowMove a b
      (.cons (.cons x (.cons a (.of (.coev L)))) (.cons (.cons x (.cons a (.swap a b L)))
        (.cons (.cons x (.of (.ev (a :: L)))) (.single (.swap x a L)))))
      (.cons (.swap x a L) (.cons (.cons a (.of (.coev (x :: L))))
        (.cons (.cons a (.swap a b (x :: L))) (.single (.of (.ev (a :: x :: L))))))) :=
  let C : Layer (ElbowLayer a b) _ _ := .cons x (.cons a (.of (.coev L)))
  let W : Layer (ElbowLayer a b) _ _ := .cons x (.cons a (.swap a b L))
  let T₁ : Layer (ElbowLayer a b) _ _ := .cons a (.swap x b (a :: L))
  let t : Layer (ElbowLayer a b) _ _ := .cons a (.cons b (.swap x a L))
  let E : Layer (ElbowLayer a b) _ _ := .of (.ev (a :: x :: L))
  let S₀ : Layer (ElbowLayer a b) _ _ := .cons a (.swap x a (b :: L))
  let S₁ : Layer (ElbowLayer a b) _ _ := .cons a (.cons a (.swap x b L))
  let Wy : Layer (ElbowLayer a b) _ _ := .cons a (.swap a b (x :: L))
  .trans (.prepend C (.prepend W
      (.append (.symm (.slideEv x (a :: L))) (.single (.swap x a L)))))
    (.trans (.prepend C (.prepend W (.prepend (.swap x a (b :: a :: L)) (.prepend T₁
        (.symm (.natEv (.swap x a L)))))))
      (.trans (.prepend C (.append
          (.ofMove (.symm (.slide x a (.swap (G := ElbowLayer a b) a b L))))
          (.cons T₁ (.cons t (.single E)))))
        (.trans (.prepend C (.prepend (.swap x a (a :: b :: L))
            (.append (.lift a (.ofMove (.symm (.braid x a b L)))) (.single E))))
          (.trans (.append
              (.ofMove (.symm (.slide x a (.of (ElbowLayer.coev (a := a) (b := b) L)))))
              (.cons S₀ (.cons S₁ (.cons Wy (.single E)))))
            (.prepend (.swap x a L) (.append (.lift a (.slideCoev x L))
              (.cons Wy (.single E))))))))

/-- The straightened zigzag on the first letter of a pair, with a letter in front, by slides. -/
def ElbowMove.shiftZigzagFst (a b x : O) (L : List O) :
    ElbowMove a b
      (.cons (.cons x (.cons a (.of (.coev L)))) (.cons (.cons x (.cons a (.swap a b L)))
        (.single (.cons x (.of (.ev (a :: L)))))))
      (.nil (x :: a :: L)) :=
  .trans
    (.prepend (.cons x (.cons a (.of (.coev L)))) (.prepend (.cons x (.cons a (.swap a b L)))
      (.prepend (.cons x (.of (.ev (a :: L)))) (.symm (.ofMove (.involution x a L))))))
    (.trans (.append (.zigzagFstPass a b x L) (.single (.swap a x L)))
      (.trans (.prepend (.swap x a L) (.append (.zigzagFst (x :: L)) (.single (.swap a x L))))
        (.ofMove (.involution x a L))))

variable {e : tensorObj (obj a) (obj b) ⟶ unit} {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

/-- The slide past an inserted pair with a letter in front. -/
theorem eval_liftSlideCoev (y x : O) (L : List O) :
    (ElbowMove.lift y (.slideCoev x L) : ElbowMove a b _ _).eval (ElbowIsos.ofCusps φ' φ) =
      whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫
        (comp₃TensorLeft (obj y) _ _ _ ≪≫
          tensorIso (Iso.refl _) (coevHeadSlide c (obj x) (nest obj L))) ≪≫ (ρ_ _).symm := by
  ext
  simp only [ElbowMove.eval, Layers.evalLift_triple, evalLift_single]
  simp only [ElbowIsos.ofCusps, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc]
  congr 1
  simp
  dsimp only [Layers.eval, Layer.eval, ElbowLayer.eval, nest]
  congr 3
  erw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
  simp
  erw [← tensor.map₂_comp, ← tensor.map₂_comp]
  simp

/-- The braid move undone with a letter in front. -/
theorem eval_liftBraid (y x : O) (L : List O) :
    (ElbowMove.lift y (.ofMove (.symm (.braid (G := ElbowLayer a b) x a b L))) :
        ElbowMove a b _ _).eval (ElbowIsos.ofCusps φ' φ) =
      whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫
        (comp₃TensorLeft (obj y) _ _ _ ≪≫
          tensorIso (Iso.refl _) (swapHeadBraid (obj x) (obj a) (obj b) (nest obj L)).symm ≪≫
          (comp₃TensorLeft (obj y) _ _ _).symm) ≪≫
        (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _))).symm := by
  ext
  simp only [ElbowMove.eval, Move.eval, Layers.evalLift_triple]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc]
  congr 1
  simp
  dsimp only [Layers.eval, Layer.eval, ElbowLayer.eval, nest]
  congr 3
  erw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
  simp
  erw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
  simp
  erw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
  simp

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- The passage of a zigzag by slides is the composite of the passages of its layers. -/
theorem eval_zigzagFstPass (x : O) (L : List O) :
    (ElbowMove.zigzagFstPass a b x L).eval (ElbowIsos.ofCusps φ' φ) =
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫ (α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (comp₃TensorLeft (obj x) _ _ _) _ ≪≫
        BicatSquare.passComp (coevUnderPassage c (obj x) (obj a) (nest obj L))
          (BicatSquare.passComp
            (BicatSquare.passUnder (obj a) (braidFace (obj x) (obj a) (obj b) (nest obj L)))
            (evHeadPassage e (obj x) (obj a) (nest obj L))) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _).symm)) := by
  generalize hG : BicatSquare.passComp (coevUnderPassage c (obj x) (obj a) (nest obj L)) _ = G
  have h₁ := eval_liftSlideCoev (φ' := φ') (φ := φ) a x L
  have h₂ := eval_liftBraid (φ' := φ') (φ := φ) a x L
  simp only [ElbowMove.eval] at h₁ h₂
  have hP := zigzagFstPass_conj (compTensorLeft (obj x) _ _) (compTensorLeft (obj x) _ _)
    (tensorId (obj a) (tensorObj (obj x) (nest obj L))) (compTensorLeft (obj a) _ _)
    (compTensorLeft (obj a) _ _)
    (evHeadSlide e (obj x) (tensorObj (obj a) (nest obj L))).symm
    (evHeadNat e (swapHead (obj x) (obj a) (nest obj L))).symm
    (swapHeadNat (𝟙 (obj x)) (𝟙 (obj a)) (swapHead (obj a) (obj b) (nest obj L)))
    (comp₃TensorLeft (obj a) _ _ _ ≪≫
      tensorIso (Iso.refl _) (swapHeadBraid (obj x) (obj a) (obj b) (nest obj L)).symm ≪≫
      (comp₃TensorLeft (obj a) _ _ _).symm)
    (swapHeadNat (𝟙 (obj x)) (𝟙 (obj a)) (coevHead c (nest obj L)))
    (comp₃TensorLeft (obj a) _ _ _ ≪≫
      tensorIso (Iso.refl _) (coevHeadSlide c (obj x) (nest obj L)))
  rw [coevUnderPassage_eq, evHeadPassage_eq] at hG
  simp only [BicatSquare.passUnder, braidFace] at hG
  rw [tensor_pairSquare_eq] at hG
  have hG' := (congrArg (whiskerRightIso (comp₃TensorLeft (obj x) _ _ _) _ ≪≫ ·) hG.symm).trans hP
  rw [← Iso.trans_assoc (whiskerRightIso _ _) G]
  erw [hG']
  ext
  simp only [ElbowMove.zigzagFstPass, ElbowMove.eval]
  rw [h₁, h₂]
  generalize comp₃TensorLeft (obj a) _ _ _ ≪≫
    tensorIso (Iso.refl _) (coevHeadSlide c (obj x) (nest obj L)) = γ
  generalize comp₃TensorLeft (obj a) _ _ _ ≪≫
    tensorIso (Iso.refl _) (swapHeadBraid (obj x) (obj a) (obj b) (nest obj L)).symm ≪≫
      (comp₃TensorLeft (obj a) _ _ _).symm = β
  simp only [ElbowIsos.ofCusps, Move.eval, Layers.evalAppend, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom]
  dsimp only [Layers.eval, Layer.eval, ElbowLayer.eval, nest]
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  bicategory

/-- With a letter in front, the straightened zigzag is the shifted move. -/
theorem eval_shiftZigzagFst (x : O) (L : List O) :
    (ElbowMove.lift x (.zigzagFst L) : ElbowMove a b _ _).eval (ElbowIsos.ofCusps φ' φ) =
      (ElbowMove.shiftZigzagFst a b x L).eval (ElbowIsos.ofCusps φ' φ) := by
  have h := isNatural_pass_cuspFstHead φ' (obj x) (nest obj L)
  generalize hG : BicatSquare.passComp (coevUnderPassage c (obj x) (obj a) (nest obj L)) _ = G at h
  have hc := straighten_conj (comp₃TensorLeft (obj x) _ _ _)
    (tensorIso (Iso.refl (𝟙 (obj x))) (cuspFstHead φ' (nest obj L)) ≪≫ tensorId (obj x) _)
    (cuspFstHead φ' (tensorObj (obj x) (nest obj L)))
    (swapHeadInvolution (obj x) (obj a) (nest obj L)) G
    (by
      simp only [BicatSquare.IsNatural] at h
      rw [← h]
      simp)
  have hpass := eval_zigzagFstPass (φ' := φ') (φ := φ) (a := a) (b := b) x L
  rw [hG] at hpass
  simp only [ElbowMove.shiftZigzagFst, ElbowMove.eval, Layers.evalLift_triple] at hpass ⊢
  rw [hpass]
  have hnil : (Layers.nil (G := ElbowLayer a b) (a :: L)).evalLift obj
      (ElbowLayer.eval obj e c) x = (tensorId (obj x) (nest obj (a :: L))).symm := rfl
  rw [hnil]
  have k : tensorIso (Iso.refl (𝟙 (obj x)))
        (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _))).symm ≪≫
      tensorIso (Iso.refl (𝟙 (obj x)))
        (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫ cuspFstHead φ' (nest obj L)) ≪≫
      (tensorId (obj x) (nest obj (a :: L))).symm.symm =
      tensorIso (Iso.refl (𝟙 (obj x))) (cuspFstHead φ' (nest obj L)) ≪≫ tensorId (obj x) _ := by
    ext
    simp
    erw [← tensor.map₂_comp_assoc]
    simp
  simp only [ElbowIsos.ofCusps]
  rw [Iso.trans_assoc, Iso.trans_assoc]
  erw [k]
  erw [hc]
  generalize cuspFstHead φ' (tensorObj (obj x) (nest obj L)) = θ
  generalize comp₃TensorLeft (obj x) (tensorHom (𝟙 (obj a)) (coevHead c (nest obj L)))
    (tensorHom (𝟙 (obj a)) (swapHead (obj a) (obj b) (nest obj L)))
    (evHead e (tensorObj (obj a) (nest obj L))) = K
  ext
  simp only [Move.eval, Layers.evalAppend, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom]
  dsimp only [Layers.eval, Layer.eval, ElbowLayer.eval, nest]
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  bicategory

namespace PairNormal

/-- The passage of a zigzag on the first letter is robust. -/
theorem isRobust_zigzagFstPass (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (hev : SlideTwiceEv obj e) (hcoev : SlideTwiceCoev obj c) (x : O) (L : List O) :
    IsRobust φ ((ElbowMove.zigzagFstPass a b x L).eval (ElbowIsos.ofCusps φ' φ)) := by
  have hM : ∀ {K K' : List O} {p q : Layers (ElbowLayer a b) K K'} (m : Move p q),
      IsRobust φ ((ElbowMove.ofMove m).eval (ElbowIsos.ofCusps φ' φ)) :=
    fun m => isRobust_ofMove H hφ hab hev hcoev m
  exact (((((isRobust_slideEv H hφ hab x (a :: L)).moveSymm H).moveAppend H hφ hab _).movePrepend
      H hφ hab _).movePrepend H hφ hab _).moveTrans hab
    ((((((isRobust_natEv H hφ hab (IsExchangeLayer.swap (e := e) (c := c) x a L) _).moveSymm
      H).movePrepend H hφ hab _).movePrepend H hφ hab _).movePrepend H hφ hab _).movePrepend H hφ
        hab _ |>.moveTrans hab
    ((((hM _).moveAppend H hφ hab _).movePrepend H hφ hab _).moveTrans hab
    ((((((hM _).moveLift a).moveAppend H hφ hab _).movePrepend H hφ hab _).movePrepend H hφ hab
      _).moveTrans hab
    (((hM _).moveAppend H hφ hab _).moveTrans hab
    ((((isRobust_slideCoev H hφ hab x L).moveLift a).moveAppend H hφ hab _).movePrepend H hφ hab
      _)))))

/-- Zigzags on the first letter compatible with reduction at the head are robust. -/
theorem isRobust_zigzagFst_of_compatible (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b) (hev : SlideTwiceEv obj e) (hcoev : SlideTwiceCoev obj c)
    (h : ∀ L, Compatible φ
      ((ElbowMove.zigzagFst (a := a) (b := b) L).eval (ElbowIsos.ofCusps φ' φ)))
    (L : List O) :
    IsRobust φ ((ElbowMove.zigzagFst (a := a) (b := b) L).eval (ElbowIsos.ofCusps φ' φ)) := by
  intro n
  induction n generalizing L with
  | zero => exact h L
  | succ n ih =>
    intro x
    refine cast (congrArg (IsCompatibleUnder φ n) (eval_shiftZigzagFst x L).symm) ?_
    have hinv := isRobust_ofMove H hφ hab hev hcoev (Move.involution (G := ElbowLayer a b) x a L)
    refine IsCompatibleUnder.trans hab n ?_ (IsCompatibleUnder.trans hab n ?_
      (IsCompatibleUnder.trans hab n ?_ (hinv n)))
    · exact IsCompatibleUnder.prepend H hφ hab n _ (IsCompatibleUnder.prepend H hφ hab n _
        (IsCompatibleUnder.prepend H hφ hab n _ (IsCompatibleUnder.symm H n (hinv n))))
    · exact IsCompatibleUnder.append H hφ hab n
        (isRobust_zigzagFstPass H hφ hab hev hcoev x L n) _
    · exact IsCompatibleUnder.prepend H hφ hab n _
        (IsCompatibleUnder.append H hφ hab n (ih (x :: L)) _)

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
