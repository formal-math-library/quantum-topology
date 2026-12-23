import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.OutsideFar
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.SlideMoves

/-!
# The zigzag on the second letter moves along exchanges

The straightened zigzag is natural in what follows it. Hence its compatibility with reduction at
one normal form passes to the normal forms reached by exchanges behind the letter `b`.

## Main definitions

* `ElbowMove.zigzagSndNat`: the zigzag carried across a layer.

## Main results

* `PairNormal.CompatibleAt.zigzagSnd_word`: compatibility of the zigzag along a word of exchanges.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O}

/-- A layer behind the second letter passes the insertion, exchange and removal of a zigzag. -/
def ElbowMove.zigzagSndNat {L L' : List O} (f : Layer (ElbowLayer a b) L L') :
    ElbowMove a b
      (.cons (.cons b f) (.cons (.of (.coev (b :: L')))
        (.cons (.swap a b (b :: L')) (.single (.cons b (.of (.ev L')))))))
      (.cons (.of (.coev (b :: L))) (.cons (.swap a b (b :: L))
        (.cons (.cons b (.of (.ev L))) (.single (.cons b f))))) :=
  .trans
    (.append (.natCoev (.cons b f))
      (.cons (.swap a b (b :: L')) (.single (.cons b (.of (.ev L'))))))
    (.trans
      (.prepend (.of (.coev (b :: L)))
        (.append (.ofMove (.symm (.slide a b (.cons b f)))) (.single (.cons b (.of (.ev L'))))))
      (.prepend (.of (.coev (b :: L))) (.prepend (.swap a b (b :: L)) (.lift b (.natEv f)))))

variable {e : tensorObj (obj a) (obj b) ⟶ unit} {c : unit ⟶ tensorObj (obj a) (obj b)}

/-- The zigzag behind a layer is the zigzag in front of it, the layer carried across. -/
theorem eval_zigzagSndNat (φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a))
    (φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)) {L L' : List O}
    (f : Layer (ElbowLayer a b) L L') :
    (ElbowMove.prepend (.cons b f) (.zigzagSnd L')).eval (ElbowIsos.ofCusps φ' φ) =
      (ElbowMove.trans (.zigzagSndNat f) (.append (.zigzagSnd L) (.single (.cons b f)))).eval
        (ElbowIsos.ofCusps φ' φ) := by
  let F := f.eval obj (ElbowLayer.eval obj e c)
  have hπ := cuspSndHead_natural φ F
  have hs : ((ElbowMove.lift b (.natEv f)) : ElbowMove a b _ _).eval (ElbowIsos.ofCusps φ' φ) =
      whiskerLeftIso _ (ρ_ _) ≪≫
        BicatSquare.tensor (BicatSquare.id (𝟙 (obj b))) (evHeadNat e F) ≪≫
        whiskerLeftIso _ (ρ_ _).symm :=
    Layers.liftIso_square b (f := .cons a (.cons b f)) (g := .of (.ev L'))
      (h := .of (.ev L)) (k := f) (evHeadNat e F)
  ext
  simp only [ElbowMove.eval] at hs
  simp only [ElbowMove.zigzagSndNat, ElbowMove.eval]
  rw [hs]
  dsimp only [F] at hπ ⊢
  simp only [BicatSquare.IsCompatible] at hπ
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 (obj b)))
    (evHeadNat e (f.eval obj (ElbowLayer.eval obj e c))) = S at hπ ⊢
  simp only [Move.eval, ElbowIsos.ofCusps, Layers.evalAppend, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom]
  dsimp only [Layers.eval, Layer.eval, ElbowLayer.eval, nest, BicatSquare.id, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso, whiskerRightIso] at hπ ⊢
  refine Eq.trans ?_ (Eq.trans (congrArg (fun η => 𝟙 _ ⊗≫ η ⊗≫ 𝟙 _) hπ) ?_) <;> bicategory

namespace PairNormal

variable {φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

variable (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
  (hslide : ∀ (x y : O) {L L' : List O} (f : Layer (ElbowLayer a b) L L'),
    IsRobust φ ((Move.slide x y f).eval obj (ElbowLayer.eval obj e c)))

include H hφ hab hslide

/-- Compatibility of the zigzag passes across an exchange behind the second letter. -/
theorem CompatibleAt.zigzagSnd_exchange {L L' : List O} {f : Layer (ElbowLayer a b) L L'}
    {v : SwapWord L L'} {ι : v.eval obj ≅ f.eval obj (ElbowLayer.eval obj e c)}
    (hf : IsExchangeLayer obj e c f v ι) {N : PairNormal a b (b :: L)}
    (h : CompatibleAt φ N ((ElbowMove.zigzagSnd (a := a) L).eval (ElbowIsos.ofCusps φ' φ))) :
    CompatibleAt φ (N.appendWord (.lift b v))
      ((ElbowMove.zigzagSnd (a := a) L').eval (ElbowIsos.ofCusps φ' φ)) := by
  refine CompatibleAt.of_prepend ((hf.cons b).steps N) ?_
  have hm : IsRobust φ ((ElbowMove.zigzagSndNat f).eval (ElbowIsos.ofCusps φ' φ)) :=
    IsRobust.trans hab
      (IsRobust.append H hφ hab (isRobust_natCoev H hφ hab (hf.cons b) _) _)
      (IsRobust.trans hab
        (IsRobust.prepend H hφ hab _
          (IsRobust.append H hφ hab (IsRobust.symm H (hslide a b (.cons b f))) _))
        (IsRobust.prepend H hφ hab _ (IsRobust.prepend H hφ hab _
          ((isRobust_natEv H hφ hab hf _).lift b))))
  exact (congrArg (CompatibleAt φ N) (eval_zigzagSndNat φ' φ f)).mpr
    (CompatibleAt.trans hab (Compatible.compatibleAt hm.compatible N)
      (CompatibleAt.append H hφ hab h (.single (.cons b f))))

/-- Compatibility of the zigzag passes along a word of exchanges behind the second letter. -/
theorem CompatibleAt.zigzagSnd_word {L L' : List O} (u : SwapWord L L')
    {N : PairNormal a b (b :: L)}
    (h : CompatibleAt φ N ((ElbowMove.zigzagSnd (a := a) L).eval (ElbowIsos.ofCusps φ' φ))) :
    CompatibleAt φ (N.appendWord (.lift b u))
      ((ElbowMove.zigzagSnd (a := a) L').eval (ElbowIsos.ofCusps φ' φ)) := by
  have hu := isExchangePath_path (obj := obj) (e := e) (c := c) u
  generalize u.pathIso (ElbowLayer.eval obj e c) = ι at hu
  generalize u.path = p at ι hu
  induction hu with
  | nil L =>
    exact CompatibleAt.of_related H hφ hab
      (Related.moveWord ((SwapMove.whiskerLeft _ (SwapMove.liftId b L)).trans (.rightUnit _))) h
  | @cons L L' L'' f v ι hf p u ι' hp ih =>
    exact CompatibleAt.of_related H hφ hab
      (Related.moveWord ((SwapMove.whiskerLeft _ (SwapMove.liftComp b v u).symm).trans
        (.symm (.assoc _ _ _))))
      (ih (CompatibleAt.zigzagSnd_exchange H hφ hab hslide hf h))
  | move hp m ih =>
    exact CompatibleAt.of_related H hφ hab
      (Related.moveWord (SwapMove.whiskerLeft _ (SwapMove.lift b m))) (ih h)

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
