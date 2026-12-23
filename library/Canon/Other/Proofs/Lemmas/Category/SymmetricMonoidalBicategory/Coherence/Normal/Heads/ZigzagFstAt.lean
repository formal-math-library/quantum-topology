import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.OutsideFar
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.SlideMoves

/-!
# The zigzag on the first letter moves along exchanges

The straightened zigzag is natural in what follows it. Hence its compatibility with reduction at
one normal form passes to the normal forms reached by exchanges behind the letter `a`.

## Main definitions

* `ElbowMove.zigzagFstNat`: the zigzag carried across a layer.

## Main results

* `PairNormal.CompatibleAt.zigzagFst_word`: compatibility of the zigzag along a word of exchanges.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O}

/-- A layer behind the first letter passes the insertion, exchange and removal of a zigzag. -/
def ElbowMove.zigzagFstNat {L L' : List O} (f : Layer (ElbowLayer a b) L L') :
    ElbowMove a b
      (.cons (.cons a f) (.cons (.cons a (.of (.coev L')))
        (.cons (.cons a (.swap a b L')) (.single (.of (.ev (a :: L')))))))
      (.cons (.cons a (.of (.coev L))) (.cons (.cons a (.swap a b L))
        (.cons (.of (.ev (a :: L))) (.single (.cons a f))))) :=
  .trans
    (.append (.lift a (.natCoev f))
      (.cons (.cons a (.swap a b L')) (.single (.of (.ev (a :: L'))))))
    (.trans
      (.prepend (.cons a (.of (.coev L)))
        (.append (.lift a (.ofMove (.symm (.slide a b f)))) (.single (.of (.ev (a :: L'))))))
      (.prepend (.cons a (.of (.coev L))) (.prepend (.cons a (.swap a b L))
        (.natEv (.cons a f)))))

variable {e : tensorObj (obj a) (obj b) ⟶ unit} {c : unit ⟶ tensorObj (obj a) (obj b)}

/-- The zigzag behind a layer is the zigzag in front of it, the layer carried across. -/
theorem eval_zigzagFstNat (φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a))
    (φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)) {L L' : List O}
    (f : Layer (ElbowLayer a b) L L') :
    (ElbowMove.prepend (.cons a f) (.zigzagFst L')).eval (ElbowIsos.ofCusps φ' φ) =
      (ElbowMove.trans (.zigzagFstNat f) (.append (.zigzagFst L) (.single (.cons a f)))).eval
        (ElbowIsos.ofCusps φ' φ) := by
  let F := f.eval obj (ElbowLayer.eval obj e c)
  have hπ := cuspFstHead_natural φ' F
  have hc : ((ElbowMove.lift a (.natCoev f)) : ElbowMove a b _ _).eval (ElbowIsos.ofCusps φ' φ) =
      whiskerLeftIso _ (ρ_ _) ≪≫
        BicatSquare.tensor (BicatSquare.id (𝟙 (obj a))) (coevHeadNat c F) ≪≫
        whiskerLeftIso _ (ρ_ _).symm :=
    Layers.liftIso_square a (f := f) (g := .of (.coev L'))
      (h := .of (.coev L)) (k := .cons a (.cons b f)) (coevHeadNat c F)
  have hs : ((ElbowMove.lift a (.ofMove (.symm (.slide a b f)))) : ElbowMove a b _ _).eval
        (ElbowIsos.ofCusps φ' φ) =
      whiskerLeftIso _ (ρ_ _) ≪≫
        BicatSquare.tensor (BicatSquare.id (𝟙 (obj a))) (swapHeadNat (𝟙 (obj a)) (𝟙 (obj b)) F) ≪≫
        whiskerLeftIso _ (ρ_ _).symm := by
    have h := Layers.liftIso_square (hom := ElbowLayer.eval obj e c) a
      (f := Layer.cons a (Layer.cons b f)) (g := .swap a b L') (h := .swap a b L)
      (k := .cons b (.cons a f)) (swapHeadNat (𝟙 (obj a)) (𝟙 (obj b)) F)
    simp only [ElbowMove.eval, Move.eval, Layers.liftIso, Iso.trans_symm, Iso.symm_symm_eq,
      Iso.trans_assoc] at h ⊢
    exact h
  ext
  simp only [ElbowMove.eval] at hs hc
  simp only [ElbowMove.zigzagFstNat, ElbowMove.eval]
  rw [hs, hc]
  dsimp only [F] at hπ ⊢
  simp only [BicatSquare.IsCompatible] at hπ
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
    (swapHeadNat (𝟙 (obj a)) (𝟙 (obj b)) (f.eval obj (ElbowLayer.eval obj e c))) = S at hπ ⊢
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
    (coevHeadNat c (f.eval obj (ElbowLayer.eval obj e c))) = C at hπ ⊢
  simp only [ElbowIsos.ofCusps, Layers.evalAppend, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom]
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

/-- Compatibility of the zigzag passes across an exchange behind the first letter. -/
theorem CompatibleAt.zigzagFst_exchange {L L' : List O} {f : Layer (ElbowLayer a b) L L'}
    {v : SwapWord L L'} {ι : v.eval obj ≅ f.eval obj (ElbowLayer.eval obj e c)}
    (hf : IsExchangeLayer obj e c f v ι) {N : PairNormal a b (a :: L)}
    (h : CompatibleAt φ N ((ElbowMove.zigzagFst (b := b) L).eval (ElbowIsos.ofCusps φ' φ))) :
    CompatibleAt φ (N.appendWord (.lift a v))
      ((ElbowMove.zigzagFst (b := b) L').eval (ElbowIsos.ofCusps φ' φ)) := by
  refine CompatibleAt.of_prepend ((hf.cons a).steps N) ?_
  have hm : IsRobust φ ((ElbowMove.zigzagFstNat f).eval (ElbowIsos.ofCusps φ' φ)) :=
    IsRobust.trans hab
      (IsRobust.append H hφ hab ((isRobust_natCoev H hφ hab hf _).lift a) _)
      (IsRobust.trans hab
        (IsRobust.prepend H hφ hab _
          (IsRobust.append H hφ hab ((IsRobust.symm H (hslide a b f)).lift a) _))
        (IsRobust.prepend H hφ hab _ (IsRobust.prepend H hφ hab _
          (isRobust_natEv H hφ hab (hf.cons a) _))))
  exact (congrArg (CompatibleAt φ N) (eval_zigzagFstNat φ' φ f)).mpr
    (CompatibleAt.trans hab (Compatible.compatibleAt hm.compatible N)
      (CompatibleAt.append H hφ hab h (.single (.cons a f))))

/-- Compatibility of the zigzag passes along a word of exchanges behind the first letter. -/
theorem CompatibleAt.zigzagFst_word {L L' : List O} (u : SwapWord L L')
    {N : PairNormal a b (a :: L)}
    (h : CompatibleAt φ N ((ElbowMove.zigzagFst (b := b) L).eval (ElbowIsos.ofCusps φ' φ))) :
    CompatibleAt φ (N.appendWord (.lift a u))
      ((ElbowMove.zigzagFst (b := b) L').eval (ElbowIsos.ofCusps φ' φ)) := by
  have hu := isExchangePath_path (obj := obj) (e := e) (c := c) u
  generalize u.pathIso (ElbowLayer.eval obj e c) = ι at hu
  generalize u.path = p at ι hu
  induction hu with
  | nil L =>
    exact CompatibleAt.of_related H hφ hab
      (Related.moveWord ((SwapMove.whiskerLeft _ (SwapMove.liftId a L)).trans (.rightUnit _))) h
  | @cons L L' L'' f v ι hf p u ι' hp ih =>
    exact CompatibleAt.of_related H hφ hab
      (Related.moveWord ((SwapMove.whiskerLeft _ (SwapMove.liftComp a v u).symm).trans
        (.symm (.assoc _ _ _))))
      (ih (CompatibleAt.zigzagFst_exchange H hφ hab hslide hf h))
  | move hp m ih =>
    exact CompatibleAt.of_related H hφ hab
      (Related.moveWord (SwapMove.whiskerLeft _ (SwapMove.lift a m))) (ih h)

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
