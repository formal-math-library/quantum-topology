import Canon.Other.Proofs.Lemmas.Category.Bicategory.PathContraction
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Pseudofunctor.Shift
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.CancellationSlides
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.CancelNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.CompatibleAt
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.RemovesAppend
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Robust

/-!
# The zigzag on the second letter behind the other letter of its pair

At a normal form of pairs, with the first letter of the leading pair in front, the zigzag on the
second letter is compatible with reduction: the path inserts a pair, crosses it with the leading
pair and removes it, and the cancellation of crossed pairs is that zigzag between slides.

## Main results

* `PairNormal.compatibleAt_lift_zigzagSnd`: this compatibility.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategory
  SymmetricMonoidalHomomorphism

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

namespace PairNormal

/-- Behind the first letter of a pair, the zigzag on the second letter is compatible with
reduction. -/
theorem compatibleAt_lift_zigzagSnd (H : GaugeCoherent obj c)
    {φ : SymmetricMonoidalBicategoryData.zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}
    (hφ : CancelNatural φ)
    (φ' : SymmetricMonoidalBicategoryData.zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a))
    (n : ℕ) (P : List Unit) :
    CompatibleAt φ (⟨n, () :: P, .id _⟩ : PairNormal a b (a :: b :: pairList a b P))
      (Layers.liftIso obj (ElbowLayer.eval obj e c) a
        ((ElbowMove.zigzagSnd (pairList a b P)).eval (ElbowIsos.ofCusps φ' φ))) := by
  obtain ⟨μ⟩ : Nonempty (SwapMove
      (SwapWord.comp (SwapWord.comp (SwapWord.comp
        (.lift a (.lift b (.comp (.id (a :: b :: pairList a b P)) (.lift a (.id _)))))
        (.comp (.comp (.lift a (.swap b a (b :: pairList a b P)))
          (.swap a a (b :: b :: pairList a b P))) (.lift a (.id _))))
        (.lift a (.swap a b (b :: pairList a b P))))
        (.comp (.lift a (.comp (.lift b (.id _)) (.comp (.swap b a (b :: pairList a b P))
          (.lift a (.swap b b (pairList a b P))))))
          (.comp (.swap a a (b :: b :: pairList a b P))
            (.lift a (.swap a b (b :: pairList a b P))))))
      (SwapWord.comp (pairCross a b (pairList a b P))
        (.lift a (.lift b (.id (a :: b :: pairList a b P)))))) :=
    SwapMove.nonempty_of_position_eq (by
      funext k
      match k with
      | 0 | 1 | 2 | 3 => simp [SwapWord.position, Equiv.swap_apply_def]
      | k + 4 => simp [SwapWord.position, Equiv.swap_apply_def])
  refine compatibleAt_of_exists H hφ (Related.refl _)
    (.cons (.mk (.coev _ _ _)) (.cons (.mk (.word _ _)) (.cons
      (.mk (.ev _ _ _ (.cancel (n := n) (P := P) (r := .id _) (Related.moveWord μ))))
      (.nil _)))) (.nil _) ?rel
  case rel =>
    obtain ⟨ν⟩ : Nonempty (SwapMove (pairCross a b (pairList a b P))
        (crossSlideWord a b (pairList a b P))) := SwapMove.nonempty_of_position_eq (by
      funext k
      match k with
      | 0 | 1 | 2 | 3 => simp [SwapWord.position, Equiv.swap_apply_def]
      | k + 4 => simp [SwapWord.position, Equiv.swap_apply_def])
    convert Related.moveWord (obj := obj) (e := e) (c := c) (n := n) (P := () :: P)
      ((SwapMove.leftUnit (.lift a (.lift b (.id (pairList a b P))))).trans
        ((SwapMove.lift a (.liftId b _)).trans (.liftId a _))) using 1
    let m₁ := SwapMove.liftId a (b :: pairList a b P)
    let m₃ := (SwapMove.lift a (.liftId b (pairList a b P))).trans (.liftId a _)
    let mT := ((SwapMove.lift a (SwapMove.lift b ((SwapMove.leftUnit _).trans m₁))).trans
      (SwapMove.lift a (.liftId b _))).trans (.liftId a _)
    let m₀ := (SwapMove.lift a (.liftId b (a :: b :: pairList a b P))).trans (.liftId a _)
    let mQ := (SwapMove.rightUnit (SwapWord.comp (.lift a (.swap b a (b :: pairList a b P)))
        (.swap a a (b :: b :: pairList a b P)))).symm.trans
      (SwapMove.whiskerLeft _ (SwapMove.liftId a (a :: b :: b :: pairList a b P)).symm)
    let mR := (SwapMove.lift a
          ((SwapMove.whiskerRight (.liftId b (a :: b :: pairList a b P)) _).trans (.leftUnit
            (SwapWord.comp (.swap b a (b :: pairList a b P))
              (.lift a (.swap b b (pairList a b P))))))).symm.whiskerRight
        (SwapWord.comp (.swap a a (b :: b :: pairList a b P))
          (.lift a (.swap a b (b :: pairList a b P))))
    refine cancelPath_conj (coevHeadShift c (obj a) (nest obj (b :: pairList a b P)))
      (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫
          evHeadSlide e (obj a) (nest obj (b :: pairList a b P))) ≪≫
        compTensorLeft (obj a) _ _ ≪≫
        tensorIso (Iso.refl _) (α_ _ _ _ ≪≫ evHeadSlide e (obj b) (nest obj (pairList a b P)))).symm
      (pairCancel φ (nest obj (pairList a b P))) (ν.eval obj) (m₁.eval obj) (m₃.eval obj)
      (mT.eval obj) (m₀.eval obj) (mQ.eval obj) (mR.eval obj) _ _ ?hS₁ _ ?hS₂ _ ?hS₃ _ ?hnat _
      ?hnatE ?hm _ ?hκ
    case hm =>
      exact SwapMove.eval_eq obj ((SwapMove.leftUnit _).symm.trans ((mT.symm.whiskerRight _).trans
        ((SwapMove.whiskerLeft _ ((mQ.whiskerRight _).trans
          (SwapMove.whiskerLeft _ (SwapMove.whiskerLeft _ mR)))).trans
        ((SwapMove.assoc _ _ _).symm.trans ((SwapMove.assoc _ _ _).symm.trans (SwapMove.trans μ
          ((SwapMove.whiskerLeft _ m₀).trans (.rightUnit _)))))))) ν.symm
    case hS₁ =>
      ext
      simp only [m₁, mQ, Layer.shiftedIso, ShiftedLayer.consIso, ElbowLayer.shiftedIso,
        SwapMove.eval, comp₃TensorLeft_eq_map₃Iso, ← leftTensoring_mapId, Iso.trans_hom,
        Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      dsimp [bicategoricalIsoComp, nest, whiskerLeftIso, whiskerRightIso]
      erw [reassoc_of% (map₂_unit_shift (leftTensoring (obj a))
        (coevHead c (nest obj (b :: pairList a b P))))]
      simp only [id_whiskerRight, Category.id_comp, Category.comp_id, Iso.hom_inv_id]
      exact unit_shift (coevHeadShift c (obj a) (nest obj (b :: pairList a b P)))
        ((leftTensoring (obj a)).mapId _) ((leftTensoring (obj a)).mapId _)
    case hS₃ =>
      have hb : (Layer.shiftedIso obj e c
          (Layer.cons b (Layer.of (ElbowLayer.ev (a := a) (b := b) (pairList a b P))))).hom =
          ((evHeadSlide e (obj b) (nest obj (pairList a b P))).inv ≫ (α_ _ _ _).inv) ≫
            ((λ_ _).inv ≫ (tensorId (obj b) (nest obj (a :: b :: pairList a b P))).inv ▷
              (SwapWord.comp (.swap b a (b :: pairList a b P))
                (.lift a (.swap b b (pairList a b P)))).eval obj) ▷ _ ≫
            _ ◁ ((ρ_ _).inv ≫
              evHead e (nest obj (b :: pairList a b P)) ◁
                (tensorId (obj b) (nest obj (pairList a b P))).inv) := by
        simp only [Layer.shiftedIso, ShiftedLayer.consIso, ElbowLayer.shiftedIso,
          comp₃TensorLeft_eq_map₃Iso, ← leftTensoring_mapId, Iso.trans_hom]
        dsimp [bicategoricalIsoComp, nest, whiskerLeftIso, whiskerRightIso]
        erw [reassoc_of% (map₂_unit_shift (leftTensoring (obj b))
          (evHead e (nest obj (pairList a b P))))]
        simp only [id_whiskerRight, Category.id_comp, Category.comp_id]
        exact unit_shift_ev₃ (evHeadSlide e (obj b) (nest obj (pairList a b P))).symm
          ((leftTensoring (obj b)).mapId _) ((leftTensoring (obj b)).mapId _)
      rw [show Layer.shiftedIso obj e c
          (Layer.cons a
            (Layer.cons b (Layer.of (ElbowLayer.ev (a := a) (b := b) (pairList a b P))))) =
          (leftTensoring (obj a)).map₂Iso (Layer.shiftedIso obj e c
            (Layer.cons b (Layer.of (ElbowLayer.ev (a := a) (b := b) (pairList a b P))))) ≪≫
            ShiftedLayer.consIso obj e c a _ from rfl]
      simp only [m₃, mR, ShiftedLayer.consIso, SwapMove.eval, comp₃TensorLeft_eq_map₃Iso,
        SymmetricMonoidalHomomorphism.compTensorLeft_eq, ← leftTensoring_mapId]
      exact map₂Iso_shift (leftTensoring (obj a))
        (α_ _ _ _ ≪≫ evHeadSlide e (obj b) (nest obj (pairList a b P)))
        (whiskerRightIso ((leftTensoring (obj b)).mapId _) _ ≪≫ λ_ _)
        ((leftTensoring (obj b)).mapId (nest obj (pairList a b P)))
        (evHeadSlide e (obj a) (nest obj (b :: pairList a b P))) _ (hb.trans (by
          rw [leftTensoring_mapId, leftTensoring_mapId]
          rfl))
    case hS₂ =>
      ext
      dsimp [Layer.shiftedIso, ShiftedLayer.consIso]
      simp
      exact tensor.map₂_id _
    case hnat =>
      refine square_eq_of_natural _ (λ_ _ ≪≫ m₁.eval obj)
        (tensorIso (Iso.refl _) (tensorIso (Iso.refl _) (λ_ _ ≪≫ m₁.eval obj))) _ ?ht
        (t₁ := tensorIso (Iso.refl _) (tensorId (obj b) _) ≪≫ tensorId (obj a) _) ?hn
      case hn =>
        have h := coevHeadNat_natural c (λ_ (SwapWord.eval obj
          (.lift a (.id (b :: pairList a b P)))) ≪≫ m₁.eval obj).hom
        erw [coevHeadNat_id] at h
        exact h
      case ht =>
        simp [mT, SwapMove.eval]
    case hκ =>
      refine pathContraction_eq _ _ _ _ _ ?hpc
        (Eq.trans ?hl (map₃Iso_lift (leftTensoring (obj a)) _ _ _
          (cuspSndHead φ (nest obj (pairList a b P)))))
      case hl =>
        simp only [Layers.liftIso, Layers.evalLift, ElbowMove.eval, ElbowIsos.ofCusps,
          SymmetricMonoidalHomomorphism.compTensorLeft_eq, ← leftTensoring_mapId]
        rfl
      case hpc =>
        rw [pairCancel_eq_slides φ (pairList a b P) ν]
        simp only [comp₃TensorLeft_eq_map₃Iso, ← leftTensoring_mapId, Iso.symm_inv, Iso.trans_hom,
          whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom]
        dsimp [nest, SwapWord.eval]
        bicategory
    case hnatE =>
      dsimp only [m₀, SwapWord.eval]
      rw [evHeadNat_id]
      ext
      simp [SwapMove.eval, whiskerLeftIso, whiskerRightIso]
end PairNormal
end Canon.SymmetricMonoidalBicategoryData
