import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.OneRemoval
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.PairPresentation
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.SwallowtailMatched
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Zigzags.First

/-!
# The swallowtail makes a straightened zigzag on the first letter robust

Read as paths, the swallowtail cell is a pasting of slides between paths removing one pair, so it
is robust. Behind an inserted and exchanged pair the zigzag on the first letter is that cell
followed by the zigzag on the second letter, so it is robust once the latter is.

## Main results

* `SymmetricMonoidalComputad.isRobust_coev_zigzagFst`.
-/

namespace Canon.SymmetricMonoidalComputad

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory
open SymmetricMonoidalPresentation

universe w v u t

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

variable (obj e c) in
/-- The evaluation as a word of the pair presentation. -/
abbrev evWord :
    tensorObj (ClassWords.mk (.of a) : ModelWords (pairModel obj e c)) (ClassWords.mk (.of b)) ⟶
      unit :=
  Sentence.of PairGen.ev

variable (obj e c) in
/-- The turned coevaluation as a word of the pair presentation. -/
abbrev turnWord :
    (unit : ModelWords (pairModel obj e c)) ⟶
      tensorObj (ClassWords.mk (.of b)) (ClassWords.mk (.of a)) :=
  Sentence.comp (Sentence.of PairGen.coev) (Sentence.braiding (.of a) (.of b))

set_option maxHeartbeats 4000000 in
-- The swallowtail cell is compared with its value structure cell by structure cell.
/-- The value of the swallowtail cell of words is that of the model. -/
theorem value_zigzagCoevIso :
    ModelWords.value (zigzagCoevIso (evWord obj e c) (turnWord obj e c)).hom =
      (zigzagCoevIso e (c ≫ braiding (obj a) (obj b))).hom := by
  with_unfolding_all rfl

set_option maxHeartbeats 4000000 in
-- The squares of five composed readings are unfolded.
/-- The square of the zigzag on the first letter. -/
theorem square_zigzagFst (l : List O) :
    (pairReading obj e c).square (zigzagFst (evWord obj e c) (turnWord obj e c)) l =
      (PathReading.zigzagFstReading obj e c).square l := by
  simp only [PathReading.zigzagFstReading, PathReading.comp,
    PathReading.tensor, PathReading.id, PathReading.assocInv, PathReading.leftUnitor,
    PathReading.rightUnitor, PathReading.swap]
  rfl

set_option maxHeartbeats 4000000 in
-- The squares of five composed readings are unfolded.
/-- The square of the zigzag on the second letter. -/
theorem square_zigzagSnd (l : List O) :
    (pairReading obj e c).square (zigzagSnd (evWord obj e c) (turnWord obj e c)) l =
      (PathReading.zigzagSndReading obj e c).square l := by
  simp only [PathReading.zigzagSndReading, PathReading.comp,
    PathReading.tensor, PathReading.id, PathReading.assoc, PathReading.leftUnitorInv,
    PathReading.rightUnitorInv, PathReading.swap]
  rfl

/-- A cell behind two layers, between the comparisons with the path of the two. -/
theorem whiskerLeft_pair {L L' L'' L₃ : List O} (f : Layer (ElbowLayer a b) L L')
    (g : Layer (ElbowLayer a b) L' L'') {p q : Layers (ElbowLayer a b) L'' L₃}
    (κ : p.eval obj (ElbowLayer.eval obj e c) ⟶ q.eval obj (ElbowLayer.eval obj e c)) :
    ((Layers.cons f (.cons g (.nil L''))).evalAppend obj _ p).hom ≫ _ ◁ κ ≫
        ((Layers.cons f (.cons g (.nil L''))).evalAppend obj _ q).inv =
      f.eval obj (ElbowLayer.eval obj e c) ◁ g.eval obj (ElbowLayer.eval obj e c) ◁ κ := by
  simp only [Layers.evalAppend, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv]
  dsimp only [Layers.eval]
  bicategory

/-- A cell behind no layer. -/
theorem whiskerLeft_nil {L L' : List O} {p q : Layers (ElbowLayer a b) L L'}
    (κ : p.eval obj (ElbowLayer.eval obj e c) ⟶ q.eval obj (ElbowLayer.eval obj e c)) :
    ((Layers.nil L).evalAppend obj _ p).hom ≫ _ ◁ κ ≫
        ((Layers.nil L).evalAppend obj _ q).inv = κ := by
  simp [Layers.evalAppend, Layers.eval]

/-- A cell out of three layers, in front of no layer and a trivial cell. -/
theorem whiskerRight_nil {L L₁ L₂ : List O} (f : Layer (ElbowLayer a b) L L₁)
    (g : Layer (ElbowLayer a b) L₁ L₂) (h : Layer (ElbowLayer a b) L₂ L)
    (κ : (Layers.cons f (.cons g (.single h))).eval obj (ElbowLayer.eval obj e c) ⟶
      (Layers.nil (G := ElbowLayer a b) L).eval obj (ElbowLayer.eval obj e c))
    {T : (Layers.nil (G := ElbowLayer a b) L).eval obj (ElbowLayer.eval obj e c) ⟶
      (Layers.nil (G := ElbowLayer a b) L).eval obj (ElbowLayer.eval obj e c)} (hT : T = 𝟙 _) :
    ((Layers.cons f (.cons g (.single h))).evalAppend obj _ (.nil L)).hom ≫
        (κ ▷ _ ≫ _ ◁ T) ≫ ((Layers.nil L).evalAppend obj _ (.nil L)).inv = κ := by
  subst hT
  simp only [Bicategory.whiskerLeft_id, Category.comp_id]
  simp only [Layers.evalAppend, Layers.single, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Iso.symm_inv]
  dsimp only [Layers.eval]
  bicategory

variable {φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

variable (φ' φ) in
/-- The coevaluation followed by a cusp on the first letter matches that move behind two layers. -/
theorem matches_coev_zigzagFst (Z : List O) :
    (pairReading obj e c).Matches
      (f := .comp (turnWord obj e c)
          (.tensor (.id (.of b)) (zigzagFst (evWord obj e c) (turnWord obj e c))))
      (g := .comp (turnWord obj e c) (.tensor (.id (.of b)) (.id (.of a))))
      ((c ≫ braiding (obj a) (obj b)) ◁ tensorHom₂ (𝟙 (𝟙 (obj b))) φ'.hom) Z
      ((ElbowMove.prepend (.of (.coev Z)) (.prepend (.swap a b Z)
        (.lift b (.zigzagFst (a := a) (b := b) Z)))).eval (ElbowIsos.ofCusps φ' φ)).hom := by
  have hz : (pairReading obj e c).Matches
      (f := zigzagFst (evWord obj e c) (turnWord obj e c)) (g := .id (.of a)) φ'.hom Z
      ((ElbowMove.zigzagFst Z).eval (ElbowIsos.ofCusps φ' φ)).hom := by
    unfold LayerReading.Matches
    rw [square_zigzagFst]
    exact PathReading.isNatural_zigzagFst φ' φ Z
  have h := LayerReading.Matches.hcomp
      (LayerReading.Matches.refl (R := pairReading obj e c) (turnWord obj e c) Z)
    (LayerReading.Matches.tensor (LayerReading.Matches.refl (R := pairReading obj e c)
        (Sentence.id (.of b)) ((Word.of a).flatten Z)) hz)
  refine Eq.mp (congrArg₂ (fun η m => LayerReading.Matches (pairReading obj e c) η Z m) ?_ ?_) h
  · simp only [id_whiskerRight, Category.id_comp]
    rfl
  · simp only [Word.liftCell, id_whiskerRight, Category.id_comp]
    refine (whiskerLeft_pair (Layer.of (.coev Z)) (.swap a b Z) _).trans ?_
    refine congrArg (fun x => _ ◁ _ ◁ x) ((whiskerLeft_nil _).trans ?_)
    rfl

variable (φ' φ) in
set_option maxHeartbeats 2000000 in
-- The paths of words are computed.
/-- The coevaluation followed by a cusp on the second letter matches that move behind two
layers. -/
theorem matches_coev_zigzagSnd (Z : List O) :
    (pairReading obj e c).Matches
      (f := .comp (turnWord obj e c)
        (.tensor (zigzagSnd (evWord obj e c) (turnWord obj e c)) (.id (.of a))))
      (g := .comp (turnWord obj e c) (.tensor (.id (.of b)) (.id (.of a))))
      ((c ≫ braiding (obj a) (obj b)) ◁ tensorHom₂ φ.hom (𝟙 (𝟙 (obj a)))) Z
      ((ElbowMove.prepend (.of (.coev Z)) (.prepend (.swap a b Z)
        (.zigzagSnd (a := a) (b := b) (a :: Z)))).eval (ElbowIsos.ofCusps φ' φ)).hom := by
  have hz : (pairReading obj e c).Matches
      (f := zigzagSnd (evWord obj e c) (turnWord obj e c)) (g := .id (.of b)) φ.hom (a :: Z)
      ((ElbowMove.zigzagSnd (a :: Z)).eval (ElbowIsos.ofCusps φ' φ)).hom := by
    unfold LayerReading.Matches
    rw [square_zigzagSnd]
    exact PathReading.isNatural_zigzagSnd φ' φ (a :: Z)
  have h := LayerReading.Matches.hcomp
    (LayerReading.Matches.refl (R := pairReading obj e c) (turnWord obj e c) Z)
    (LayerReading.Matches.tensor (l := Z) hz
      (LayerReading.Matches.refl (R := pairReading obj e c) (Sentence.id (.of a)) Z))
  refine Eq.mp
    (congrArg₂ (fun η m => LayerReading.Matches (pairReading obj e c) η Z m) ?_ ?_) h
  · simp only [id_whiskerRight, Category.id_comp]
    rfl
  · simp only [id_whiskerRight, Category.id_comp]
    refine (whiskerLeft_pair (Layer.of (.coev Z)) (.swap a b Z) _).trans ?_
    refine congrArg (fun x => _ ◁ _ ◁ x) ?_
    exact whiskerRight_nil _ _ _ _
      (show Word.liftCell (.of b) (𝟙 _) = 𝟙 _ by
        simp only [Word.liftCell]
        erw [HomFunctor.tensorHom₂_id, Category.id_comp]
        exact Iso.hom_inv_id _)

set_option maxHeartbeats 2000000 in
-- The matched cell of words is compared with its reading.
/-- Behind an inserted and exchanged pair the zigzag on the first letter is robust, given the
swallowtail on the coevaluation and the zigzag on the second letter. -/
theorem isRobust_coev_zigzagFst (H : GaugeCoherent obj c) (hab : a ≠ b) (hev : SlideTwiceEv obj e)
    (hcoev : SlideTwiceCoev obj c)
    (hU : ∀ x y z : M, UnitPassSplits x y z)
    (hs : ∀ L, PairNormal.IsRobust φ
        ((ElbowMove.zigzagSnd (a := a) (b := b) L).eval (ElbowIsos.ofCusps φ' φ)))
    (hsw : (zigzagCoevIso e (c ≫ braiding (obj a) (obj b))).hom ≫
        (c ≫ braiding (obj a) (obj b)) ◁ tensorHom₂ φ.hom (𝟙 (𝟙 (obj a))) =
      (c ≫ braiding (obj a) (obj b)) ◁ tensorHom₂ (𝟙 (𝟙 (obj b))) φ'.hom)
    (Z : List O) :
    PairNormal.IsRobust φ ((ElbowMove.prepend (.of (.coev Z)) (.prepend (.swap a b Z)
        (.lift b (.zigzagFst (a := a) (b := b) Z)))).eval (ElbowIsos.ofCusps φ' φ)) := by
  have hφ : CancelNatural φ := cancelNatural H φ
  have := isSlidingReading_pairReading (PairNormal.isLayerCongruence_isRobustOneRemoval H hφ hab)
      (ElbowIsos.ofCusps φ' φ)
    (fun x y _ _ f => PairNormal.isRobustOneRemoval_slide H hab hev hcoev x y f)
    (fun f => PairNormal.isRobustOneRemoval_natEv H hab hev hcoev hs f)
    (fun f => PairNormal.isRobustOneRemoval_natCoev H hab hev hcoev hU hs f)
  obtain ⟨θ, hθ, eθ⟩ := (LayerReading.isMatchedClass_zigzagCoevIso (R := pairReading obj e c)
    (P := fun m => PairNormal.IsRobustOneRemoval φ m) (evWord obj e c)
        (turnWord obj e c)).exists_iso
  obtain ⟨m, hm, hl⟩ := hθ Z
  have hl' : (pairReading obj e c).Matches
      (f := .comp (turnWord obj e c)
          (.tensor (.id (.of b)) (zigzagFst (evWord obj e c) (turnWord obj e c))))
      (g := .comp (turnWord obj e c)
          (.tensor (zigzagSnd (evWord obj e c) (turnWord obj e c)) (.id (.of a))))
      (zigzagCoevIso e (c ≫ braiding (obj a) (obj b))).hom Z m.hom :=
    Eq.mp (congrArg (fun η => LayerReading.Matches (pairReading obj e c) η Z m.hom)
        (eθ.trans value_zigzagCoevIso)) hl
  have he := LayerReading.Matches.move_eq (matches_coev_zigzagFst φ' φ Z)
    (Eq.mp (congrArg (fun η => LayerReading.Matches (pairReading obj e c) η Z _) hsw)
        (LayerReading.Matches.trans hl' (matches_coev_zigzagSnd φ' φ Z)))
  have hr := PairNormal.IsRobust.trans hab (hm.2 (by
      show (Layers.cons (Layer.of (.coev Z)) (.cons (.swap a b Z)
          ((Layers.cons (Layer.cons a (Layer.of (ElbowLayer.coev (a := a) (b := b) Z)))
        (.cons (.cons a (.swap a b Z)) (.single (.of (.ev (a :: Z)))))).lift b))).removals ≤ 1
      simp [Layers.removals, Layer.removals]))
    (((hs (a :: Z)).movePrepend H hφ hab (.swap a b Z)).movePrepend H hφ hab (.of (.coev Z)))
  exact Eq.mpr (congrArg (fun x => PairNormal.IsRobust φ x) (Iso.ext he)) hr

end Canon.SymmetricMonoidalComputad
