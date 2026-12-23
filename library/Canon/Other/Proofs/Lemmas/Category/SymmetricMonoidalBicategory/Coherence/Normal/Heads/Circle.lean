import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.CircleBraiding
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.CircleNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.RobustMoves
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ReducesUpTo

/-!
# A circle passes the removal of a pair

An inserted and removed pair commutes with a layer further to the right by the interchanges of its
two elbows. For the removal of a pair this is compatible with reduction: the circle it leaves
either passes the cancellation by naturality or is braided with the circle that is closed.

## Main definitions

* `ElbowMove.circle`: a circle commutes with a layer further to the right.
* `PairNormal.evalCircle`: an inserted and removed pair adds a circle.

## Main results

* `PairNormal.compatible_circle_ev`: a circle passes a removal compatibly with reduction.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

/-- A pair inserted and removed at the head commutes with a layer further to the right. -/
def ElbowMove.circle {L L' : List O} (f : Layer (ElbowLayer a b) L L') :
    ElbowMove a b (.cons f (.cons (.of (.coev L')) (.single (.of (.ev L')))))
      (.cons (.of (.coev L)) (.cons (.of (.ev L)) (.single f))) :=
  .trans (.append (.natCoev f) (.single (.of (.ev L')))) (.prepend (.of (.coev L)) (.natEv f))

/-- The move of a circle names the passage of the circle. -/
theorem eval_circle (d : ElbowIsos obj a b e c) {L L' : List O}
    (f : Layer (ElbowLayer a b) L L') :
    (ElbowMove.circle f).eval d =
      whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫
        circleHeadNat e c (f.eval obj (ElbowLayer.eval obj e c)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _).symm) := by
  ext
  simp only [ElbowMove.circle, ElbowMove.eval, Layers.evalAppend, circleHeadNat]
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The circle in front of a circle is moved to the front by the braiding. -/
theorem headCircle_circle {x y z : M} (e : tensorObj x y ⟶ unit) (c : unit ⟶ tensorObj x y)
    (u : unit ⟶ z) :
    headCircle e c ((c ≫ e) ≫ u) =
      α_ _ _ _ ≪≫ whiskerLeftIso (c ≫ e) (headCircle e c u) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (endUnitBraiding (c ≫ e) (c ≫ e)) u ≪≫ α_ _ _ _ := by
  rw [headCircle_comp, headCircle_end]
  ext
  simp [headCircle]

namespace PairNormal

variable {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)} {L L' : List O}

variable (obj e c) in
/-- A pair inserted and removed at the head of a normal form adds a circle. -/
def evalCircle (N : PairNormal a b L) :
    N.eval obj e c ≫ coevHead c (nest obj L) ≫ evHead e (nest obj L) ≅ N.addLoop.eval obj e c :=
  α_ _ _ _ ≪≫ whiskerLeftIso (endoPow (c ≫ e) N.loops)
    (headCircle e c (pairsHom obj c N.pairs ≫ N.word.eval obj)) ≪≫ (α_ _ _ _).symm

/-- A path behind an inserted and removed pair reduces behind one more circle. -/
theorem ReducesUpTo.circle (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    {N : PairNormal a b L} {p : Layers (ElbowLayer a b) L L'} {K : PairNormal a b L'}
    {θ : N.addLoop.eval obj e c ≫ p.eval obj (ElbowLayer.eval obj e c) ≅ K.eval obj e c}
    (h : ReducesUpTo φ N.addLoop p K θ) :
    ReducesUpTo φ N (.cons (.of (.coev L)) (.cons (.of (.ev L)) p)) K
      (whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (N.evalCircle obj e c) _ ≪≫ θ) := by
  convert ReducesUpTo.cons H hφ hab (stepsUpTo_coev N)
    (ReducesUpTo.cons H hφ hab (stepsUpTo_ev_addPair H hφ hab N) h) using 1
  ext
  simp [evalCircle, evalClosePair]

/-- A circle passes the removal of a pair compatibly with reduction. -/
theorem compatible_circle_ev (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (d : ElbowIsos obj a b e c) (K : List O) :
    Compatible φ ((ElbowMove.circle (a := a) (b := b) (.of (.ev K))).eval d) := by
  rw [compatible_iff, eval_circle]
  rintro ⟨n, P, w⟩
  rcases w.exists_partners hab with ⟨P', g, r, ⟨m⟩⟩ | ⟨P', g, r, ⟨m⟩⟩
  · refine CompatibleAt.of_related H hφ hab
      (K := (⟨n, P', r⟩ : PairNormal a b K).addPair) (.mk (.refl n) g m) ?_
    refine compatibleAt_of_upTo H hφ
      (.cons H hφ hab (stepsUpTo_ev_addPair H hφ hab _) (.circle H hφ hab (reducesUpTo_nil _)))
      (.circle H hφ hab
        (.cons H hφ hab (stepsUpTo_ev_addPair H hφ hab (⟨n + 1, P', r⟩ : PairNormal a b K))
          (reducesUpTo_nil _))) ?_
    convert Related.mk (obj := obj) (e := e) (c := c) (IsShuffle.braid n) (SwapWord.id P')
      (SwapMove.leftUnit r) using 1
    ext
    rw [gaugeIso_id]
    have h := headCircle_natural e c
      (u := (pairsHom obj c (() :: P') ≫ (SwapWord.lift a (SwapWord.lift b r)).eval obj) ≫
        evHead e (nest obj K))
      (u' := (c ≫ e) ≫ pairsHom obj c P' ≫ r.eval obj)
      (whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso _ (coevHeadNat c (r.eval obj)) ≪≫
          (α_ _ _ _).symm).symm _ ≪≫ α_ _ _ _ ≪≫ headCircle e c _).hom
    rw [headCircle_circle, headCircle_comp e c (_ ≫ _) (evHead e (nest obj K))] at h
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.inv_comp_eq]
    dsimp only [eval, endoPow] at h ⊢
    refine Eq.trans ?_ (Eq.trans
      (congrArg (fun η => 𝟙 _ ⊗≫ endoPow (c ≫ e) n ◁ η ⊗≫ 𝟙 _) h.symm) ?_)
    all_goals
      simp only [evalCircle, evalClosePair, evalAddPair, powBraiding, circleHeadNat]
      dsimp only [Layers.eval, Layer.eval, ElbowLayer.eval, eval, endoPow, Iso.trans_hom,
        Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso, whiskerRightIso,
        Functor.mapIso_hom, Functor.mapIso_inv, Iso.refl_hom, Iso.refl_inv]
      bicategory
  · refine CompatibleAt.of_related H hφ hab (K := crossed n P' r) (.mk (.refl n) g m) ?_
    refine compatibleAt_of_upTo H hφ
      (.cons H hφ hab (stepsUpTo_ev H hφ hab (Removes.cancel (φ := φ) (Related.refl _)))
        (.circle H hφ hab (reducesUpTo_nil _)))
      (.circle H hφ hab
        (.cons H hφ hab
          (stepsUpTo_ev H hφ hab
            (Removes.cancel (φ := φ) (Related.refl (crossed (n + 1) P' r))))
          (reducesUpTo_nil _))) ?_
    convert Related.refl (obj := obj) (e := e) (c := c)
      (⟨n + 1, () :: P', r⟩ : PairNormal a b K) using 1
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.inv_comp_eq, Iso.refl_hom, Category.comp_id]
    have h := headCircle_natural e c
      (α_ (pairsHom obj c (() :: () :: P')) _ (evHead e (nest obj K)) ≪≫
        whiskerLeftIso (pairsHom obj c (() :: () :: P'))
          (α_ _ _ _ ≪≫ whiskerLeftIso (SwapWord.eval obj (pairCross a b (pairList a b P')))
            (evHeadNat e (r.eval obj)) ≪≫ (α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso
          (α_ (pairsHom obj c (() :: P')) (coevHead c (nest obj (a :: b :: pairList a b P'))) _ ≪≫
            whiskerLeftIso _ (pairCancel φ (nest obj (pairList a b P'))) ≪≫ ρ_ _)
          (r.eval obj)).hom
    rw [headCircle_comp e c (_ ≫ _) (evHead e (nest obj K))] at h
    dsimp only [eval, endoPow] at h ⊢
    refine Eq.trans ?_ (Eq.trans
      (congrArg (fun η => 𝟙 _ ⊗≫ endoPow (c ≫ e) n ◁ η ⊗≫ 𝟙 _) h.symm) ?_)
    all_goals
      simp only [evalCircle, evalCancel, circleHeadNat]
      dsimp only [Layers.eval, Layer.eval, ElbowLayer.eval, eval, endoPow, Iso.trans_hom,
        Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso, whiskerRightIso,
        Functor.mapIso_hom, Functor.mapIso_inv, Iso.refl_hom, Iso.refl_inv]
      bicategory

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
