import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.OutsideFar
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.InterchangeLift

/-!
# Interchanges of removals under letters in front

Letters slide past a removed pair. So the interchange of a removal with a removal behind further
letters is compatible at a normal form where the interchange of the two removals is compatible after
exchanging those letters, and likewise for an interchange with a letter in front of both.

## Main results

* `PairNormal.compatibleAt_natEv_cons_cons`: the second removal behind two further letters.
* `PairNormal.compatibleAt_lift_lift_natEv`: both removals behind two further letters.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O}

variable {e : tensorObj (obj a) (obj b) ⟶ unit} {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

namespace PairNormal

variable (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)

include H hφ hab in
/-- The second removal behind one further letter, slid to the head. -/
theorem compatibleAt_natEv_slide {d : ElbowIsos obj a b e c} (hR : RobustMoves φ d) (x : O)
    {L : List O} (N : PairNormal a b (a :: b :: x :: a :: b :: L))
    (h : CompatibleAt φ ((N.appendWord (.lift a (.lift b (.swap x a (b :: L))))).appendWord
        (.lift a (.lift b (.lift a (.swap x b L)))))
      ((ElbowMove.natEv (.of (.ev (x :: L)))).eval d)) :
    CompatibleAt φ N ((ElbowMove.natEv (.cons x (.of (.ev L)))).eval d) := by
  rw [← evHeadPathIso_single]
  refine compatibleAt_evHeadPathIso_congr H hφ hab (hR.slideEv x L) ?_
  refine compatibleAt_evHeadPathIso_cons H hφ hab (.mk (.word _ _))
    (compatible_iff.1 (IsRobust.compatible
      (hR.natEv (IsExchangeLayer.swap (obj := obj) (e := e) (c := c) x a (b :: L)))) _) ?_
  refine compatibleAt_evHeadPathIso_cons H hφ hab (.mk (.word _ _))
    (compatible_iff.1 (IsRobust.compatible (hR.natEv
      (IsExchangeLayer.cons (obj := obj) (e := e) (c := c) a (.swap x b L)))) _) ?_
  rw [evHeadPathIso_single d]
  exact h

include H hφ hab in
/-- The second removal behind a pair of letters is brought to the head by four exchanges. -/
theorem compatibleAt_natEv_cons_cons {d : ElbowIsos obj a b e c} (hR : RobustMoves φ d)
    {L : List O} (N : PairNormal a b (a :: b :: a :: b :: a :: b :: L))
    (h : CompatibleAt φ
      ((((N.appendWord (.lift a (.lift b (.lift a (.swap b a (b :: L)))))).appendWord
        (.lift a (.lift b (.lift a (.lift a (.swap b b L)))))).appendWord
          (.lift a (.lift b (.swap a a (b :: b :: L))))).appendWord
            (.lift a (.lift b (.lift a (.swap a b (b :: L))))))
      ((ElbowMove.natEv (.of (.ev (a :: b :: L)))).eval d)) :
    CompatibleAt φ N ((ElbowMove.natEv (.cons a (.cons b (.of (.ev L))))).eval d) := by
  rw [← evHeadPathIso_single]
  refine compatibleAt_evHeadPathIso_congr H hφ hab ((hR.slideEv b L).moveLift a) ?_
  refine compatibleAt_evHeadPathIso_cons H hφ hab (.mk (.word _ _))
    (compatible_iff.1 (IsRobust.compatible (hR.natEv
      (IsExchangeLayer.cons (obj := obj) (e := e) (c := c) a (.swap b a (b :: L))))) _) ?_
  refine compatibleAt_evHeadPathIso_cons H hφ hab (.mk (.word _ _))
    (compatible_iff.1 (IsRobust.compatible (hR.natEv
      (IsExchangeLayer.cons (obj := obj) (e := e) (c := c) a
        (IsExchangeLayer.cons a (IsExchangeLayer.swap (a := a) (b := b) b b L))))) _) ?_
  rw [evHeadPathIso_single d]
  exact compatibleAt_natEv_slide H hφ hab hR a _ h

include H hφ hab in
/-- An interchange with a letter in front is compatible where the interchange with that letter
behind the pair is compatible after exchanging it there. -/
theorem compatibleAt_lift_natEv (hR : RobustMoves φ (ElbowIsos.ofCusps φ' φ)) (x : O)
    {L L' : List O} (f : Layer (ElbowLayer a b) L L') (N : PairNormal a b (x :: a :: b :: L))
    (h : CompatibleAt φ ((N.appendWord (.swap x a (b :: L))).appendWord (.lift a (.swap x b L)))
      ((ElbowMove.natEv (.cons x f)).eval (ElbowIsos.ofCusps φ' φ))) :
    CompatibleAt φ N ((ElbowMove.lift x (.natEv f)).eval (ElbowIsos.ofCusps φ' φ)) := by
  rw [eval_shiftEv]
  exact CompatibleAt.trans hab
    (Compatible.compatibleAt (((hR.slideEv x L').moveSymm H).movePrepend H hφ hab _).compatible N)
    (CompatibleAt.trans hab
      (Compatible.compatibleAt ((hR.ofMove _).moveAppend H hφ hab _).compatible N)
      (CompatibleAt.trans hab
        (Compatible.compatibleAt
          ((((hR.ofMove _).moveLift a).moveAppend H hφ hab _).movePrepend H hφ hab _).compatible N)
        (CompatibleAt.trans hab
          (CompatibleAt.prepend H hφ hab (.mk (.word _ _))
            (CompatibleAt.prepend H hφ hab (.mk (.word _ _)) h))
          (Compatible.compatibleAt ((hR.slideEv x L).moveAppend H hφ hab _).compatible N))))

include H hφ hab in
/-- An interchange with a pair of letters in front is compatible where the interchange with the
pair behind the removed one is compatible after exchanging it there. -/
theorem compatibleAt_lift_lift_natEv (hR : RobustMoves φ (ElbowIsos.ofCusps φ' φ)) {L L' : List O}
    (f : Layer (ElbowLayer a b) L L') (N : PairNormal a b (a :: b :: a :: b :: L))
    (h : CompatibleAt φ
      ((((N.appendWord (.lift a (.swap b a (b :: L)))).appendWord
        (.lift a (.lift a (.swap b b L)))).appendWord
          (.swap a a (b :: b :: L))).appendWord (.lift a (.swap a b (b :: L))))
      ((ElbowMove.natEv (.cons a (.cons b f))).eval (ElbowIsos.ofCusps φ' φ))) :
    CompatibleAt φ N
      ((ElbowMove.lift a (.lift b (.natEv f))).eval (ElbowIsos.ofCusps φ' φ)) := by
  have he : (ElbowMove.lift a (.lift b (.natEv f))).eval (ElbowIsos.ofCusps φ' φ) =
      (ElbowMove.lift a (ElbowMove.shiftEv b f)).eval (ElbowIsos.ofCusps φ' φ) :=
    congrArg (Layers.liftIso obj (ElbowLayer.eval obj e c) a) (eval_shiftEv b f)
  rw [he]
  change CompatibleAt φ N
    (Layers.liftIso obj (ElbowLayer.eval obj e c) a (_ ≪≫ _ ≪≫ _ ≪≫ _ ≪≫ _))
  rw [Layers.liftIso_trans, Layers.liftIso_trans, Layers.liftIso_trans, Layers.liftIso_trans]
  refine CompatibleAt.trans hab (Compatible.compatibleAt
      (IsRobust.lift (((hR.slideEv b L').moveSymm H).movePrepend H hφ hab
        (.cons b (.cons a (.cons b f)))) a).compatible N)
    (CompatibleAt.trans hab (Compatible.compatibleAt
        (IsRobust.lift ((hR.ofMove (.symm (.slide b a (.cons b f)))).moveAppend H hφ hab
          (.cons (.cons a (.swap b b L')) (.single (.of (.ev (b :: L')))))) a).compatible N)
      (CompatibleAt.trans hab (Compatible.compatibleAt
          (IsRobust.lift ((((hR.ofMove (.symm (.slide b b f))).moveLift a).moveAppend H hφ hab
            (.single (.of (.ev (b :: L'))))).movePrepend H hφ hab
                (.swap b a (b :: L))) a).compatible
          N)
        (CompatibleAt.trans hab ?_ (Compatible.compatibleAt
          (IsRobust.lift ((hR.slideEv b L).moveAppend H hφ hab (.single (.cons b f))) a).compatible
          N))))
  refine (congrArg (CompatibleAt φ N)
    ((Layers.liftIso_prepend (hom := fun {L L'} => ElbowLayer.eval obj e c) a
      (Layer.swap b a (b :: L))
      (p := .cons (.cons a (.swap b b L)) (.cons (.cons a (.cons b (.cons b f)))
        (.single (.of (.ev (b :: L'))))))
      (q := .cons (.cons a (.swap b b L)) (.cons (.of (.ev (b :: L))) (.single (.cons b f))))
          _).trans
    (congrArg (whiskerLeftIso _) (Layers.liftIso_prepend
      (hom := fun {L L'} => ElbowLayer.eval obj e c) a (Layer.cons a (Layer.swap b b L))
      ((ElbowMove.natEv (.cons b f)).eval (ElbowIsos.ofCusps φ' φ)))))).mpr ?_
  exact CompatibleAt.prepend H hφ hab (.mk (.word _ _))
    (CompatibleAt.prepend H hφ hab (.mk (.word _ _))
      (compatibleAt_lift_natEv H hφ hab hR a (.cons b f) _ h))

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
