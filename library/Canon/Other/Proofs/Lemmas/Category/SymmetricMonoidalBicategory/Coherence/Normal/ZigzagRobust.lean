import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.CancelNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ElbowRobust
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.ZigzagFst
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.ZigzagSnd
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ZigzagLift.Fst
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ZigzagLift.Snd
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.CoevForward
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.Ev

/-!
# Zigzags are robust

The straightened zigzag on the second letter is compatible with reduction at one exchanged pair at
the front, by the passage of a letter; hence everywhere, and with any letters in front. The zigzag
on the first letter is treated likewise, given that it is robust behind an inserted and exchanged
pair.

## Main results

* `PairNormal.isRobust_zigzagSnd`: the zigzag on the second letter is robust.
* `PairNormal.isRobust_zigzagFst`: so is the zigzag on the first letter, if it is robust behind an
  inserted and exchanged pair.
* `PairNormal.isRobust_of_zigzagFst_behind`: then every move with elbows is robust.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

namespace PairNormal

/-- The zigzag on the second letter is robust. -/
theorem isRobust_zigzagSnd (H : GaugeCoherent obj c) (hab : a ≠ b) (L : List O) :
    IsRobust φ ((ElbowMove.zigzagSnd (a := a) (b := b) L).eval (ElbowIsos.ofCusps φ' φ)) := by
  have hφ : CancelNatural φ := cancelNatural H φ
  have hev : SlideTwiceEv obj e := slideTwiceEv obj e
  have hcoev : SlideTwiceCoev obj c := slideTwiceCoev obj c
  refine isRobust_zigzagSnd_of_compatible H hφ hab hev hcoev
    (compatible_zigzagSnd H hφ hab (fun x y _ _ f => isRobust_slide H hφ hab hev hcoev x y f)
      fun n P => ?_) L
  let Z := pairList a b P
  refine compatibleAt_zigzagSnd_swap H hφ hab n P
    (.trans
      (.prepend (.cons a (.of (.coev (b :: Z)))) (.prepend (.cons a (.swap a b (b :: Z)))
        (.prepend (.cons a (.cons b (.of (.ev Z)))) (.symm (.ofMove (.involution a b Z))))))
      (.append (.zigzagSndPass a b a Z) (.single (.swap b a Z))))
    ?_ ((eval_shiftZigzagSnd a Z).trans ?_)
  · exact (((((isRobust_ofMove H hφ hab hev hcoev
      (Move.involution (G := ElbowLayer a b) a b Z)).symm H).prepend H hφ hab _).prepend H hφ hab
        _).prepend H hφ hab _).trans hab
      ((isRobust_zigzagSndPass H hφ hab hev hcoev a Z).append H hφ hab _)
  · exact (Iso.trans_assoc _ _ _).symm

/-- The zigzag on the first letter is robust if it is so behind an inserted and exchanged pair. -/
theorem isRobust_zigzagFst (H : GaugeCoherent obj c) (hab : a ≠ b)
    (hS : ∀ Z : List O, IsRobust φ ((ElbowMove.prepend (.of (.coev Z))
      (.prepend (.swap a b Z) (.lift b (.zigzagFst (a := a) (b := b) Z)))).eval
        (ElbowIsos.ofCusps φ' φ)))
    (L : List O) :
    IsRobust φ ((ElbowMove.zigzagFst (a := a) (b := b) L).eval (ElbowIsos.ofCusps φ' φ)) := by
  have hφ : CancelNatural φ := cancelNatural H φ
  have hev : SlideTwiceEv obj e := slideTwiceEv obj e
  have hcoev : SlideTwiceCoev obj c := slideTwiceCoev obj c
  refine isRobust_zigzagFst_of_compatible H hφ hab hev hcoev
    (compatible_zigzagFst H hφ hab (fun x y _ _ f => isRobust_slide H hφ hab hev hcoev x y f)
      fun n P => ?_) L
  let Z := pairList a b P
  refine compatibleAt_zigzagFst_id H hφ hab n P (hS Z)
    (.trans
      (.prepend (.cons b (.cons a (.of (.coev Z)))) (.prepend (.cons b (.cons a (.swap a b Z)))
        (.prepend (.cons b (.of (.ev (a :: Z)))) (.symm (.ofMove (.involution b a Z))))))
      (.append (.zigzagFstPass a b b Z) (.single (.swap a b Z))))
    ?_ ((eval_shiftZigzagFst b Z).trans ?_)
  · exact (((((isRobust_ofMove H hφ hab hev hcoev
      (Move.involution (G := ElbowLayer a b) b a Z)).symm H).prepend H hφ hab _).prepend H hφ hab
        _).prepend H hφ hab _).trans hab
      ((isRobust_zigzagFstPass H hφ hab hev hcoev b Z).append H hφ hab _)
  · exact (Iso.trans_assoc _ _ _).symm

/-- Every move with elbows is robust if the zigzag on the first letter is robust behind an inserted
and exchanged pair. -/
theorem isRobust_of_zigzagFst_behind (H : GaugeCoherent obj c) (hab : a ≠ b)
    (hU : ∀ x y z : M, UnitPassSplits x y z)
    (hS : ∀ Z : List O, IsRobust φ ((ElbowMove.prepend (.of (.coev Z))
      (.prepend (.swap a b Z) (.lift b (.zigzagFst (a := a) (b := b) Z)))).eval
        (ElbowIsos.ofCusps φ' φ)))
    {L L' : List O} {p q : Layers (ElbowLayer a b) L L'} (m : ElbowMove a b p q) :
    IsRobust φ (m.eval (ElbowIsos.ofCusps φ' φ)) :=
  isRobust_of_zigzags H hab hU (isRobust_zigzagFst H hab hS) (isRobust_zigzagSnd H hab) m

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
