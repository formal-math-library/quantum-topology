import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.NatCoevEv
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.NatEvCoev
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.NatEvEv
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.MovesRobust
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.CoevForward
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.Ev

/-!
# Every move with elbows is robust given the zigzags

Once the unit passes a product as it passes its factors and the two zigzags are robust, the
interchanges of the elbows at the head are compatible with reduction, so every move with elbows is
robust.

## Main results

* `PairNormal.isRobust_of_zigzags`: every move with elbows is robust.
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

/-- Every move with elbows is robust once both zigzags are. -/
theorem isRobust_of_zigzags (H : GaugeCoherent obj c) (hab : a ≠ b)
    (hU : ∀ x y z : M, UnitPassSplits x y z)
    (hf : ∀ L, IsRobust φ
      ((ElbowMove.zigzagFst (a := a) (b := b) L).eval (ElbowIsos.ofCusps φ' φ)))
    (hs : ∀ L, IsRobust φ
      ((ElbowMove.zigzagSnd (a := a) (b := b) L).eval (ElbowIsos.ofCusps φ' φ)))
    {L L' : List O} {p q : Layers (ElbowLayer a b) L L'} (m : ElbowMove a b p q) :
    IsRobust φ (m.eval (ElbowIsos.ofCusps φ' φ)) := by
  have hφ : CancelNatural φ := cancelNatural H φ
  have hev : SlideTwiceEv obj e := slideTwiceEv obj e
  have hcoev : SlideTwiceCoev obj c := slideTwiceCoev obj c
  have hR : RobustMoves φ (ElbowIsos.ofCusps φ' φ) :=
    robustMoves H hab hev hcoev (compatible_natCoev_ev H hφ hab hU hs) hf hs
  refine isRobust_elbowMove H hab hev hcoev hR (fun {K K'} g => ?_) m
  cases g with
  | ev => exact compatible_natEv_ev H hφ hab hR _
  | coev =>
    exact compatible_natEv_coev H hφ hab
      (fun x y _ _ f => isRobust_slide H hφ hab hev hcoev x y f) (fun L => (hs L).compatible) _

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
