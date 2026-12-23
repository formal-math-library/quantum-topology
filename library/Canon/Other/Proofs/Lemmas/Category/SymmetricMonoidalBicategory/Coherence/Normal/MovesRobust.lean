import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.CancelNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ElbowHeads
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ExchangeMoves
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.RobustMoves
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.NatCoevCoev
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.InterchangeLift

/-!
# All moves with elbows are robust

Compatibility with reduction at the head propagates to every move with elbows, with any letters in
front and in any longer path: first for the moves that do not interchange two removals, then, with
these, for the interchange of a removal with every layer.

## Main results

* `PairNormal.robustMoves`: the moves other than the interchange of two removals are robust.
* `PairNormal.isRobust_elbowMove`: every move with elbows is robust.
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

/-- The interchange of an insertion with every layer is robust, as it is with a removal. -/
theorem isRobust_natCoev_of_ev (H : GaugeCoherent obj c) (hab : a ≠ b)
    (hev : SlideTwiceEv obj e) (hcoev : SlideTwiceCoev obj c)
    (hh : ∀ L, Compatible φ
      ((ElbowMove.natCoev (.of (.ev (a := a) (b := b) L))).eval (ElbowIsos.ofCusps φ' φ)))
    {L L' : List O} (f : Layer (ElbowLayer a b) L L') :
    IsRobust φ ((ElbowMove.natCoev f).eval (ElbowIsos.ofCusps φ' φ)) := by
  have hφ : CancelNatural φ := cancelNatural H φ
  refine isRobust_natCoev_of_compatible H hφ hab
    (fun x y _ _ f => isRobust_slide H hφ hab hev hcoev x y f) (isRobust_involution H hφ)
    (fun f => compatible_natCoev_of_heads H hφ hab _ ?_ f) f
  intro K K' g
  cases g with
  | ev => exact hh _
  | coev => exact compatible_natCoev_coev H hφ hab _ _

/-- The moves other than the interchange of two removals are robust. -/
theorem robustMoves (H : GaugeCoherent obj c) (hab : a ≠ b) (hev : SlideTwiceEv obj e)
    (hcoev : SlideTwiceCoev obj c)
    (hh : ∀ L, Compatible φ
      ((ElbowMove.natCoev (.of (.ev (a := a) (b := b) L))).eval (ElbowIsos.ofCusps φ' φ)))
    (hf : ∀ L, IsRobust φ
      ((ElbowMove.zigzagFst (a := a) (b := b) L).eval (ElbowIsos.ofCusps φ' φ)))
    (hs : ∀ L, IsRobust φ
      ((ElbowMove.zigzagSnd (a := a) (b := b) L).eval (ElbowIsos.ofCusps φ' φ))) :
    RobustMoves φ (ElbowIsos.ofCusps φ' φ) where
  ofMove m := isRobust_ofMove H (cancelNatural H φ) hab hev hcoev m
  natCoev f := isRobust_natCoev_of_ev H hab hev hcoev hh f
  natEv h := isRobust_natEv H (cancelNatural H φ) hab h _
  slideEv x L := isRobust_slideEv H (cancelNatural H φ) hab x L
  zigzagFst := hf
  zigzagSnd := hs

/-- Every move with elbows is robust once the interchanges of a removal at the head are compatible
with reduction. -/
theorem isRobust_elbowMove (H : GaugeCoherent obj c) (hab : a ≠ b) (hev : SlideTwiceEv obj e)
    (hcoev : SlideTwiceCoev obj c) (hR : RobustMoves φ (ElbowIsos.ofCusps φ' φ))
    (hh : ∀ {K K' : List O} (g : ElbowLayer a b K K'),
      Compatible φ ((ElbowMove.natEv (.of g)).eval (ElbowIsos.ofCusps φ' φ)))
    {L L' : List O} {p q : Layers (ElbowLayer a b) L L'} (m : ElbowMove a b p q) :
    IsRobust φ (m.eval (ElbowIsos.ofCusps φ' φ)) := by
  have hφ : CancelNatural φ := cancelNatural H φ
  induction m with
  | ofMove m => exact hR.ofMove m
  | natEv f =>
    exact isRobust_natEv_of_compatible H hφ hab
      (fun x y _ _ f => isRobust_slide H hφ hab hev hcoev x y f)
      (fun f => compatible_natEv_of_heads H hφ hab _ hh f) f
  | natCoev f => exact hR.natCoev f
  | slideEv x L => exact hR.slideEv x L
  | slideCoev x L => exact isRobust_slideCoev H hφ hab x L
  | zigzagFst L => exact hR.zigzagFst L
  | zigzagSnd L => exact hR.zigzagSnd L
  | symm m ih => exact ih.moveSymm H
  | trans m n ih ih' => exact ih.moveTrans hab ih'
  | prepend f m ih => exact ih.movePrepend H hφ hab f
  | append m r ih => exact ih.moveAppend H hφ hab r
  | lift x m ih => exact ih.moveLift x

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
