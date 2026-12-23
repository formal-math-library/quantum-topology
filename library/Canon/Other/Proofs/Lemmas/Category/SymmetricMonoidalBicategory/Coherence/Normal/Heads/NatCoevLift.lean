import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ElbowHeads
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ExchangeMoves
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.CoevPath
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.NatCoevCoev
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.CompatibleAt
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.InterchangeLift

/-!
# An insertion interchanges with an insertion behind a letter

A pair inserted behind a letter is inserted at the head and slid
back, so two insertions interchange compatibly also where the second is behind a letter.

## Main results

* `PairNormal.compatible_natCoev_cons_coev`: the interchange with an insertion behind a letter.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)} {L L' L'' : List O}

namespace PairNormal

/-- An insertion at the head interchanges compatibly with an insertion behind a letter. -/
theorem compatible_natCoev_cons_coev (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (x : O) (L : List O) :
    Compatible φ
      ((ElbowMove.natCoev (.cons x (.of (.coev (a := a) (b := b) L)))).eval
        (ElbowIsos.ofCusps φ' φ)) := by
  rw [← coevHeadPathIso_single]
  have hκ : IsRobust φ ((ElbowMove.shiftCoevLayer a b x L).eval (ElbowIsos.ofCusps φ' φ)) :=
    IsRobust.trans hab (IsRobust.symm H (IsRobust.prepend H hφ hab _ (IsRobust.trans hab
      (IsRobust.prepend H hφ hab _
        (IsRobust.append H hφ hab ((isRobust_involution H hφ x b L).lift a) _))
      (isRobust_involution H hφ x a (b :: L)))))
      (IsRobust.append H hφ hab (isRobust_slideCoev H hφ hab x L) _)
  apply compatible_coevHeadPathIso_congr H hφ hab (IsRobust.symm H hκ)
  apply compatible_coevHeadPathIso_cons (d := ElbowIsos.ofCusps φ' φ) H hφ hab
    (compatible_natCoev_coev H hφ hab _ _)
  apply compatible_coevHeadPathIso_cons (d := ElbowIsos.ofCusps φ' φ) H hφ hab
    (isRobust_natCoev H hφ hab
      ((IsExchangeLayer.swap (obj := obj) (e := e) (c := c) b x L).cons a) _).compatible
  rw [coevHeadPathIso_single (ElbowIsos.ofCusps φ' φ)]
  exact (isRobust_natCoev H hφ hab (IsExchangeLayer.swap a x (b :: L)) _).compatible

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
