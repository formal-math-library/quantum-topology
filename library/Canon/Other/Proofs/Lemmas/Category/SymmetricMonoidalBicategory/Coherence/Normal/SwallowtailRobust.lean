import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.UnitSplit
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.Swallowtail
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ZigzagRobust

/-!
# Every move with elbows is robust given the swallowtail

When the gauges are coherent, the swallowtail on the coevaluation is all that the moves with elbows
need to be robust.

## Main results

* `PairNormal.isRobust_of_swallowtail`.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

/-- Every move with elbows is robust given the swallowtail on the coevaluation. -/
theorem PairNormal.isRobust_of_swallowtail (H : GaugeCoherent obj c) (hab : a ≠ b)
    (hsw : (zigzagCoevIso e (c ≫ braiding (obj a) (obj b))).hom ≫
        (c ≫ braiding (obj a) (obj b)) ◁ tensorHom₂ φ.hom (𝟙 (𝟙 (obj a))) =
      (c ≫ braiding (obj a) (obj b)) ◁ tensorHom₂ (𝟙 (𝟙 (obj b))) φ'.hom)
    {L L' : List O} {p q : Layers (ElbowLayer a b) L L'} (m : ElbowMove a b p q) :
    PairNormal.IsRobust φ (m.eval (ElbowIsos.ofCusps φ' φ)) :=
  PairNormal.isRobust_of_zigzagFst_behind H hab unitPassSplits
    (SymmetricMonoidalComputad.isRobust_coev_zigzagFst H hab (slideTwiceEv obj e)
      (slideTwiceCoev obj c) unitPassSplits (PairNormal.isRobust_zigzagSnd H hab) hsw) m

end Canon.SymmetricMonoidalBicategoryData
