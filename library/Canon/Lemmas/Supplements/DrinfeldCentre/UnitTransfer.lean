/-
The laws of the unit of the Drinfeld centre along monoidal equivalences.
-/
import Canon.Lemmas.Supplements.DrinfeldCentre.OverUnit

/-!
# The laws of the unit pass along monoidal equivalences

* `Supplements.unitLaws_of_isBiequivalence`: a monoidal bicategory has `UnitLaws` if some monoidal
  biequivalence leads from it to one that has them.
* `Supplements.centreLaws_of_isBiequivalence`: the same for the other laws of the centre.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FurtherProofs.EmergentFermions
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace Supplements

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  {MB : MonoidalBicategory B} {MB' : MonoidalBicategory B'}

section Image

variable {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
  [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
  (E : Pseudofunctor.Ends H.toPseudofunctor (Pseudofunctor.id B')) (hH : H.HTA1 MB MB')
  (hH' : H.HTA2 MB MB')

include E hH hH' in
/-- The laws of the unit pass to the source of a monoidal equivalence. -/
theorem unitLaws_of_image (L : UnitLaws MB') : UnitLaws MB := by
  have hι := isEquivalence_ι H
  have hi (a : B) : Bicategory.IsEquivalence (𝟙 (H.obj a)) := isEquivalence_id (H.obj a)
  have hn := squaresNatural_unit (H := H)
  have hm := squaresMonoidal_unit hH hH'
  have hg {a : B} (g : TwoHalfBraiding MB a) := squaresMonoidal_push E (hi a) g
  constructor
  · intro x y x' y' g g'
    exact Pseudofunctor.OverCell.unique (isEquivalence_monoidalityEnd hι (hi x) (hi y))
      (overCell_monoidalityNatLeft hn (idNat (H.map g)) (idNat (H.map g'))
        (hm _ _ (hi x') (hi y')) (hi x) (hi y))
      (overCell_monoidalityNatRight hn (idNat (H.map g)) (idNat (H.map g'))
        (hm _ _ (hi x) (hi y)) (hi x) (hi y)) (L.natural (H.map g) (H.map g'))
  · intro x y z
    exact Pseudofunctor.OverCell.unique
      (isEquivalence_monoidalityEnd (isEquivalence_tensorEnd hι (hi x)) (hi y) (hi z))
      (overCell_cocycleA hH hm (hi x) (hi y) (hi z) hn)
      (overCell_cocycleB hH hm (hi x) (hi y) (hi z)) (L.cocycle _ _ _)
  · intro a g
    exact cellMonoidal_of_over (isEquivalence_tensorEnd hι (hi a))
      (cellsOver_leftUnitorCell hH hH' (hi a) (imageSquare E hH g))
      (SquaresMonoidal.tensor hH hι (hi a) hm (hg g)) (hg g) (L.left (imageBraiding E hH g))
  · intro a g
    exact cellMonoidal_of_over (isEquivalence_tensorEnd (hi a) hι)
      (cellsOver_rightUnitorCell hH hH' (hi a) (imageSquare E hH g))
      (SquaresMonoidal.tensor hH (hi a) hι (hg g) hm) (hg g) (L.right (imageBraiding E hH g))
  · intro a b h g
    exact cellCompatible_of_over
      (isEquivalence_tensorEnd (isEquivalence_tensorEnd (hi a) hι) (hi b))
      ((cellsOver_rightUnitorCell hH hH' (hi a) (imageSquare E hH h)).tensor
        (isEquivalence_tensorEnd (hi a) hι) (hi b) (cellsOver_idCell (imageSquare E hH g)))
      ((cellsOver_associatorCell hH).compCell ((cellsOver_idCell (imageSquare E hH h)).tensor
        (hi a) (isEquivalence_tensorEnd hι (hi b))
        (cellsOver_leftUnitorCell hH hH' (hi b) (imageSquare E hH g))))
      (overCell_mu hH' (hi a) (hi b)) (L.mu (imageBraiding E hH h) (imageBraiding E hH g))

include E hH hH' in
/-- The laws of the centre pass to the source of a monoidal equivalence. -/
theorem centreLaws_of_image (L : CentreLaws MB') : CentreLaws MB where
  toTensorLaws := tensorLaws_of_image E hH L.toTensorLaws
  exists_unit := L.exists_unit.map fun U => pullCentreUnit E hH U hH'
  braiding {a b} h g :=
    have ha := isEquivalence_id (H.obj a)
    have hb := isEquivalence_id (H.obj b)
    have hm := squaresMonoidal_push E ha h
    have hm' := squaresMonoidal_push E hb g
    cellMonoidal_of_over (isEquivalence_tensorEnd ha hb)
      (cellsOver_braidingCell hb (squaresNatural_push E ha h) hm
        fun _ _ _ hi => isEquivalence_tensorEnd hb hi)
      (SquaresMonoidal.tensor hH ha hb hm hm') (SquaresMonoidal.tensor hH hb ha hm' hm)
      (L.braiding (imageBraiding E hH h) (imageBraiding E hH g))
  cellCompatible_monoidality := cellCompatible_monoidality_of_image E hH L
  braidingCell_composite := braidingCell_composite_of_image E hH L

end Image

variable (K : MonoidalHomomorphism MB MB') (hK : K.toPseudofunctor.IsBiequivalence)

include hK in
/-- **The laws of the unit of the centre pass along monoidal biequivalences.** -/
theorem unitLaws_of_isBiequivalence (L : UnitLaws MB') : UnitLaws MB := by
  have (a b : B) :
      (K.toMonoidalHomomorphismData.toPseudofunctor.mapFunctor a b).IsEquivalence := hK.2 a b
  obtain ⟨E⟩ := Pseudofunctor.nonempty_ends hK (Pseudofunctor.id B')
  exact unitLaws_of_image (H := K.toMonoidalHomomorphismData) E K.hta1 K.hta2 L

include hK in
/-- **The laws of the centre pass along monoidal biequivalences.** -/
theorem centreLaws_of_isBiequivalence (L : CentreLaws MB') : CentreLaws MB := by
  have (a b : B) :
      (K.toMonoidalHomomorphismData.toPseudofunctor.mapFunctor a b).IsEquivalence := hK.2 a b
  obtain ⟨E⟩ := Pseudofunctor.nonempty_ends hK (Pseudofunctor.id B')
  exact centreLaws_of_image (H := K.toMonoidalHomomorphismData) E K.hta1 K.hta2 L

end Supplements

end
