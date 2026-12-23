import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.FurtherReading
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.RanSheaves
import Canon.Lemmas.SatakeTheory.Tori.Orbit.FurtherColour

/-!
# Spread prestacks over sets of labels

The tuples of points with given labels and a map from their neighbourhood to a prestack are
contravariant in the labels.  A tuple with two sets of labels restricts to both.

## Main definitions

* `SatakeTheory.CoarseFunctor.labelledSpreads`: the prestacks of these tuples.
* `SatakeTheory.CoarseFunctor.firstLabels`, `SatakeTheory.CoarseFunctor.secondLabels`: the restrictions.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry LanglandsStatement LanglandsSpectral
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (leftLabel rightLabel)
open FurtherNotions.LabelSet (labelMap)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open NewLabels

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The prestacks spread over the tuples with given labels. -/
@[simps]
def labelledSpreads : (NewLabels.{u + 1} 0)ᵒᵖ ⥤ Prestack k where
  obj Q := spreadPrestack X W (Labels.{u} Q.unop.card)
  map s := spreadDiagonal X W (labelMap (toLabelSet.map s.unop))
  map_id _ := spreadDiagonal_id X W
  map_comp s s' := spreadDiagonal_comp X W (labelMap (toLabelSet.map s'.unop))
    (labelMap (toLabelSet.map s.unop))

/-- The tuple with the first labels. -/
def firstLabels : union.op ⋙ labelledSpreads X W ⟶
    (CategoryTheory.Prod.fst _ _).op ⋙ labelledSpreads X W where
  app Z := spreadDiagonal X W fun i => ⟨leftLabel Z.unop.1.card Z.unop.2.card i.down⟩
  naturality Z Z' f := by
    refine (spreadDiagonal_comp X W _ _).symm.trans (Eq.trans ?_ (spreadDiagonal_comp X W _ _))
    exact congrArg (spreadDiagonal X W) (funext fun i => congrArg ULift.up
      (union_map_left f.unop i.down))

/-- The tuple with the second labels. -/
def secondLabels : union.op ⋙ labelledSpreads X W ⟶
    (CategoryTheory.Prod.snd _ _).op ⋙ labelledSpreads X W where
  app Z := spreadDiagonal X W fun i => ⟨rightLabel Z.unop.1.card Z.unop.2.card i.down⟩
  naturality Z Z' f := by
    refine (spreadDiagonal_comp X W _ _).symm.trans (Eq.trans ?_ (spreadDiagonal_comp X W _ _))
    exact congrArg (spreadDiagonal X W) (funext fun i => congrArg ULift.up
      (union_map_right f.unop i.down))

/-- Maps of labels keep the set of the entries. -/
theorem labelledSpreads_map_comp_spreadRange {J J' : NewLabels.{u + 1} 0} (t : J ⟶ J') :
    (labelledSpreads X W).map t.op ≫ spreadRange X W (Labels.{u} J.card) =
      spreadRange X W (Labels.{u} J'.card) :=
  spreadDiagonal_spreadRange X W (FurtherNotions.LabelSet.surjective_labelMap (toLabelSet.map t))

end SatakeTheory.CoarseFunctor

end
