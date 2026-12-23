import Canon.Lemmas.MainEquivalence.Families.Proofs.BundleRead
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TupleLabels

/-!
# Points of a prestack with points of a curve

The de Rham prestacks of the points of a classical prestack `B` with `n` points of a curve are
spaces with points.

## Main definitions

* `SatakeTheory.MainEquivalence.prodSpaces`: the spaces.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
open SatakeTheory.Tori (bundleRelabel bundleRelabel_tuplePart)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (B : ClassicalPrestack k)

/-- **The points of `B` with `n` points of a curve.** -/
def prodSpaces : PointedSpaces X where
  space n := (B.prod (pointsStack X (ULift.{u} (Fin n)))).deRham
  relabel q := ClassicalPrestack.deRhamMap (bundleRelabel B fun i => ⟨q i.down⟩)
  relabel_comp {l m n} q r := (LanglandsTheory.deRhamMap_comp_eq
    (bundleRelabel B fun i : ULift.{u} (Fin m) => (⟨r i.down⟩ : ULift.{u} (Fin n)))
      (bundleRelabel B fun i : ULift.{u} (Fin l) => (⟨q i.down⟩ : ULift.{u} (Fin m)))).symm
  tuple _ := Tori.tuplePart B _
  relabel_tuple _ := bundleRelabel_tuplePart B _

end SatakeTheory.MainEquivalence

end
