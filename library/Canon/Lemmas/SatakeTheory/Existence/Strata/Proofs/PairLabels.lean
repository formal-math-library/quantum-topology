import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LabelLoci

/-!
# Two of the labelled points

## Main definitions and results

* `SatakeTheory.PointLabels.relabel`, `SatakeTheory.PointLabels.pair`: new labels, and two labels.
* `SatakeTheory.PointLabels.IsDisjoint.symm`: disjointness over reduced algebras is symmetric.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry

namespace SatakeTheory.PointLabels

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : ClassicalPrestack k}
  {ι : Type} (x : PointLabels X W ι)

/-- Labelled points with new labels. -/
def relabel {κ : Type} (f : κ → ι) : PointLabels X W κ :=
  ⟨fun i => x.point (f i), fun i => x.map_point (f i)⟩

/-- Two of the labelled points. -/
@[reducible] def pair (i j : ι) : PointLabels X W Bool := x.relabel (Bool.rec i j)

variable {x} [IsSmoothProjectiveCurve X.hom]

/-- Disjointness of points over a reduced algebra is symmetric. -/
theorem IsDisjoint.symm {a : W.obj} (ha : _root_.IsReduced (W.p.obj a)) {i j : ι}
    (h : x.IsDisjoint i j a) : x.IsDisjoint j i a :=
  (liesOffGraphs_iff_forall_field ha _ _).2 fun K φ hK e =>
    (liesOffGraphs_iff_forall_field ha _ _).1 h K φ hK e.symm

end SatakeTheory.PointLabels
