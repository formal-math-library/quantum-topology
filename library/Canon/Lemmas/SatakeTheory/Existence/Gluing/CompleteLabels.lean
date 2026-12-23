import Canon.Lemmas.SatakeTheory.Existence.Gluing.CompletePoints
import Canon.Lemmas.SatakeTheory.Existence.Strata.LabelLoci

/-!
# Points where labels are decided or complete

## Main definitions

* `SatakeTheory.PointLabels.decided`: the points at which any two labels agree or are disjoint.
* `SatakeTheory.PointLabels.complete`: the points that are complete along the locus where labels
  agree along a partition off which they are disjoint.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite DerivedGeometry LanglandsTheory.Kashiwara
open DerivedGeometry.ClassicalPrestack (deRham)

namespace SatakeTheory.PointLabels

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {V : ClassicalPrestack k}
  {ι : Type*} (x : PointLabels X V ι)

/-- The points at which any two labels agree or are disjoint. -/
def decided : Set ((deRham V).points _⦋0⦌) :=
  {s | ∀ i j, s ∈ deRhamSet V {a | x.point i a = x.point j a} ∨
    s ∈ deRhamSet V {a | x.IsDisjoint i j a}}

/-- The points at which the labels are disjoint off a partition, and that are complete along the
locus where they agree along it. -/
def complete : Set ((deRham V).points _⦋0⦌) :=
  {s | ∃ C : Setoid ι, s ∈ deRhamSet V (x.locus ⊥ C) ∧ IsCompleteAt (deRham V).proj s fun y _ =>
    y ∈ deRhamSet V {a | ∀ i j, C i j → x.point i a = x.point j a}}

end SatakeTheory.PointLabels
