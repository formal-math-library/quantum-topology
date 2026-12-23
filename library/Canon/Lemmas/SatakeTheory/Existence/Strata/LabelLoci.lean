import Canon.ClassicalLanglands.MarkedPoints
import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.DerivedGeometry.IndProper.SubprestackAdjointable
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.LanglandsTheory.Kashiwara.Equations

/-!
# Loci where labelled points agree and are disjoint

Let the points of a prestack in groupoids come with labelled points of a scheme.  For two partitions
of the labels, the points at which the labelled points agree along the first and have disjoint
graphs off the second form a locus, and sheaves on a prestack over the de Rham prestack restrict to
the part over it.

## Main definitions

* `SatakeTheory.PointLabels`: labelled points.
* `SatakeTheory.PointLabels.locus`: the locus of two partitions.
* `SatakeTheory.PointLabels.restrict`: restriction of sheaves to the part over it.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite ClassicalLanglands DerivedGeometry
  LanglandsStatement

noncomputable section

namespace SatakeTheory

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

variable {k : Type u} [Field k]

/-- Points of a scheme with labels at the points of a prestack in groupoids. -/
structure PointLabels (X : Over (Spec (CommRingCat.of k))) (W : ClassicalPrestack k)
    (ι : Type*) where
  /-- The point with a label. -/
  point (i : ι) (a : W.obj) : testScheme (W.p.obj a) ⟶ X
  /-- The points are natural. -/
  map_point (i : ι) {a b : W.obj} (φ : a ⟶ b) : testHom (W.p.map φ) ≫ point i a = point i b

namespace PointLabels

variable {X : Over (Spec (CommRingCat.of k))} {W : ClassicalPrestack k} {ι : Type*}
  (x : PointLabels X W ι)

/-- Two labels have disjoint points. -/
def IsDisjoint (i j : ι) (a : W.obj) : Prop :=
  LiesOffGraphs (fun _ : PUnit.{1} => (x.point i a).left) (𝟙 _) (x.point j a).left

/-- The points at which labels agree along `R` and are disjoint off `C`. -/
def locus (R C : Setoid ι) : Set W.obj :=
  {a | (∀ i j, R i j → x.point i a = x.point j a) ∧ ∀ i j, ¬ C i j → x.IsDisjoint i j a}

variable {x} {R C : Setoid ι}

/-- Disjoint points stay disjoint. -/
theorem IsDisjoint.of_hom {i j : ι} {a b : W.obj} (h : x.IsDisjoint i j a) (φ : a ⟶ b) :
    x.IsDisjoint i j b := by
  rw [IsDisjoint, ← x.map_point i φ, ← x.map_point j φ]
  simpa using LiesOffGraphs.restrict h (testHom (W.p.map φ)).left

/-- A locus contains the targets of maps out of it. -/
theorem locus_of_hom {a b : W.obj} (φ : a ⟶ b) (ha : a ∈ x.locus R C) : b ∈ x.locus R C :=
  ⟨fun i j h => by rw [← x.map_point i φ, ← x.map_point j φ, ha.1 i j h],
    fun i j h => (ha.2 i j h).of_hom φ⟩

/-- Its points over reduced algebras contain the targets of edges out of them. -/
theorem deRhamSet_locus_closed (a b : (deRham W).points _⦋0⦌) (g : SSet.Edge a b)
    (ha : a ∈ deRhamSet W (x.locus R C)) : b ∈ deRhamSet W (x.locus R C) :=
  locus_of_hom (nerve.homEquiv (g.map (deRhamPoints W))) ha

variable (x) [CharZero k] {U : Prestack k} (t : U ⟶ deRham W)

variable (R C) in
/-- The part of a prestack over a locus. -/
abbrev part : Prestack k :=
  subprestack U (subprestack.preimage_closed (x.deRhamSet_locus_closed (R := R) (C := C)) t)

variable (R C) in
/-- Restriction of sheaves to the part over a locus. -/
abbrev restrict : qcohHo.obj (op U) ⥤ qcohHo.obj (op (x.part R C t)) :=
  sheafPullback (subprestackMap U _)

end PointLabels

end SatakeTheory

end
