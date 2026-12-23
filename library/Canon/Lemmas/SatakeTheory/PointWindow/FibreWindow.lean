import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.SatakeTheory.OpenWindow.ClassWindow
import Canon.Lemmas.SatakeTheory.PointFibre.ToGrassmannian

/-!
# Windows of the fibre at a rational point

The points of the fibre of the Grassmannian with roots at a rational point have classes in the
affine Grassmannian.  Those whose class is that of a loop of level `N` map to the lattice ambient of
level `N`.

## Main definitions

* `SatakeTheory.OneLabel.fibreClass`: the classes.
* `SatakeTheory.OneLabel.fibreWindow`: the map.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement DerivedGeometry
open SatakeTheory.OpenWindow (NaturalClass)
open SatakeTheory.PointFibre (ratPoint pointClass pointClass_hom)

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)

/-- The classes of the points at a rational point. -/
def fibreClass : NaturalClass H (grassmannianGerbeAt (H := H) x) where
  cls a := pointClass a.obj.obj ht a.property
  map_cls {a b} f := (pointClass_hom ht a.property b.property f.hom.hom).symm

variable [Algebra.FinitePresentation k H] (ρ : MatrixRealisation k H) (N : ℕ)

/-- The part of level `N` of the fibre at a rational point. -/
abbrev levelFibre : ClassicalPrestack k :=
  (fibreClass ht).levelPart ρ N

/-- **The map from the part of level `N` to the lattice ambient.** -/
abbrev fibreWindow := (fibreClass ht).window ρ N

end SatakeTheory.OneLabel

end
