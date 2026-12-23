import Canon.Lemmas.DerivedGeometry.DeRhamLine.TowerAnodyne
import Canon.Lemmas.LanglandsStatement.LocalSystems.Stratification.Leibniz
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.TowerModel

/-!
# The coordinate rings of the charts among the points of the de Rham prestack

A *chart point* of a class of points of the de Rham prestack of the line is a point from which
the maps to each member are given by the elements near its coordinate. The polynomials are one
for the points of finite type, the Laurent polynomials for those with invertible coordinate. Its
algebra has a derivation taking the coordinate to one, and two maps out of it differ by the
Taylor series of that derivation in the difference of the images of the coordinate. We also
record the algebras `R ⊗ z.alg` of a family over these points.
-/

noncomputable section

open CategoryTheory Polynomial
open scoped TensorProduct LaurentPolynomial

namespace SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.LinePoint

open _root_.DerivedGeometry.DeRhamLine _root_.DerivedGeometry.DeRhamLine.LinePoint

universe u

variable {k : Type u} [CommRing k]

/-- The element of a thickening. -/
theorem pt_thickening (z : LinePoint k) (m : ℕ) :
    (z.thickening m).pt =
      algebraMap z.alg (Thickening k z.alg m) z.pt + Thickening.eps k z.alg m := by
  rw [← coord_alg z]
  rfl

end SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.LinePoint

end
