import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe
import Canon.Lemmas.SatakeTheory.Existence.Strata.LabelLoci

/-!
# The labelled points of the Grassmannian

The points of the Beilinson–Drinfeld Grassmannian of `n + 1` points come with `n + 1` labelled
points of the curve.

## Main definitions

* `SatakeTheory.grassmannianLabels`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation (labelMap labelMap_comp)

namespace SatakeTheory

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] (n : ℕ)

/-- **The labelled points** of the Beilinson–Drinfeld Grassmannian. -/
def grassmannianLabels : PointLabels X (grassmannianGerbe k H X n)
    (FactorisationColour.whole.{u + 1} n true).Label where
  point i A := A.obj.point.chain.points (labelMap (eqToHom A.obj.operation_eq) i)
  map_point i A B φ := by
    refine Eq.trans ?_ (φ.hom.hom.chain.points_eq _).symm
    refine congrArg (testHom φ.hom.hom.chain.map ≫ A.obj.point.chain.points ·) ?_
    refine Eq.trans ?_ (labelMap_comp (eqToHom B.obj.operation_eq) i)
    rw [φ.hom.operation_eq, eqToHom_trans]

end SatakeTheory

end
