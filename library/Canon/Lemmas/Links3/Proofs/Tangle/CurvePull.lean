/-
Pulling a smooth simplex back along an affine map is restricting a singular simplex.
-/
import Canon.AlgebraicTopology.LocalCoefficients.Cellular
import Canon.TangleGeneral.DimensionZero.Proofs.Labelled

/-!
# Affine pullbacks of smooth simplices

A smooth simplex in `ℝ^d`, `TangleGeneral.DimensionZero.Curve`, is a singular simplex of `ℝ^d`, and
its pullback along an affine map of simplices is the restriction of the singular simplex along that
map.

## Main results

* `Published3.Links.CurvePull.toSingular_injective`: a smooth simplex is a singular simplex.
* `Published3.Links.CurvePull.toSingular_pull`: the pullback is the restriction.
-/

noncomputable section

open CategoryTheory TangleGeneral.DimensionZero
open Canon (TopologicalSimplex)
open Canon.TopologicalSimplex (affinePoint)

namespace Published3.Links.CurvePull

variable {d m q : ℕ}

/-- The affine map of standard simplices with the given images of the vertices. -/
def affineMap (x : Fin (m + 1) → TopologicalSimplex q) :
    C(SimplexCategory.toTop₀.obj (.mk m), SimplexCategory.toTop₀.obj (.mk q)) where
  toFun := affinePoint x
  continuous_toFun := Continuous.subtype_mk (continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp continuous_subtype_val).smul continuous_const) _

/-- A smooth simplex in `ℝ^d` as a singular simplex. -/
def toSingular (c : Curve d q) :
    TopCat.Sheaf.SingularSimplex (𝟙 (TopCat.of (Fin d → ℝ))) (.mk q) :=
  ⟨(⟨c.toFun, c.continuous_toFun⟩, ⟨c.toFun, c.continuous_toFun⟩), rfl⟩

/-- A smooth simplex is determined by its singular simplex. -/
theorem toSingular_injective : Function.Injective (toSingular (d := d) (q := q)) := fun _ _ h =>
  Curve.ext (congrArg (fun p => p.1.1.toFun) h)

/-- The pullback of a smooth simplex along an affine map is the restriction of the singular
simplex. -/
theorem toSingular_pull (x : Fin (m + 1) → TopologicalSimplex q) (c : Curve d q) :
    toSingular (c.pull x) = (toSingular c).restrict (affineMap x) :=
  rfl

end Published3.Links.CurvePull
