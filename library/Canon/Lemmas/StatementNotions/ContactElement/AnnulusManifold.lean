/-
The contact manifold of the open book with annular pages.
-/
import Canon.FloerAnalysis.Naturality.Based
import Canon.Lemmas.FloerTheory.SphereCircleClasses
import Canon.Lemmas.Manifold3.SphereCircleEquator

/-!
# The product of the two-sphere and the circle as a based contact manifold

## Main definitions

* `StatementNotions.annulusManifold`: the product with the orientation of the contact structure whose
  open book has annular pages, and a point.
-/

open FloerAnalysis HeegaardFloer

noncomputable section

namespace StatementNotions

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The product of the two-sphere and the circle, with the orientation of the contact structure whose
open book has annular pages and with a point on a page. -/
def annulusManifold : BasedThreeManifold :=
  haveI := FloerTheory.SphereCircleClasses.connectedSpace
  { carrier := SphereCircleModel.Space
    orientation := -SphereCircleModel.orientation
    basepoint := Manifold3.SphereCircle.equator (Circle.exp Real.pi) 1 }

end StatementNotions
