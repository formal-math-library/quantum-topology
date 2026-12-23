import Canon.Lemmas.Manifold3.SeifertProduct
import Canon.Published3.Manifold3.ProductFibration

/-!
# The product Seifert fibration

The proofs construct a Seifert fibration of the product of a surface with the circle.  It is the
official product fibration, and the only one.

## Main results

* `Published3.Links.isProductFibration_iff`
-/

open Manifold3

namespace Published3.Links

variable {F : Type*} [TopologicalSpace F]

/-- **The product Seifert fibration.**  For a surface whose product with the circle is an
orientable 3-manifold, the official product fibration is the constructed one. -/
theorem isProductFibration_iff (hF : HasDiscNhds F) (hM : IsOrientableManifold (F × Circle))
    (S : SeifertFibration (F × Circle)) :
    IsProductFibration S ↔ S = SeifertFibration.prodCircle hF hM := by
  constructor
  · intro h
    have hS : S.fibres = (SeifertFibration.prodCircle hF hM).fibres := Setoid.ext h
    cases S
    cases hS
    rfl
  · rintro rfl x y
    exact Iff.rfl

end Published3.Links
