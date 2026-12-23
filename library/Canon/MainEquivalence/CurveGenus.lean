import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineOpen

/-!
# The genus of a smooth projective curve

The genus of a smooth projective connected curve over a field is that of its field of rational
functions.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The genus of a smooth projective connected curve. -/
def curveGenus (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] : ℕ :=
  haveI := IsSmoothProjectiveCurve.connectedSpace X.hom
  haveI : IsIntegral X.left := CurveBridge.isIntegral_of_connected X.hom
  letI := AlgebraicSet.functionFieldAlgebra X.hom
  CurveField.genus k X.left.functionField

end SatakeTheory.MainEquivalence
