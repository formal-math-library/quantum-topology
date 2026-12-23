import Canon.MainEquivalence.RationalFrame

/-!
# Places and rational points

## Main results

* `ClassicalLanglands.FunctionField.exists_place_eq`: over an algebraically closed field the places
  of a curve are those of the rational points.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet

namespace ClassicalLanglands.FunctionField

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **Each place is that of a rational point.** -/
theorem exists_place_eq (y : Place k (FunctionField X)) :
    ∃ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X, place x = y := by
  have := CurveBridge.isIntegral X.hom
  obtain ⟨⟨z, hz⟩, rfl⟩ := CurveBridge.toPlace_surjective X.hom y
  refine ⟨Over.homMk (pointOfClosedPoint X.hom z hz) (pointOfClosedPoint_comp X.hom z hz), ?_⟩
  exact congrArg (CurveBridge.toPlace X.hom)
    (Subtype.ext (pointOfClosedPoint_apply X.hom z hz _))

end ClassicalLanglands.FunctionField
