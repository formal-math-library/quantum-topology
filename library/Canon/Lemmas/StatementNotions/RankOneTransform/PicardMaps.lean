import Canon.ClassicalLanglands.Picard.AbelJacobi
import Canon.ClassicalLanglands.Picard.Maps.AbelJacobi
import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobiUnique
import Canon.Lemmas.LanglandsStatement.RankOne.TensorMaps

/-!
# The maps of the Picard stack of a curve

The map `x ↦ O(x)` given by the dual of the ideal of the diagonal is an Abel–Jacobi map; that the
tensor product of the Picard stack is a tensor product map is `FurtherTheory.isTensorMap_picardTensor`.

## Main results

* `FurtherTheory.isAbelJacobiMap_abelJacobi`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands Scheme.LineClass Autoduality

noncomputable section

namespace FurtherTheory

/-- **The map `x ↦ O(x)` of a smooth projective curve is an Abel–Jacobi map**: the line bundle of
the diagonal classifies it. -/
theorem isAbelJacobiMap_abelJacobi {k : Type u} [Field k] [IsAlgClosed k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] :
    IsDiagonalMap (abelJacobi X) := by
  obtain ⟨e⟩ := mk_eq_one_iff.1 (show Scheme.LineClass.mk _ (diagonalBundle X).2 *
      graphIdealClass (𝟙 X) = 1 from by
    rw [show Scheme.LineClass.mk _ (diagonalBundle X).2 = (graphIdealClass (𝟙 X))⁻¹ from
      (Scheme.LineClass.inv_mk _).symm, inv_mul_cancel])
  exact ⟨(diagonalBundle X).1, (diagonalBundle X).2, ⟨e⟩, ⟨Iso.refl _⟩⟩

end FurtherTheory

end
