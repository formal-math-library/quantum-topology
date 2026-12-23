/-
Centres of fusion categories and centres of finite tensor categories.
-/
import Canon.HigherFusion.GappedBoundary.LoopValues
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.TensorCat.FusionCenter

/-!
# Centres of fusion categories

A complex linear braided category is the Drinfeld centre of a fusion category when it is the centre
of a finite tensor category that is a fusion category.

* `SharedLemmasB.FusionCentres.isFusionCenter_iff`
-/

namespace SharedLemmasB.FusionCentres

open CategoryTheory TensorCat

/-- A complex linear braided category is the centre of a fusion category, in the sense of the Witt
group, exactly when some finite tensor category that is a fusion category has it as its centre, in
the sense of the gapped boundary theories. -/
theorem isFusionCenter_iff (B : Type 1) [Category.{0} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] :
    IsFusionCenter ℂ B ↔
      ∃ Φ : FinTensorCat.{0, 0, 1} ℂ, IsFusion ℂ Φ.carrier ∧ HigherFusion.IsCentreOf B Φ := by
  constructor
  · rintro ⟨A, _, _, _, _, _, _, hA, hB⟩
    exact ⟨{ carrier := A
             isFiniteAbelian := inferInstance
             tensor_bilinear := isRightExactBilinear_curriedTensor_of_rigid ℂ A hA.rigid
             rigid := hA.rigid }, hA, hB⟩
  · rintro ⟨Φ, hΦ, hB⟩
    exact ⟨Φ.carrier, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, hΦ, hB⟩

end SharedLemmasB.FusionCentres
