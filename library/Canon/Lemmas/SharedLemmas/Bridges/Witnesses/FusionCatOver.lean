import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic.Sanity
import Canon.Lemmas.SharedLemmas.Bridges.FusionCatOver
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.StandardForms.GaloisSignature.Sanity

/-!
# A bundled fusion category over a symmetric fusion category that is not official

The official fusion categories over a symmetric fusion category are a special case of the bundled
ones, by `SharedLemmas.isFusionOver_iff`. Here the special case is seen to be a proper one: the
charges embed the representations of the group with two elements in the Drinfeld centre of the
vector spaces graded by it, and all lines become isomorphic when the half-braidings are forgotten.
-/

open CategoryTheory TensorCat StandardForms.GaloisSignature

namespace SharedLemmas

attribute [local instance] Sanity.instSymmetricGradedByTwo Sanity.instBraidedChargeLift

/-- The abelian structure of the vector spaces graded by the group with two elements. -/
noncomputable local instance instAbelianGradedByTwo : Abelian (VecG.GradedByTwo ℂ) :=
  IsLocallyFinite.toAbelian ℂ _

/-- Duals for the vector spaces graded by the group with two elements. -/
noncomputable local instance instRigidGradedByTwo : RigidCategory (VecG.GradedByTwo ℂ) :=
  IsMultitensor.rigidCategory ℂ _

/-- The vector spaces graded by the group with two elements are a fusion category. -/
local instance instFusionGradedByTwo : IsFusionCategory ℂ (VecG.GradedByTwo ℂ) :=
  isFusionCategory_iff_isFusion.2 inferInstance

/-- The vector spaces graded by the group with two elements, with the charges in their centre, are a
bundled fusion category over the representations of the group that is not an official one. -/
theorem exists_centreData_not_isFusionOver :
    (∃ B : FusionCatOver ℂ (VecG.GradedByTwo ℂ),
      centreData B = ⟨⟨VecG.GradedByTwo ℂ⟩, VecG.chargeLift ℂ, inferInstance⟩) ∧
      ¬ IsFusionOver ℂ (VecG.chargeLift ℂ) :=
  ⟨(exists_centreData_eq_iff ⟨VecG.GradedByTwo ℂ⟩ (VecG.chargeLift ℂ)).2
    ⟨Sanity.full_charge, inferInstance⟩, Sanity.not_isFusionOver_charge⟩

end SharedLemmas
