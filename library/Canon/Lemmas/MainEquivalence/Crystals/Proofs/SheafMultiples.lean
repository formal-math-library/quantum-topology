import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.UnitScalars
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Proofs.FactorScalars

/-!
# Multiples of sheaves

Scalars of the ground field act on a sheaf by multiplication on its values.  This is the action of
the linear structure of the triangulated category of sheaves.

## Main results

* `SatakeTheory.CoarseFunctor.sectionScalar_eq_smul_id`: the two actions agree.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat SSet
open LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours linearColours
  monoidalLinearColours

variable {k : Type u} [Field k] [CharZero k]

/-- **Multiplication of the values of a sheaf by a scalar** is multiplication by the scalar in the
linear category of sheaves. -/
theorem sectionScalar_eq_smul_id {Y : Prestack k} (M : StableHomotopy (isStableCategory_qcoh Y))
    (c : k) : (sectionScalar M c : M ⟶ M) = c • 𝟙 M := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let K : StableHomotopy (isStableCategory_qcoh Y) ⥤ ColoursQCoh hm Y := toColours hm Y
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso hm Y
  let f : K.obj (unitObject Y) ⊗ K.obj M ≅ K.obj M := whiskerRightIso e _ ≪≫ λ_ _
  have h : K.map (sectionScalar (unitObject Y) c) ▷ K.obj M ≫ f.hom =
      f.hom ≫ K.map (sectionScalar M c) := whiskerRight_sectionScalar_comp f.hom c
  refine K.map_injective ((cancel_epi f.hom).1 (h.symm.trans ?_))
  rw [sectionScalar_unitObject, K.map_smul, K.map_id, K.map_smul, K.map_id,
    MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id]

end SatakeTheory.CoarseFunctor

end
