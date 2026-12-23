import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RightAnodyne

/-!
# The horns that generate the right anodyne maps

The generating class of the right anodyne maps is made of the inclusions of Mathlib's horns whose
missing face has positive index.
-/

open CategoryTheory

universe u

namespace Published3.Links.RightHorns

/-- A map is in the generating class exactly when it is the inclusion of a horn of positive
index. -/
theorem rightHornInclusions_iff {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.rightHornInclusions_o f ↔
      ∃ (n : ℕ) (i : Fin (n + 2)), 0 < i ∧ Arrow.mk f = Arrow.mk (SSet.horn (n + 1) i).ι := by
  simp only [SSet.rightHornInclusions_o, MorphismProperty.iSup_iff, MorphismProperty.ofHoms_iff,
    Subtype.exists, exists_prop]

end Published3.Links.RightHorns
