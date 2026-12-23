import Canon.CategoryTheory.Monoidal.Graphical.Pivotal.Widening.Agreement
import Canon.CategoryTheory.Monoidal.Spherical.Basic
import Canon.Lemmas.SharedLemmasB.Proofs.PivotalFunctors

/-!
# Traces over left and over right duals

A pivotal category with left and right duals has a left and a right trace over its right duals,
`CategoryTheory.PivotalCategoryB.leftTrace` and `CategoryTheory.PivotalCategoryB.rightTrace`, and
over its left duals, `CategoryTheory.PivotalCategory.leftTrace` and
`CategoryTheory.PivotalCategory.rightTrace`. For corresponding pivotal structures the traces are the
same, and so are the dimensions.

## Main results

* `SharedLemmasB.PivotalLoops.leftTrace_eq`, `SharedLemmasB.PivotalLoops.rightTrace_eq`: the traces.
* `SharedLemmasB.PivotalLoops.leftDim_eq`, `SharedLemmasB.PivotalLoops.rightDim_eq`: the dimensions.
* `SharedLemmasB.PivotalLoops.isSpherical_iff`: the category is spherical over its left duals exactly
  when it is spherical over its right duals.
-/

universe v u

open CategoryTheory MonoidalCategory PivotalCategory

namespace SharedLemmasB.PivotalLoops

open PivotalFunctors

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]

/-- The left trace over the left duals is the left trace over the right duals. -/
theorem leftTrace_eq {A : C} (f : A ⟶ A) :
    letI := (structureOf C).toPivotalCategory
    PivotalCategory.leftTrace f = PivotalCategoryB.leftTrace f := by
  let φ := structureOf C
  let _ := φ.toPivotalCategory
  have h : (ᘁA : C) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA) : C) (ᘁA : C) =
      (φ.leftRightDualIso A).hom ▷ A ≫ ε_ A (Aᘁ : C) := φ.whisker_pivotLeft_ev A
  have h' : η_ (ᘁA : C) A ≫ (φ.leftRightDualIso A).hom ▷ A =
      η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ≫ (Aᘁ : C) ◁ (PivotalCategoryB.pivotalIso A).inv :=
    PivotalAgreement.leftDualIso_hom_coevaluation _ _
  rw [PivotalCategory.leftTrace, PivotalCategoryB.leftTrace, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, h, whisker_exchange_assoc, reassoc_of% h', MonoidalCategory.whiskerLeft_comp,
    Category.assoc]

/-- The right trace over the left duals is the right trace over the right duals. -/
theorem rightTrace_eq {A : C} (f : A ⟶ A) :
    letI := (structureOf C).toPivotalCategory
    PivotalCategory.rightTrace f = PivotalCategoryB.rightTrace f := by
  let φ := structureOf C
  let _ := φ.toPivotalCategory
  have h : A ◁ (φ.leftRightDualIso A).hom ≫ (PivotalCategoryB.pivotalIso A).hom ▷ (Aᘁ : C) ≫
      ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) = ε_ (ᘁA : C) A := φ.whisker_leftRightDualIso_ev A
  have h' : η_ (ᘁ(ᘁA) : C) (ᘁA : C) ≫ (pivot A).inv ▷ (ᘁA : C) =
      η_ A (Aᘁ : C) ≫ A ◁ (φ.leftRightDualIso A).inv :=
    PivotalAgreement.leftDualIso_hom_coevaluation _ _
  rw [PivotalCategory.rightTrace, PivotalCategoryB.rightTrace, comp_whiskerRight, Category.assoc,
    reassoc_of% h', ← h, ← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, comp_whiskerRight,
    Category.assoc]

/-- The left dimension over the left duals is the dimension over the right duals. -/
theorem leftDim_eq (A : C) :
    letI := (structureOf C).toPivotalCategory
    PivotalCategory.leftDim A = PivotalCategoryB.dim A :=
  leftTrace_eq (𝟙 A)

/-- In a spherical category the right dimension over the left duals is the dimension over the right
duals. -/
theorem rightDim_eq [CategoryTheory.IsSpherical C] (A : C) :
    letI := (structureOf C).toPivotalCategory
    PivotalCategory.rightDim A = PivotalCategoryB.dim A :=
  (rightTrace_eq (𝟙 A)).trans (IsSpherical.leftTrace_eq_rightTrace (𝟙 A)).symm

variable (C) in
/-- A category is spherical over its left duals exactly when it is spherical over its right
duals. -/
theorem isSpherical_iff :
    (letI := (structureOf C).toPivotalCategory
    PivotalCategory.IsSpherical C) ↔ CategoryTheory.IsSpherical C := by
  let _ := (structureOf C).toPivotalCategory
  refine ⟨fun h => ⟨fun f => ?_⟩, fun h => ⟨fun f => ?_⟩⟩
  · exact (leftTrace_eq f).symm.trans ((h.leftTrace_eq_rightTrace f).trans (rightTrace_eq f))
  · exact (leftTrace_eq f).trans ((h.leftTrace_eq_rightTrace f).trans (rightTrace_eq f).symm)

end SharedLemmasB.PivotalLoops
