import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

/-!
# Open subsites

Let a full subcategory of a site contain with an object all objects that map to it. Then its
inclusion is continuous and cocontinuous for the restricted topology. If the site is essentially
small, then presheaves of modules have Kan extensions along the inclusion.

## Main results

* `WebsterWilliamson.isContinuous_ι`
-/

open CategoryTheory Limits

namespace WebsterWilliamson

section

variable {C : Type*} [Category* C] {U : ObjectProperty C}

/-- Every covering of an object of an open subsite lies in the subsite. -/
theorem locallyCoverDense_ι (hU : ∀ ⦃X Y : C⦄, (X ⟶ Y) → U Y → U X) (J : GrothendieckTopology C) :
    U.ι.LocallyCoverDense J where
  functorPushforward_functorPullback_mem X T :=
    J.superset_covering (fun Y f hf ↦ ⟨⟨Y, hU f X.2⟩, U.homMk f, 𝟙 Y, hf, (Category.id_comp f).symm⟩)
      T.2

/-- The inclusion of an open subsite is continuous. -/
theorem isContinuous_ι (hU : ∀ ⦃X Y : C⦄, (X ⟶ Y) → U Y → U X) (J : GrothendieckTopology C) :
    U.ι.IsContinuous (U.ι.restrictedTopology J) J :=
  have := locallyCoverDense_ι hU J
  Functor.isContinuous_of_coverPreserving
    (compatiblePreservingOfDownwardsClosed J U.ι fun {c _} f ↦ ⟨⟨_, hU f c.2⟩, Iso.refl _⟩)
    (U.ι.coverPreserving_restrictedTopology J)

end

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] (U : ObjectProperty C)
  {R : Type} [Ring R]

instance : EssentiallySmall.{0} U.FullSubcategory := essentiallySmall_of_fully_faithful U.ι

instance (G : U.FullSubcategoryᵒᵖ ⥤ ModuleCat.{0} R) :
    U.ι.op.HasPointwiseRightKanExtension G := fun X ↦
  have : HasLimitsOfShape (StructuredArrow X U.ι.op) (ModuleCat.{0} R) :=
    hasLimitsOfShape_of_essentiallySmall.{0, 0} _ _
  inferInstance

instance (G : U.FullSubcategoryᵒᵖ ⥤ ModuleCat.{0} R) :
    U.ι.op.HasPointwiseLeftKanExtension G := fun X ↦
  have : HasColimitsOfShape (CostructuredArrow U.ι.op X) (ModuleCat.{0} R) :=
    hasColimitsOfShape_of_essentiallySmall.{0, 0} _ _
  inferInstance

end WebsterWilliamson
