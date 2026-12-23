import Canon.Other.Proofs.Category.DualClosed.Rigid
import Canon.Other.Proofs.Category.Pivotal

/-!
# Pivotal structures on full subcategories closed under duals

The full subcategory of a class closed under tensor products and duals inherits the pivotal
structures of the ambient category, and it is spherical when the ambient category is.
-/

open CategoryTheory MonoidalCategory ExactPairing ObjectProperty

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace DualClosed

variable (P : ObjectProperty C) [P.IsMonoidal] [IsClosedUnderRightDuals P]

variable [PivotalCategory C]

/-- The subcategory inherits the pivotal structure of the ambient category.


-/
@[implicit_reducible]
def pivotalCategory :
    letI := rightRigidCategory P
    PivotalCategory P.FullSubcategory :=
  letI := rightRigidCategory P
  { pivotalIso := fun X => P.isoMk (PivotalCategory.pivotalIso X.obj)
    pivotalIso_naturality := fun f => hom_ext _ (PivotalCategory.pivotalIso_naturality f.hom)
    pivotalIso_tensor := fun X Y => hom_ext _ (PivotalCategory.pivotalIso_tensor X.obj Y.obj) }

/-- The trace of the subcategory is the trace of the ambient category. -/
theorem catTrace_hom {X : P.FullSubcategory} (f : X ⟶ X) :
    letI := rightRigidCategory P
    letI := pivotalCategory P
    (catTrace f).hom = catTrace f.hom :=
  rfl

/-- The subcategory of a spherical category is spherical. -/
theorem isSpherical [IsSpherical C] :
    letI := rightRigidCategory P
    letI := pivotalCategory P
    IsSpherical P.FullSubcategory := by
  let := rightRigidCategory P
  let := pivotalCategory P
  exact ⟨fun f => hom_ext _ (IsSpherical.trace_eq f.hom)⟩

end DualClosed

end Canon
