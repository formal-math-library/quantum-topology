import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraCoherence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.UnitLaw.Left
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.UnitLaw.Right

/-!
# The unit laws give unitors

The composites of a central algebra with identities given by the unit laws are a left and a right
unitor.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon.CentralAlgebraComposition

universe w v u

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k} (C : CentralAlgebra A B)

/-- The composite of the identity with an algebra is that algebra in the canonical way. -/
theorem isLeftUnitor_leftUnit : (leftUnit C).IsLeftUnitor := by
  refine ⟨C.leftUnitRestrict, C.leftUnitRestrict_isMonoidal, fun a ↦ ?_, fun b ↦ ?_⟩
  · change ((ρ_ (C.central.left.obj a).1).hom ≫ 𝟙 _ ≫
        C.leftUnitRestrict.inv.app (C.central.left.obj a).1) ≫
      C.leftUnitRestrict.hom.app (C.central.left.obj a).1 = (ρ_ (C.central.left.obj a).1).hom
    erw [Category.id_comp, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  · change (𝟙 _ ≫ C.leftUnitRestrict.inv.app (C.central.right.obj b).1) ≫
      C.leftUnitRestrict.hom.app (C.central.right.obj b).1 = 𝟙 _
    erw [Category.id_comp, Iso.inv_hom_id_app]

/-- The composite of an algebra with the identity is that algebra in the canonical way. -/
theorem isRightUnitor_rightUnit : (rightUnit C).IsRightUnitor := by
  refine ⟨C.rightUnitRestrict, C.rightUnitRestrict_isMonoidal, fun b ↦ ?_, fun a ↦ ?_⟩
  · change C.rightUnitRestrict.hom.app (C.central.right.obj b).1 ≫ 𝟙 _ ≫
        (λ_ (C.central.right.obj b).1).inv =
      C.rightUnitRestrict.hom.app (C.central.right.obj b).1 ≫ (λ_ (C.central.right.obj b).1).inv
    erw [Category.id_comp]
  · change (𝟙 _ ≫ C.rightUnitRestrict.inv.app (C.central.left.obj a).1) ≫
      C.rightUnitRestrict.hom.app (C.central.left.obj a).1 = 𝟙 _
    erw [Category.id_comp, Iso.inv_hom_id_app]

end Canon.CentralAlgebraComposition
