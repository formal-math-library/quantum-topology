import Canon.TensorCat.Ribbon
import Canon.Lemmas.TensorCat.PivotalTwistBalanced

/-!
# The mirror of a ribbon structure

A braided monoidal category has a second braiding, the reverse one, `c'_{X,Y} = (c_{Y,X})⁻¹`
(Mathlib's `CategoryTheory.reverseBraiding`).  The inverse of a twist for the braiding `c` is a
twist for `c'` (`TensorCat.IsTwist.symm_reverseBraiding`, in
`Canon.Lemmas.TensorCat.PivotalTwistBalanced`), and the inverse of a ribbon structure for `c` is
a ribbon structure for `c'`.

## Main statements

* `TensorCat.IsRibbon.symm_reverseBraiding`: the inverse of a ribbon structure is a ribbon
  structure for the reverse braiding.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The inverse of a ribbon structure is a ribbon structure for the reverse braiding. -/
theorem IsRibbon.symm_reverseBraiding [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsRibbon θ) : @IsRibbon C _ _ (reverseBraiding C) _ θ.symm := by
  refine ⟨h.1.symm_reverseBraiding, fun X => ?_⟩
  change rightAdjointMate (θ.inv.app X) = θ.inv.app Xᘁ
  have h2 : rightAdjointMate (θ.hom.app X) = θ.hom.app Xᘁ := h.2 X
  rw [← cancel_epi (θ.hom.app Xᘁ), Iso.hom_inv_id_app, ← h2, ← comp_rightAdjointMate,
    Iso.inv_hom_id_app]
  exact rightAdjointMate_id

end TensorCat
