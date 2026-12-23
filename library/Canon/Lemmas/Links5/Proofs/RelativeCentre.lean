/-
The objects of a bimodule category on which the two actions agree: the two versions.
-/
import Canon.Bridge.Proofs.PrTensor.Cells
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.HorizontalValues
import Canon.Published5.RelativeCentre

/-!
# The relative centre of a centred bimodule category

The proofs use `BraidedDualizability.AdjointOne.CentralObject`: the objects of a centred bimodule
category `M` from a central algebra `C` to itself on which the two actions of `C` agree. They are
the objects of the published relative centre `Published5.RelativeCentre` of `M` over the second
braided category of `C` (`centralObjectEquiv`). The isomorphisms of the proofs have the opposite
direction `m ⊙ᵣ c ≅ c ⊙ₗ m`.
-/

universe u

open CategoryTheory MonoidalCategory Canon BraidedDualizability.AdjointOne
open Canon.Bridge.PrTensorCells

open scoped MonoidalLeftAction MonoidalRightAction

namespace Links5

variable {k : Type u} [Field k] {A B : BraidedTensorCat.{u, u, u + 1} k} {C : CentralAlgebra A B}

/-- The bimodule category of a centred bimodule. -/
local instance centredMiddle (M : CenteredBimodule C C) :
    _root_.TensorCat.BimoduleCategory C.carrier C.carrier M.carrier :=
  middleBack k M.carrier

/-- The middle associator of a centred bimodule. -/
theorem middleAssocIso_eq (M : CenteredBimodule C C) (c : C.carrier) (m : M.carrier)
    (d : C.carrier) : _root_.TensorCat.BimoduleCategory.middleAssocIso c m d =
      BimoduleCategory.middle k c m d :=
  rfl

/-- **The objects on which the two actions agree are the objects of the relative centre.** -/
def centralObjectEquiv (M : CenteredBimodule C C) : CentralObject M ≃
    Published5.RelativeCentre (B := B.carrier) (C := C.carrier) (M := M.carrier) C.central.right
      (fun b m => M.centeredRight.iso b m) where
  toFun o :=
    { obj := o.obj
      braiding := fun c => (o.swap c).symm
      naturality := fun f => by
        rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← o.swap_natural]
        simp
      tensor := fun c d => by
        rw [← cancel_epi (o.swap (c ⊗ d)).hom, ← Category.assoc, o.swap_tensor, middleAssocIso_eq]
        simp
      central := fun b => Iso.ext ((Iso.comp_hom_eq_id _).1 (o.centered_swap b)).symm }
  invFun x :=
    { obj := x.obj
      swap := fun c => (x.braiding c).symm
      swap_natural := fun f => by
        rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← x.naturality]
        simp
      swap_tensor := fun c d => by
        rw [Iso.symm_hom, Iso.inv_comp_eq, x.tensor, middleAssocIso_eq]
        simp
      swap_unit := by
        rw [Iso.symm_hom, Iso.inv_comp_eq, x.braiding_unit]
        simp
      centered_swap := fun b => by
        rw [← x.central b]
        exact Iso.hom_inv_id _ }
  left_inv _ := rfl
  right_inv _ := rfl

end Links5
