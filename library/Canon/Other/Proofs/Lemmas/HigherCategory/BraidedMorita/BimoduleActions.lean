import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.HigherCategory.BraidedMorita.TensorCategory

/-!
# Cocontinuity of the actions on a bimodule

The two actions on a bimodule over tensor categories are cocontinuous linear in each variable.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u

variable {k : Type w} [CommRing k] {C D : TensorCat.{w, v, u} k} (M : TensorCatBimodule C D)

/-- Acting by an object of the left tensor category is cocontinuous linear. -/
theorem TensorCatBimodule.isCocontinuousLinear_left (c : C.carrier) :
    IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M.carrier c) :=
  have h := BimoduleCategory.left_actionLeft (k := k) (D := D.carrier) (M := M.carrier) c
  ⟨h.additive, h.linear, M.preservesColimits_left c⟩

/-- Acting on a fixed object from the left is cocontinuous linear. -/
theorem TensorCatBimodule.isCocontinuousLinear_left' (m : M.carrier) :
    IsCocontinuousLinear k (MonoidalLeftAction.actionRight C.carrier m) :=
  have h := BimoduleCategory.left_actionRight (k := k) (C := C.carrier) (D := D.carrier) m
  ⟨h.additive, h.linear, M.preservesColimits_left' m⟩

/-- Acting by an object of the right tensor category is cocontinuous linear. -/
theorem TensorCatBimodule.isCocontinuousLinear_right (d : D.carrier) :
    IsCocontinuousLinear k (MonoidalRightAction.actionRight M.carrier d) :=
  have h := BimoduleCategory.right_actionRight (k := k) (C := C.carrier) (M := M.carrier) d
  ⟨h.additive, h.linear, M.preservesColimits_right d⟩

/-- Acting on a fixed object from the right is cocontinuous linear. -/
theorem TensorCatBimodule.isCocontinuousLinear_right' (m : M.carrier) :
    IsCocontinuousLinear k (MonoidalRightAction.actionLeft D.carrier m) :=
  have h := BimoduleCategory.right_actionLeft (k := k) (C := C.carrier) (D := D.carrier) m
  ⟨h.additive, h.linear, M.preservesColimits_right' m⟩

end Canon
