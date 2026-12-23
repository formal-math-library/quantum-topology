import Canon.TensorCat.DrinfeldCenter
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.GroupTheory.Subgroup.Center

/-!
# The Drinfeld centre of a group

A group is a monoidal category with only identities.  The objects of its Drinfeld centre are the
elements of the centre of the group.
-/

open CategoryTheory MonoidalCategory TensorCat

universe u

namespace Supplements

/-- The objects of the Drinfeld centre of a group, as a discrete monoidal category, are the
elements of the centre of the group. -/
def drinfeldCenterDiscrete (G : Type u) [Group G] :
    DrinfeldCenter (Discrete G) ≃ Subgroup.center G where
  toFun X := ⟨X.1.as, Subgroup.mem_center_iff.2 fun g =>
    (Discrete.eq_of_hom (X.2.β (Discrete.mk g)).hom).symm⟩
  invFun c := ⟨⟨c.1⟩,
    { β := fun U => Discrete.eqToIso (Subgroup.mem_center_iff.1 c.2 U.as).symm
      monoidal := fun _ _ => Subsingleton.elim _ _
      naturality := fun _ => Subsingleton.elim _ _ }⟩
  left_inv X := by
    obtain ⟨⟨x⟩, b⟩ := X
    refine congrArg (Sigma.mk _) ?_
    obtain ⟨β, _, _⟩ := b
    congr 1
    funext U
    exact Iso.ext (Subsingleton.elim _ _)
  right_inv _ := rfl

end Supplements
