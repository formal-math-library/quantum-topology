/-
The dual of an exact left module category is an exact right module category.
-/
import Canon.Lemmas.TensorCat.Dual.DualOp
import Canon.Lemmas.TensorCat.Dual.ProjectiveActionInjective

/-!
# Projective objects act on the dual of an exact module category by projective objects

Let `M` be a finite bimodule category from `A` to `B` on which the projective objects of `A`
act by projective objects. On its dual `M.dualOp`, the opposite category with
`op m ⊙ᵣ a = op (ᘁa ⊙ₗ m)`, the projective objects of `A` act, from the right, by projective
objects: the left dual of a projective object is projective, and it acts on `M` by an
injective object (`TensorCat.projective_dualOpRightAction_actionObj`).

* `TensorCat.FinBimodCat.projective_dualOp_actionObj`
-/

namespace TensorCat.FinBimodCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe v u

variable {k : Type v} [Field k] {A B : FinTensorCat.{v, v, u} k}

attribute [local instance] FinTensorCat.rigidCategory

/-- **The dual of an exact left module category is an exact right module category.** If the
projective objects of `A` act on the finite bimodule category `M`, from `A` to `B`, by
projective objects, then they act on the dual `M.dualOp`, from the right, by projective
objects. -/
theorem projective_dualOp_actionObj (M : FinBimodCat k A B)
    (hM : ∀ (P : A.carrier) (m : M.carrier), Projective P → Projective (P ⊙ₗ m))
    (n : M.dualOp.carrier) (P : A.carrier) (hP : Projective P) : Projective (n ⊙ᵣ P) := by
  let _ := IsLocallyFinite.toAbelian k M.carrier
  exact TensorCat.projective_dualOpRightAction_actionObj
    (fun a => (M.leftAction_bilinear.1 a).1) hM n P hP

end TensorCat.FinBimodCat
