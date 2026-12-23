/-
Stacks of tangles without arcs: existence, and the number of their circles.
-/
import Canon.Lemmas.TangleSkeleton.StackLinking

/-!
# Stacks of tangles without arcs

Two tangles without arcs and of one width can always be stacked: the circles of the upper one,
raised by the height of the lower one, and the circles of the lower one form a link in the box
whose height is the sum of the two heights. The number of circles of a stack is the sum of the
numbers of circles of the two tangles.

## Main definitions

* `Tangle.stack`: the stack of two tangles without arcs.

## Main statements

* `TangleSkeleton.eq_ofCircles`: a skeleton without arcs and without end points is the skeleton
  of its circles.
* `Tangle.isStack_stack`: the stack of two tangles without arcs is a stack of them.
* `Tangle.IsStack.circles_eq`: the number of circles of a stack of tangles without arcs.
-/

open Set Function Real
open scoped ContDiff Manifold

/-- A skeleton without arcs and without end points is the skeleton of its circles. -/
theorem TangleSkeleton.eq_ofCircles (X : TangleSkeleton) (ha : X.arcs = 0) (ht : X.top = 0)
    (hb : X.bottom = 0) : X = TangleSkeleton.ofCircles X.circles := by
  obtain ⟨c, a, t, b, e⟩ := X
  subst ha ht hb
  exact congrArg (TangleSkeleton.mk c 0 0 0) (Equiv.ext fun x => x.1.elim0)

namespace Tangle

variable {X₁ X₂ X : TangleSkeleton}

/-- The stack of two tangles without arcs and of one width: the tangle of the link of their
stack, in the box whose height is the sum of the two heights. -/
noncomputable def stack (T₁ : Tangle X₁) (T₂ : Tangle X₂) (h : T₁.width = T₂.width) :
    Tangle (TangleSkeleton.ofCircles (X₁.circles + X₂.circles)) :=
  ofLink T₂.width (T₁.height + T₂.height) T₂.width_pos (add_pos T₁.height_pos T₂.height_pos)
    (stackLink T₁ T₂) (stackLink_mem h rfl)

/-- The stack of two tangles without arcs is a stack of them. -/
theorem isStack_stack (T₁ : Tangle X₁) (T₂ : Tangle X₂) (h : T₁.width = T₂.width)
    (a₁ : X₁.arcs = 0) (a₂ : X₂.arcs = 0) : T₁.IsStack T₂ (stack T₁ T₂ h) :=
  ⟨h, rfl, rfl, (orientedImage_ofLink _ _ _ _ _ _).trans
    (iUnion_range_unitTangent_stackLink T₁ T₂ a₁ a₂)⟩

/-- **The number of circles of a stack** of tangles without arcs is the sum of the numbers of
circles of the two tangles. -/
theorem IsStack.circles_eq {T₁ : Tangle X₁} {T₂ : Tangle X₂} {T : Tangle X}
    (hst : T₁.IsStack T₂ T) (a₁ : X₁.arcs = 0) (a₂ : X₂.arcs = 0) (a : X.arcs = 0) :
    X.circles = X₁.circles + X₂.circles := by
  obtain ⟨hw₁, hw₂, -, himg⟩ := hst
  obtain ⟨σ, -⟩ := exists_reparam_of_orientedImage_eq a rfl
    (himg.trans (isStack_stack T₁ T₂ (hw₁.trans hw₂.symm) a₁ a₂).2.2.2.symm)
  exact Fin.equiv_iff_eq.1 ⟨σ⟩

end Tangle
