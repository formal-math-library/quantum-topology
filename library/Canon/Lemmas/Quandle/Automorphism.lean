/-
The automorphisms of a quandle as a group of permutations.
-/
import Canon.Lemmas.Quandle.FlipProduct
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.Group.Action.End

/-!
# Automorphisms of a quandle

The permutations of a quandle that respect its operation form a subgroup, which contains the
actions of the elements and so the products of flips.

## Main definitions

* `Quandle.automorphisms`: the subgroup.
-/

open Quandles

namespace Quandle

variable (X : Type*) [Quandle X]

/-- The permutations that respect the operation. -/
def automorphisms : Subgroup (Equiv.Perm X) where
  carrier := {g | ∀ x y, g (x ◃ y) = g x ◃ g y}
  one_mem' _ _ := rfl
  mul_mem' {g g'} hg hg' x y := by
    show g (g' (x ◃ y)) = _
    rw [hg', hg]
    rfl
  inv_mem' {g} hg x y := by
    apply g.injective
    rw [hg]
    simp

variable {X}

/-- The product of flips through stacked sheets is an automorphism. -/
theorem flipProduct_mem_automorphisms {ι : Type*} (l : List ι) (s : ι → Bool) (c : ι → X) :
    flipProduct l s c ∈ automorphisms X := fun x y => by
  have h := congrArg (fun g : Equiv.Perm X => g (flipProduct l s c y))
    (act'_flipProduct l s c x)
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at h
  exact h.symm

/-- An automorphism respects the operation. -/
theorem automorphisms.smul_act (g : automorphisms X) (x y : X) :
    g • (x ◃ y) = (g • x) ◃ (g • y) :=
  g.2 x y

end Quandle
