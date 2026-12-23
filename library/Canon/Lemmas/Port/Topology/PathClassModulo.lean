import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Topology.UnitInterval

/-!
# Classes of paths in the fundamental group

With a path chosen from the base point to every point, a path gives an element of the fundamental
group at the base point: go to its start, along it and back from its end. With concatenation as
product, that is in the opposite of Mathlib's fundamental group, this is multiplicative. A set is
killed by a subgroup when the loops in it give elements of the subgroup.
-/

noncomputable section

open scoped unitInterval

namespace Port

open Path.Homotopic.Quotient (mk trans_assoc symm_trans refl_trans)

variable {X : Type*} [TopologicalSpace X] {x₀ : X} (p : ∀ a, Path x₀ a) {a b c : X}

/-- The element of the fundamental group of a path, given paths from the base point. -/
def basedClass (α : Path a b) : (FundamentalGroup X x₀)ᵐᵒᵖ :=
  MulOpposite.op (FundamentalGroup.fromPath (mk (((p a).trans α).trans (p b).symm)))

/-- The element depends on the homotopy class of the path only. -/
theorem basedClass_congr {α β : Path a b} (h : α.Homotopic β) :
    basedClass p α = basedClass p β := by
  have : mk α = mk β := Path.Homotopic.Quotient.eq.2 h
  simp only [basedClass, Path.Homotopic.Quotient.mk_trans, this]

/-- Concatenation becomes the product. -/
theorem basedClass_trans (α : Path a b) (β : Path b c) :
    basedClass p (α.trans β) = basedClass p α * basedClass p β := by
  rw [basedClass, basedClass, basedClass, ← MulOpposite.op_mul, FundamentalGroup.mul_def]
  refine congrArg MulOpposite.op ?_
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, trans_assoc]
  rw [← trans_assoc (Path.Homotopic.Quotient.symm (mk (p b))), symm_trans,
    refl_trans]

/-- The constant path gives the unit. -/
@[simp]
theorem basedClass_refl (a : X) : basedClass p (Path.refl a) = 1 := by
  refine mul_eq_left.1 (?_ : basedClass p (Path.refl a) * _ = basedClass p (Path.refl a))
  rw [← basedClass_trans]
  exact basedClass_congr p (Path.Homotopic.trans_refl _)

/-- The reverse path gives the inverse. -/
theorem basedClass_symm (α : Path a b) : basedClass p α.symm = (basedClass p α)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← basedClass_trans, basedClass_congr p (Path.Homotopic.trans_symm α), basedClass_refl]

/-- Renaming the ends does nothing. -/
theorem basedClass_cast (α : Path a b) {a' b' : X} (ha : a' = a) (hb : b' = b) :
    basedClass p (α.cast ha hb) = basedClass p α := by
  subst ha hb
  rfl

/-- A loop at the base point gives a conjugate of its own class. -/
theorem basedClass_loop (α : Path x₀ x₀) :
    basedClass p α = MulOpposite.op (FundamentalGroup.fromPath (mk (p x₀))) *
      MulOpposite.op (FundamentalGroup.fromPath (mk α)) *
      (MulOpposite.op (FundamentalGroup.fromPath (mk (p x₀))))⁻¹ := by
  simp only [basedClass, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rfl

end Port
