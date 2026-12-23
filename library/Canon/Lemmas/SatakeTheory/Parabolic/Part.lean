import Canon.Lemmas.SatakeTheory.Parabolic.Contraction

/-!
# The part of a function in a set of degrees

For an action of a torus on an affine group the functions are graded by the characters.  This file
contains the projection to the functions whose degrees satisfy a given condition.

## Main results

* `SatakeTheory.Parabolic.part`: the part of a function.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra

namespace SatakeTheory.Parabolic

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  (T : CharacterAction k H X)

/-- The part of a function in the degrees satisfying `p`. -/
def part (p : X → Prop) [DecidablePred p] : H →ₗ[k] H :=
  (Finsupp.lsum k fun x => if p x then LinearMap.id else 0) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap ∘ₗ T.coaction.toLinearMap

/-- The part of a homogeneous function. -/
theorem part_of_mem (p : X → Prop) [DecidablePred p] {x : X} {a : H} (ha : a ∈ T.grading x) :
    part T p a = if p x then a else 0 := by
  have h : (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap (T.coaction.toLinearMap a) =
      Finsupp.single x a := by
    rw [AlgHom.toLinearMap_apply, T.mem_grading.1 ha]
    rfl
  rw [part, LinearMap.comp_apply, LinearMap.comp_apply, h, Finsupp.lsum_single]
  split_ifs <;> rfl

/-- To prove an additive statement on functions it is enough to check the homogeneous ones. -/
theorem induction_grading {p : H → Prop} (h0 : p 0) (hadd : ∀ a b, p a → p b → p (a + b))
    (h : ∀ x, ∀ a ∈ T.grading x, p a) (a : H) : p a := by
  rw [← T.sum_coaction a]
  exact Finset.sum_induction _ p hadd h0 fun x _ => h x _ (T.coeff_coaction_mem a x)

end SatakeTheory.Parabolic
