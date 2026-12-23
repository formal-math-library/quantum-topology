/-
Sets of objects that split a linear category.
-/
import Canon.TensorCat.SemisimpleSpherical

/-!
# Sets of objects that split a linear category

A set `J` of objects of a linear category over a field `k` splits the category when its members
are non-zero and pairwise non-isomorphic and composition is a bijection from the direct sum over
`a ∈ J` of the spaces `(X ⟶ a) ⊗ (a ⟶ Y)` onto `X ⟶ Y`. Here these conditions are written out
with Mathlib's direct sum, whatever the decision procedure for the equality of indices that
the direct sum is formed with, and are compared with `CategoryTheory.IsSplittingFamily`.

* `toModule_lift_comp_eq_compositionSum`: the sum of the composition maps is the map
  `CategoryTheory.compositionSum`.
* `isSplittingFamily_coe_iff`: the three conditions on a set are the property
  `CategoryTheory.IsSplittingFamily` of the family of its members.
-/

universe w v u

namespace CategoryTheory

open scoped TensorProduct

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The linear map from the direct sum over `j` of the spaces `(X ⟶ S j) ⊗ (S j ⟶ Y)` to
`X ⟶ Y` that composes the two factors of each summand is the map `compositionSum`, whatever
the decision procedure for the equality of indices. -/
theorem toModule_lift_comp_eq_compositionSum {J : Type*} {_ : DecidableEq J} (S : J → C)
    (X Y : C) :
    (DirectSum.toModule k J (X ⟶ Y) fun j => TensorProduct.lift (Linear.comp X (S j) Y)) =
      compositionSum k S X Y := by
  unfold compositionSum
  congr!

/-- A set `J` of objects is a splitting family exactly when its members have non-zero
endomorphism rings, no two distinct members are isomorphic, and for all objects `X` and `Y`
the sum of the composition maps is a bijection from the direct sum over `a ∈ J` of the spaces
`(X ⟶ a) ⊗ (a ⟶ Y)` onto `X ⟶ Y`. -/
theorem isSplittingFamily_coe_iff (J : Set C) {_ : DecidableEq J} :
    IsSplittingFamily k (fun a : J => (a : C)) ↔
      (∀ a : J, Nontrivial (End (a : C))) ∧
        (∀ a b : J, Nonempty ((a : C) ≅ (b : C)) → a = b) ∧
        ∀ X Y : C, Function.Bijective (DirectSum.toModule k J (X ⟶ Y) fun a =>
          TensorProduct.lift (Linear.comp X (a : C) Y)) := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun X => forall_congr' fun Y => ?_))
  rw [toModule_lift_comp_eq_compositionSum]

end CategoryTheory
