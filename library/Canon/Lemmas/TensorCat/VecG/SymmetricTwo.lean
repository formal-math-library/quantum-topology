import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.TensorCat.VecG.Semion

/-!
# Small symmetric examples of graded vector spaces

* `TensorCat.VecG.pointCocycle`: the abelian 3-cocycle on the group with one element.
* `TensorCat.VecG.symmetricCocycle`: the trivial abelian 3-cocycle on the group with two
  elements, whose category is that of the representations of that group.
* `TensorCat.VecG.fermionSignChar`: the character that is `-1` on the generator; it changes the
  twist
  of super vector spaces to the identity.
-/

namespace TensorCat

namespace VecG

open groupCohomology groupCohomology.mulAbelianCocycles₃

/-- The trivial abelian 3-cocycle on a group with one element. -/
noncomputable def pointCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 1)) ℂˣ :=
  cyclic 1 (one_pow _) (one_pow _)

/-- The values of the braiding of `pointCocycle` are `1`. -/
theorem pointCocycle_apply (a b : Multiplicative (ZMod 1)) : pointCocycle.1.2 a b = 1 :=
  one_pow _

/-- The trivial abelian 3-cocycle on the group with two elements. -/
noncomputable def symmetricCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ :=
  cyclic 1 (one_pow _) (one_pow _)

/-- The values of the braiding of `symmetricCocycle` are `1`. -/
theorem symmetricCocycle_apply (a b : Multiplicative (ZMod 2)) :
    symmetricCocycle.1.2 a b = 1 :=
  one_pow _

/-- The character of the group with two elements that is `-1` on the generator: the braiding
scalar of the fermion with itself. -/
noncomputable def fermionSignChar : Multiplicative (ZMod 2) →* ℂˣ where
  toFun a := fermion.1.2 a a
  map_one' := by rw [fermion_braid, if_neg (fun h => one_ne_genTwo h.1)]
  map_mul' a b := by
    simp only [fermion_braid, and_self]
    rcases eq_one_or_eq_genTwo a with rfl | rfl <;>
      rcases eq_one_or_eq_genTwo b with rfl | rfl <;>
      simp [genTwo_mul_genTwo, one_ne_genTwo]

/-- The value of the sign character on an element is the braiding of the fermion on its pair. -/
theorem fermionSignChar_apply (a : Multiplicative (ZMod 2)) :
    fermionSignChar a = fermion.1.2 a a :=
  rfl

end VecG

end TensorCat
