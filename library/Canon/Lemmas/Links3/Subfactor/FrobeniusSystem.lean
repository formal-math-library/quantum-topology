import Canon.Published2.FrobeniusExtension.System
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Lemmas on Frobenius systems

The element `∑ i, x i ⊗ y i` of `A ⊗_S A` that a Frobenius system `(E, x, y)` of a ring extension
`A/S` gives is central, and it depends on the map `E` alone.
`Published2.FrobeniusSystem.sum_mul_left_eq` says this for the values of a biadditive map that is
balanced over `S`. For the inclusion of a subalgebra the laws of a Frobenius system are written with
its elements.
-/

namespace Published2.FrobeniusSystem

variable {k S A : Type*} [CommRing k] [Ring S] [Ring A] [Algebra k S] [Algebra k A]

/-- The element `∑ i, x i ⊗ y i` of `A ⊗_S A` is central and depends on `E` alone: here for the
values of a biadditive map `g` that is balanced over `S`. -/
theorem sum_mul_left_eq {f : S →ₐ[k] A} (F F' : FrobeniusSystem f) (h : F.E = F'.E) {P : Type*}
    [AddCommMonoid P] (g : A →+ A →+ P)
    (hg : ∀ (a : A) (s : S) (b : A), g (a * f s) b = g a (f s * b)) (a : A) :
    ∑ i, g (a * F.x i) (F.y i) = ∑ j, g (F'.x j) (F'.y j * a) :=
  calc ∑ i, g (a * F.x i) (F.y i) =
      ∑ i, ∑ j, g (F'.x j) (f (F.E (F'.y j * (a * F.x i))) * F.y i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← F'.sum_mul_map (a * F.x i), map_sum, AddMonoidHom.finsetSum_apply]
        exact Finset.sum_congr rfl fun j _ => h ▸ hg _ _ _
    _ = ∑ j, g (F'.x j) (F'.y j * a) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_rhs => rw [← F.sum_map_mul (F'.y j * a), map_sum]
        simp only [mul_assoc]

section Subalgebra

variable {N : Subalgebra k A} (F : FrobeniusSystem N.val)

/-- The map `E` is linear over a subalgebra on the left. -/
theorem map_coe_mul (n : N) (a : A) : F.E (n * a) = n * F.E a := by
  simpa using F.map_mul_mul n a 1

/-- The map `E` is linear over a subalgebra on the right. -/
theorem map_mul_coe (a : A) (n : N) : F.E (a * n) = F.E a * n := by
  simpa using F.map_mul_mul 1 a n

/-- The first expansion in the dual bases over a subalgebra. -/
theorem sum_mul_coe (a : A) : ∑ i, F.x i * (F.E (F.y i * a) : A) = a :=
  F.sum_mul_map a

/-- The second expansion in the dual bases over a subalgebra. -/
theorem sum_coe_mul (a : A) : ∑ i, (F.E (a * F.x i) : A) * F.y i = a :=
  F.sum_map_mul a

end Subalgebra

end Published2.FrobeniusSystem
