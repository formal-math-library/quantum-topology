import Canon.Lemmas.AlgebraicTopology.MasseyTransport
import Canon.Published3.Massey.DefiningSystem

/-!
# Defining systems of Massey products

The proofs use defining systems of integral cochains of degree one.  The sums of cup products, the
equations of the systems and the matrices of the paths are the official ones for the integers.

## Main results

* `cupSum_eq`, `isSystem_iff`, `matrix_eq`.
-/

open AlgebraicTopology Simplicial

namespace Published3.Links.Massey

universe u

variable {X : Type u} [TopologicalSpace X] (a : ℕ → ℕ → singularCochain X ℤ 1)

/-- **The sums of cup products** agree. -/
theorem cupSum_eq : AlgebraicTopology.Massey.cupSum a = Published3.Massey.cupSum a :=
  rfl

/-- **The equations of a defining system** agree. -/
theorem isSystem_iff (n d : ℕ) :
    AlgebraicTopology.Massey.IsSystem n d a ↔ Published3.Massey.IsDefiningSystem n d a := by
  refine forall₄_congr fun i j _ _ => ?_
  rw [tsub_le_iff_left]
  rfl

/-- **The matrices of the paths** agree. -/
theorem matrix_eq (n : ℕ) :
    AlgebraicTopology.Massey.matrix n a = Published3.Massey.pathMatrix n a :=
  rfl

end Published3.Links.Massey
