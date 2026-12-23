/-
The differentials of monopole Floer homology modulo two.
-/
import Canon.MonopoleFloer.FloerComplex
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Matrix.Block

/-!
# The differentials of monopole Floer homology modulo two

The matrices of the “to” and “from” differentials are defined with the signs of the integral
theory.  In characteristic two they are the matrices of Kronheimer, Mrowka, Ozsváth and Szabó, given
by their four blocks.

## Main results

* `MonopoleFloer.checkMatrix_eq_fromBlocks`: the “to” differential.
* `MonopoleFloer.hatMatrix_eq_fromBlocks`: the “from” differential.
-/

namespace MonopoleFloer

variable {R : Type*} [CommRing R] [CharP R 2] {A : Type*} {O S U : Set A}

/-- The “to” differential in characteristic two is `[∂oo, ∂uo ∂̄su; ∂os, ∂̄ss + ∂us ∂̄su]`, read with
rows for the generators where trajectories start. -/
theorem checkMatrix_eq_fromBlocks [Fintype U] (h : Disjoint O S) (n nb : A → A → R) :
    (Matrix.of (checkMatrix O S U n nb)).submatrix
        (Sum.elim (Set.inclusion Set.subset_union_left) (Set.inclusion Set.subset_union_right))
        (Sum.elim (Set.inclusion Set.subset_union_left) (Set.inclusion Set.subset_union_right)) =
      Matrix.fromBlocks (Matrix.of fun x y : O => n x y) (Matrix.of fun (x : O) (y : S) => n x y)
        ((Matrix.of fun (x : S) (c : U) => nb x c) * Matrix.of fun (c : U) (y : O) => n c y)
        ((Matrix.of fun x y : S => nb x y) +
          (Matrix.of fun (x : S) (c : U) => nb x c) * Matrix.of fun (c : U) (y : S) => n c y) := by
  have hS : ∀ x : S, (x : A) ∉ O := fun x hx => Set.disjoint_left.1 h hx x.2
  have hO : ∀ x : O, (x : A) ∉ S := fun x hx => Set.disjoint_left.1 h x.2 hx
  have hsum : ∀ f : A → R, ∑ᶠ c ∈ U, f c = ∑ c : U, f c := fun f => by
    rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  ext x y
  rcases x with x | x <;> rcases y with y | y <;>
    simp [checkMatrix, hS, hO, hsum, Matrix.mul_apply, CharTwo.sub_eq_add]

/-- The “from” differential in characteristic two is `[∂oo, ∂uo; ∂̄su ∂os, ∂̄uu + ∂̄su ∂us]`, read
with rows for the generators where trajectories start. -/
theorem hatMatrix_eq_fromBlocks [Fintype S] (h : Disjoint O U) (n nb : A → A → R) :
    (Matrix.of (hatMatrix O S U n nb)).submatrix
        (Sum.elim (Set.inclusion Set.subset_union_left) (Set.inclusion Set.subset_union_right))
        (Sum.elim (Set.inclusion Set.subset_union_left) (Set.inclusion Set.subset_union_right)) =
      Matrix.fromBlocks (Matrix.of fun x y : O => n x y)
        ((Matrix.of fun (x : O) (c : S) => n x c) * Matrix.of fun (c : S) (y : U) => nb c y)
        (Matrix.of fun (x : U) (y : O) => n x y)
        ((Matrix.of fun x y : U => nb x y) +
          (Matrix.of fun (x : U) (c : S) => n x c) * Matrix.of fun (c : S) (y : U) => nb c y) := by
  have hU : ∀ x : U, (x : A) ∉ O := fun x hx => Set.disjoint_left.1 h hx x.2
  have hO : ∀ x : O, (x : A) ∉ U := fun x hx => Set.disjoint_left.1 h x.2 hx
  have hsum : ∀ f : A → R, ∑ᶠ c ∈ S, f c = ∑ c : S, f c := fun f => by
    rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  ext x y
  rcases x with x | x <;> rcases y with y | y <;>
    simp [hatMatrix, hU, hO, hsum, Matrix.mul_apply, CharTwo.sub_eq_add, CharTwo.neg_eq]

end MonopoleFloer
