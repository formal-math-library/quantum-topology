import Canon.Lemmas.MatrixFactorization.BaseChange

/-!
# Renaming the variables of graded factorizations

Renaming the variables along a map `f : ι → κ`, not necessarily injective, is the base change
along `MvPolynomial.rename f`: it turns a graded factorization of `w` over `ℚ[x_i : i ∈ ι]` into
a graded factorization of `rename f w` over `ℚ[x_j : j ∈ κ]`.

* `MatrixFactorization.renameFunctor`: renaming as a functor.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι κ : Type}

/-- Renaming the variables takes every variable to a polynomial of degree `2`. -/
theorem hasDegree_rename_X (f : ι → κ) (i : ι) :
    HasDegree (MvPolynomial.rename f (MvPolynomial.X i : MvPolynomial ι ℚ)) 2 := by
  rw [MvPolynomial.rename_X]
  exact HasDegree.X _

/-- Base change along the renaming of the variables by a map `f : ι → κ`, not necessarily
injective, as a functor. -/
noncomputable abbrev renameFunctor (f : ι → κ) (n : ℕ) (w : MvPolynomial ι ℚ) :
    GradedFactorization ι n w ⥤ GradedFactorization κ n (MvPolynomial.rename f w) :=
  baseChangeFunctor (MvPolynomial.rename f) (hasDegree_rename_X f) n w

end MatrixFactorization
