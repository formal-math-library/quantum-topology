import Canon.Lemmas.Homology.BoundedFunctor
import Canon.Lemmas.MatrixFactorization.HmfShift
import Mathlib.CategoryTheory.Category.Cat

/-!
# The category `K_w` of complexes of graded factorizations, with its shift functors

For a homogeneous potential `w`, Khovanov and Rozansky, *Matrix factorizations and link
homology*, section 7, form the homotopy category `K_w` of bounded complexes over the homotopy
category `hmf_w` of graded factorizations of `w` with finite-dimensional cohomology, and single
out three functors on it: the shift `⟨1⟩` of factorizations and the shift `{1}` of their
grading, applied term by term, and the translation `[1]` of complexes.

## Main definitions

* `MatrixFactorization.complexCategory ι n w wt`: the category `K_w` together with the functors
  `⟨1⟩`, `{1}` and `[1]`.
* `MatrixFactorization.complexCategory.parityShift`,
  `MatrixFactorization.complexCategory.gradingShift`,
  `MatrixFactorization.complexCategory.translation`: the three functors by name.
* `MatrixFactorization.complexCategory.term`: the factorization that a complex has in a given
  homological degree.
-/

open CategoryTheory

namespace MatrixFactorization

/-- The category `K_w = K(hmf_w)` of a potential `w` together with its three shift functors: the
pair of the category and of the triple `(⟨1⟩, {1}, [1])` of functors from it to itself.

The objects of `K_w` are the bounded complexes over the homotopy category `hmf_w` of the graded
factorizations of `w` with finite-dimensional cohomology, the variable `x_i` having degree
`wt i`: cochain complexes, indexed by the integers, with only finitely many non-zero terms. Its
morphisms are the chain maps modulo chain homotopy. The functor `⟨1⟩` applies the shift
`M ↦ M⟨1⟩` of factorizations, which exchanges the two parities and negates the differential, to
every term of a complex and to every component of its differential and of a chain map. The
functor `{1}` applies in the same way the grading shift `M ↦ M{1}`, which raises all degrees by
one. The functor `[1]` is the translation of complexes.

See more: khovanov-rozansky-matrix-factorizations-i p.81
See more: khovanov-rozansky-matrix-factorizations-i p.81
Convention: the degrees `wt i` may be any integers, where the source takes positive ones, and `w` any polynomial (when `w` is not homogeneous of degree `2 n + 2`, every term of every complex is the zero module); `K[1]` has the term of `K` of homological degree `i + 1` in degree `i` and the negatives of the differentials of `K`, as Mathlib's shift of cochain complexes. -/
noncomputable def complexCategory (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ) :
    (C : Cat.{0, 1}) × (C ⥤ C) × (C ⥤ C) × (C ⥤ C) :=
  ⟨Cat.of (BoundedHomotopyCategory (hmf ι n w wt)),
    BoundedHomotopyCategory.mapFunctor (hmfShift ι n w wt),
    BoundedHomotopyCategory.mapFunctor (hmfGradingShift ι n w wt 1),
    BoundedHomotopyCategory.translation (hmf ι n w wt) 1⟩

namespace complexCategory

variable (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ)

/-- The shift functor `⟨1⟩` of the category `K_w`: the first of its three shift functors. -/
noncomputable def parityShift : (complexCategory ι n w wt).1 ⥤ (complexCategory ι n w wt).1 :=
  (complexCategory ι n w wt).2.1

/-- The shift functor `{1}` of the category `K_w`: the second of its three shift functors. -/
noncomputable def gradingShift : (complexCategory ι n w wt).1 ⥤ (complexCategory ι n w wt).1 :=
  (complexCategory ι n w wt).2.2.1

/-- The translation functor `[1]` of the category `K_w`: the third of its three shift
functors. -/
noncomputable def translation : (complexCategory ι n w wt).1 ⥤ (complexCategory ι n w wt).1 :=
  (complexCategory ι n w wt).2.2.2

variable {ι n w wt}

/-- The graded factorization that a complex `K` of `K_w` has in homological degree `i`. -/
def term (K : (complexCategory ι n w wt).1) (i : ℤ) : GradedFactorization ι n w wt :=
  (K.obj.as.X i).obj.as.fac

end complexCategory

end MatrixFactorization
