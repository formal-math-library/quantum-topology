import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# Exact sequences of functors

## Main results

* `WebsterWilliamson.exact_of_evaluation`: a sequence of functors is exact, if its values are.
-/

open CategoryTheory

namespace WebsterWilliamson

theorem exact_of_evaluation {J A : Type*} [Category* J] [Category* A] [Abelian A]
    {T : ShortComplex (J ⥤ A)} (h : ∀ j, (T.map ((evaluation J A).obj j)).Exact) : T.Exact :=
  T.exact_iff_isZero_homology.2 (Functor.isZero _ fun j ↦
    ((ShortComplex.exact_iff_isZero_homology _).1 (h j)).of_iso
      (T.mapHomologyIso ((evaluation J A).obj j)).symm)

end WebsterWilliamson
