import Canon.MatrixFactorization.Complex
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Direct sums of graded factorizations are coproducts

The direct sum of a family of graded factorizations of a potential is the coproduct of the family
in the category of graded factorizations and homomorphisms.

## Main results

* `MatrixFactorization.GradedFactorization.nonempty_iso_directSum_iff_exists_isColimit`
-/

open CategoryTheory Limits

namespace MatrixFactorization.GradedFactorization

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {J : Type}

/-- The graded factorizations isomorphic to the direct sum of a family are exactly the coproducts
of the family. -/
theorem nonempty_iso_directSum_iff_exists_isColimit (F : J → GradedFactorization ι n w)
    (M : GradedFactorization ι n w) :
    Nonempty (M ≅ directSum F) ↔ ∃ i : ∀ j, F j ⟶ M, Nonempty (IsColimit (Cofan.mk M i)) := by
  classical
  have hF : IsColimit (Cofan.mk (directSum F) (directSumι F)) :=
    Cofan.IsColimit.mk _ (fun s => directSumDesc F s.inj) (fun s j => directSumι_desc F s.inj j)
      fun s m hm => directSum_hom_ext F fun j => (hm j).trans (directSumι_desc F s.inj j).symm
  refine ⟨fun ⟨e⟩ => ⟨fun j => directSumι F j ≫ e.inv, ⟨hF.ofIsoColimit ?_⟩⟩,
    fun ⟨i, ⟨hi⟩⟩ => ⟨hi.coconePointUniqueUpToIso hF⟩⟩
  exact Cofan.ext e.symm fun j => rfl

end MatrixFactorization.GradedFactorization
