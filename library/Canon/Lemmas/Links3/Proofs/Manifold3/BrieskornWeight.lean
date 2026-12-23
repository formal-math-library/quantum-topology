import Canon.Lemmas.Manifold3.Brieskorn.SeifertSection
import Canon.Published3.Manifold3.BrieskornWeight

/-!
# The weights of a Brieskorn polynomial in three variables

For three variables the weight of a variable is the product of the two other exponents, which is how
the proofs define it.
-/

namespace Published3.Links

/-- The weights of the proofs are the official ones, for three variables. -/
theorem brieskornWeight_fin_three (p : Fin 3 → ℕ) (i : Fin 3) :
    Manifold3.brieskornWeight p i = brieskornWeight p i := by
  have h : Finset.univ.erase i = {i + 1, i + 2} := by
    revert i
    decide
  rw [Manifold3.brieskornWeight, brieskornWeight, h, Finset.prod_pair (by revert i; decide)]

end Published3.Links
