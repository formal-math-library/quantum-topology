/-
The termwise Hochschild homology of a complex of bimodules inside its total Hochschild cohomology.
-/
import Canon.Lemmas.Soergel.Hochschild
import Canon.Lemmas.Soergel.Yified.Reduction

/-!
# Termwise Hochschild homology and the total Hochschild cohomology

For a complex `M` of graded bimodules over the polynomial ring in `n` variables,
`Soergel.hochschildHomology M` has one module for each degree, and
`Soergel.BimoduleComplex.HochschildTotal M` is one module with operators, the Hochschild cohomology
of all the terms. The parts of the second are the modules of the first, the Hochschild degree `j` of
the cohomology being the degree `n - j` of the homology.
-/

namespace SharedLemmasB.HochschildDuality

open Soergel Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- **Two forms of Hochschild homology.** The Hochschild homology of degree `n - j` and polynomial
degree `a + 2 j` of the terms of `M` is the part of internal degree `a` and Hochschild degree `j` of
the total Hochschild cohomology, and the maps induced by the differential of `M` agree. -/
theorem exists_equiv_hochschildPiece (M : BimoduleComplex k n) :
    ∃ e : ∀ a j b : ℤ, hochschildHomology M (n - j) (a + 2 * j) b ≃ₗ[k]
        M.hochschildPiece Finset.univ a j b,
      ∀ (a j b b' : ℤ) (h : b + 1 = b') (z : hochschildHomology M (n - j) (a + 2 * j) b),
        (e a j b' (hochschildHomologyMap M _ _ b b' h z) : M.HochschildTotal Finset.univ) =
          M.hochschildDifferential Finset.univ (e a j b z) := by
  refine ⟨fun a j b => (M.hochschildCohomologyEquivHomology a j b).symm.trans
    (M.hochschildCohomologyEquivPiece a j b), fun a j b b' h z => ?_⟩
  obtain ⟨x, rfl⟩ := (M.hochschildCohomologyEquivHomology a j b).surjective z
  rw [hochschildHomologyMap_hochschildCohomologyEquivHomology, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  exact (M.hochschildDifferential_incl a j b b' h x).symm

end SharedLemmasB.HochschildDuality
