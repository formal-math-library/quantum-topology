/-
The relative singular homology of normalized chains of Euclidean space modulo the complement of
the origin.
-/
import Canon.Lemmas.SingularHomology.EuclideanLocal
import Canon.Lemmas.SingularHomology.NormalizedRelative

/-!
# Euclidean space modulo the complement of the origin, for normalized chains

For the relative singular homology `TopCat.relativeSingularHomologyFunctor` of normalized
chains, `H_k(ℝⁿ, ℝⁿ − 0; R)` is the ring of coefficients for `k = n` and zero for every other
degree `k : ℤ`.  The values are those of `AlgebraicTopology.relativeHomology`, carried over by
`TopCat.relativeSingularHomologyPairIso`.

## Main results

* `TopCat.nonempty_relativeSingularHomologyFunctor_obj_pair_pi_compl_zero_iso`:
  `H_n(ℝⁿ, ℝⁿ − 0; R) ≅ R`.
* `TopCat.isZero_relativeSingularHomologyFunctor_obj_pair_pi_compl_zero`:
  `H_k(ℝⁿ, ℝⁿ − 0; R) = 0` for `k ≠ n`.
-/

open CategoryTheory Limits

namespace TopCat

variable (R : Type) [CommRing R]

/-- `H_n(ℝⁿ, ℝⁿ − 0; R) ≅ R` for the relative singular homology of normalized chains. -/
theorem nonempty_relativeSingularHomologyFunctor_obj_pair_pi_compl_zero_iso (n : ℕ) :
    Nonempty ((relativeSingularHomologyFunctor R (n : ℤ)).obj
      (pair (of (Fin n → ℝ)) {0}ᶜ) ≅ ModuleCat.of R R) := by
  obtain ⟨e⟩ := AlgebraicTopology.relativeHomology.nonempty_linearEquiv_pi_compl_zero R n
  exact ⟨relativeSingularHomologyPairIso R _ _ n ≪≫ e.symm.toModuleIso⟩

/-- `H_k(ℝⁿ, ℝⁿ − 0; R) = 0` for `k ≠ n`, for the relative singular homology of normalized
chains. -/
theorem isZero_relativeSingularHomologyFunctor_obj_pair_pi_compl_zero {n : ℕ} {k : ℤ}
    (hk : k ≠ n) :
    IsZero ((relativeSingularHomologyFunctor R k).obj (pair (of (Fin n → ℝ)) {0}ᶜ)) := by
  rcases lt_or_ge k 0 with h | h
  · exact isZero_relativeSingularHomologyFunctor_obj_pair_of_neg R _ _ h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact (AlgebraicTopology.relativeHomology.isZero_pi_compl_zero R (k := m) (n := n)
      (by exact_mod_cast hk)).of_iso (relativeSingularHomologyPairIso R _ _ m)

end TopCat
