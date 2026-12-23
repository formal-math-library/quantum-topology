/-
The homomorphism from the polynomials in the kappa classes is bijective where the rank allows.
-/
import Canon.Lemmas.StableMappingClass.Kappa.Proofs.Independence
import Canon.Lemmas.StableMappingClass.UpperBound.Monomials

/-!
# The homomorphism from the polynomials in the kappa classes

The homomorphism of graded rings that sends the variables to the kappa classes is injective in
the range of stability, so it is bijective where the cohomology is no larger than the polynomials.

## Main results

* `StableMappingClass.exists_kappaHom_bijective`.
-/

open CategoryTheory groupCohomology StableMappingClass.Graded MvPolynomial
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ}

/-- **The homomorphism to the kappa classes is bijective** in the range of stability, given that
the rank of the cohomology is at most the number of monomials. -/
theorem exists_kappaHom_bijective (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g)
    (hrank : ∀ d, 3 * d + 3 ≤ g →
      Module.rank ℚ (groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) d) ≤
        (RationalLoop.monomialCount d : Cardinal))
    (κ : (j : ℕ) → groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) (2 * (j + 1)))
    (hκ : ∀ j, IsKappaClass o g (j + 1) (κ j)) :
    ∃ Φ : (d : ℕ) →
        MvPolynomial.weightedHomogeneousSubmodule ℚ (fun j : ℕ => 2 * (j + 1)) d →ₗ[ℚ]
          groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) d,
      ((∀ (p : ℕ) (a : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) p),
          trivialCup p 0 a (Φ 0 ⟨1, MvPolynomial.isWeightedHomogeneous_one ℚ _⟩) = a) ∧
        (∀ j, Φ (2 * (j + 1))
            ⟨MvPolynomial.X j,
              MvPolynomial.isWeightedHomogeneous_X ℚ (fun j : ℕ => 2 * (j + 1)) j⟩ = κ j) ∧
        ∀ (m n : ℕ)
          (p : MvPolynomial.weightedHomogeneousSubmodule ℚ (fun j : ℕ => 2 * (j + 1)) m)
          (q : MvPolynomial.weightedHomogeneousSubmodule ℚ (fun j : ℕ => 2 * (j + 1)) n),
          Φ (m + n) ⟨(p : MvPolynomial ℕ ℚ) * q,
              MvPolynomial.IsWeightedHomogeneous.mul p.2 q.2⟩ =
            trivialCup m n (Φ m p) (Φ n q)) ∧
      ∀ d, 3 * d + 3 ≤ g → Function.Bijective (Φ d) := by
  obtain ⟨Φ, h1, hX, hmul, hev⟩ := exists_evenHom κ
  refine ⟨Φ, ⟨h1, hX, hmul⟩, fun d hd => ?_⟩
  refine RationalLoop.bijective_of_injective_of_rank_le (Φ d)
    ((injective_iff_map_eq_zero _).2 fun p hp => Subtype.ext ?_) (hrank d hd)
  exact eq_zero_of_evenEval_isKappaClass hS hg κ hκ hd p.2
    ((hev d p).trans (by rw [hp]; exact map_zero _))

end StableMappingClass
