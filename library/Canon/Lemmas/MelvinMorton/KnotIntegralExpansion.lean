import Canon.Lemmas.ColoredJones.OfLink
import Canon.MelvinMorton.IntegralExpansion

/-!
# The integral Melvin–Morton expansion of a knot

The integral Melvin–Morton expansion `MelvinMorton.IsIntegralExpansion` is read from a braid word.
It is the expansion of the coloured Jones polynomials of the knot that closes the braid, so it does
not depend on the word.

## Main result

* `MelvinMorton.isIntegralExpansion_iff_ofLink`: the expansion of a braid word is the expansion of
  the coloured Jones polynomials of the knot.
-/

open scoped Manifold

namespace MelvinMorton

open LaurentPolynomial

/-- **The integral Melvin–Morton expansion belongs to the knot.** Let the knot `K` of `ℝ³` be a
closure of the braid of the word `w`. A series is the integral expansion of `w` exactly when it is
the expansion, in powers of `q - 1` and `α²`, of the coloured Jones polynomials of `K`, Laurent
polynomials `J N` in `q` for all dimensions `N ≥ 1` of the colour. Here `q` is Jones's variable,
the inverse of that of `ColoredJones.ofLink`, which is written in `T = q^{1/4}`. -/
theorem isIntegralExpansion_iff_ofLink {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K)
    {F : PowerSeries (PowerSeries ℤ)} :
    IsIntegralExpansion m w F ↔
      ∃ J : ℕ → ℤ[T;T⁻¹],
        (∀ N : ℕ, 1 ≤ N → AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) (J N) =
          invert (ColoredJones.ofLink K.toSphere N)) ∧ IsFamilyExpansion J F := by
  have e (N : ℕ) : invert (ColoredJones.ofLink K.toSphere N) = ColoredJones.normalized N m w := by
    rw [ColoredJones.ofLink_eq_invert_normalized (k := 0) h (Knot.Link.IsotopicB.refl _) N]
    exact (invert (R := ℤ)).symm_apply_apply _
  simp only [e, IsIntegralExpansion]

end MelvinMorton
