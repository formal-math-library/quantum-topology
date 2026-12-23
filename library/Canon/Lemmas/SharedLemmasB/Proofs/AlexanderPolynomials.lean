import Canon.Bridge.Proofs.Alexander.Normalized
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Lemmas.Alexander.KnotComplement
import Canon.Lemmas.CassonGordon.ZeroSurgery.BranchSet

/-!
# The two definitions of the Alexander polynomials of a knot

`Canon.IsAlexanderPolynomialIn` takes a loop in the complement of the knot whose class generates
the first homology, `Alexander.IsAlexanderPolynomial` a surjection of the group of the complement
onto `ℤ` with the commutator subgroup as kernel.  For the knots of the three-sphere they single out
the same polynomials.
-/

open Knot

open scoped Manifold LaurentPolynomial

namespace SharedLemmasB

/-- A Laurent polynomial is an Alexander polynomial of a knot in the one sense exactly when it is
one of the complement of the knot in the other. -/
theorem isAlexanderPolynomialIn_sphereImage_iff
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (Δ : ℤ[T;T⁻¹]) :
    Canon.IsAlexanderPolynomialIn Canon.SphereThree K.toPeriodOneKnot.1.sphereImage Δ ↔
      Alexander.IsAlexanderPolynomial ↥K.toSphere.carrierᶜ Δ := by
  have hK : K.toPeriodOneKnot.1.sphereImage = K.toSphere.carrier := K.sphereImage_toPeriodOne
  rw [hK]
  refine ⟨?_, fun h => h.toOther (Homeomorph.refl _)⟩
  rintro ⟨x, t, ht, hΔ⟩
  obtain ⟨e⟩ := K.toSphere.nonempty_mulEquiv_abelianization x
  have := e.toEquiv.infinite_iff.2 inferInstance
  obtain ⟨φ, hφ, hker, hφt⟩ :=
    Alexander.exists_ker_eq_commutator ht fun n => Alexander.eq_zero_of_zpow_eq_one ht
  obtain ⟨D, hD⟩ := Alexander.exists_isAlexanderPolynomial_knot_complement K.toSphere
  exact ⟨hD.1, x, φ, hφ, hker,
    (Alexander.isOrderB_module_iff_isGroupAlexanderPolynomial φ hφ hker t hφt Δ).2 hΔ⟩

end SharedLemmasB
