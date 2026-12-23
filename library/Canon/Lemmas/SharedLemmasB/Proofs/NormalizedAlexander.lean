import Canon.Bridge.Proofs.Alexander.Normalized
import Canon.Bridge.Proofs.Hyperbolic.Knot
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.SumHomCount

/-!
# The normalised Alexander polynomial of a knot: the two definitions agree

`Alexander.IsNormalizedAlexanderPolynomial` speaks of the complement of a knot and
`Canon.IsNormalizedAlexanderPolynomialIn` of the knot as a subset of a homology sphere.  For a knot
of `ℝ³`, with its image in the 3-sphere, they say the same.

## Main results

* `SharedLemmasB.NormalizedAlexander.isNormalizedAlexanderPolynomial_iff`: the two definitions agree.
-/

open Knot
open scoped LaurentPolynomial Manifold

namespace SharedLemmasB.NormalizedAlexander

/-- **The normalised Alexander polynomial of the complement of a knot is that of the knot.** -/
theorem isNormalizedAlexanderPolynomial_iff (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement Δ ↔
      Canon.IsNormalizedAlexanderPolynomialIn Canon.SphereThree K.toPeriodOne.sphereImage Δ := by
  have := Link.pathConnectedSpace_complement_knot K.toSphere
  obtain ⟨h⟩ := Link.nonempty_homeomorph_complement_toSphere K
  refine ⟨fun hΔ => hΔ.toOther h.symm, fun hΔ =>
    Alexander.IsNormalizedAlexanderPolynomial.ofOther h.symm (fun x => ?_) hΔ⟩
  obtain ⟨T⟩ := Tube.nonempty_sphere K.toSphere
  obtain ⟨e, -⟩ := T.exists_mulEquiv_hasFraming_iff_sphere 0
  obtain ⟨f⟩ := FundamentalGroup.nonempty_mulEquiv_of_homeomorph h x (h x)
  obtain ⟨g⟩ := FundamentalGroup.nonempty_mulEquiv_of_homeomorph
    (Homeomorph.setCongr (Tube.coe_complement_knot K.toSphere).symm) (T.framingBase 0) (h x)
  exact Infinite.of_surjective _ ((f.trans g.symm).abelianizationCongr.trans e).surjective

end SharedLemmasB.NormalizedAlexander
