import Canon.Other.Proofs.Lemmas.KnotPolynomial.AlexanderSymmetry
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ReciprocalSurgeryHomology
import Canon.Other.Proofs.Lemmas.Topology.TubeFlatBoxes
import Canon.Other.Proofs.Manifold.Casson.Basic

/-!
# Knots in homology spheres have normalised Alexander polynomials

The meridian of a tube generates the first homology of the complement of a knot in an integral
homology sphere and the core has flat boxes, so by Milnor duality the knot has an Alexander
polynomial that is symmetric with value `1` at `1`.

## Main results

* `Canon.IsTube.zpowers_meridian_eq_top`
* `Canon.IsOrientedTube.exists_isNormalizedAlexanderPolynomialIn`
* `Canon.OrientedHomologySphere.exists_isNormalizedAlexanderPolynomialIn`
-/

noncomputable section

open Topology Set
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon

/-- In an integral homology sphere the meridian of a tube generates the abelianised group of the
complement of its core. -/
theorem IsTube.zpowers_meridian_eq_top {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (hX : IsIntegralHomologySphere X)
    {τ : SolidTorus → X} (hτ : IsTube τ) :
    Subgroup.zpowers (Abelianization.of (hτ.slopeLoopClass 1 0)) = ⊤ := by
  let χ := (QuotientGroup.mk' (Subgroup.zpowers (Abelianization.of (hτ.slopeLoopClass 1 0)))).comp
    (Abelianization.of (G := FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusInCompl (1, 1))))
  have hχ : χ = 1 := hτ.eq_one_of_meridian_of_homologySphere hX χ
    ((QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _))
  refine (Subgroup.eq_top_iff' _).2 fun a => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  exact (QuotientGroup.eq_one_iff _).1 (DFunLike.congr_fun hχ g :)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {K : Set M} {τ : Circle × ℂ → M}

/-- A knot with a smooth tube in an integral homology sphere has a normalised Alexander
polynomial. -/
theorem IsOrientedTube.exists_isNormalizedAlexanderPolynomialIn (hτ : IsOrientedTube o K τ)
    (hM : IsIntegralHomologySphere M) :
    ∃ Δ : ℤ[T;T⁻¹], IsNormalizedAlexanderPolynomialIn M K Δ := by
  have := hM.isClosedManifold.t2Space
  set τ' : SolidTorus → M := fun p => τ (p.1, p.2)
  have htube : IsTube τ' := ⟨τ, hτ.isOpenEmbedding, fun _ => rfl⟩
  obtain ⟨e⟩ := exists_coreHomeomorph hτ.isOpenEmbedding
  have hflat := hasFlatBoxes_range_core hτ.isOpenEmbedding
  have hclosed : IsClosed (range fun z : Circle => τ (z, 0)) :=
    (isCompact_range (hτ.isOpenEmbedding.continuous.comp (by fun_prop))).isClosed
  rw [hτ.range_core] at hflat hclosed
  obtain rfl : K = tubeCore τ' := hτ.tubeCore_eq.symm
  exact exists_isNormalizedAlexanderPolynomialIn_of_hasFlatBoxes hM
    ((Homeomorph.setCongr hτ.range_core.symm).trans e) hflat hclosed
    (htube.zpowers_meridian_eq_top hM)

/-- Every knot with a Seifert-framed tube in an oriented homology sphere has a normalised
Alexander polynomial. -/
theorem OrientedHomologySphere.exists_isNormalizedAlexanderPolynomialIn
    (M : OrientedHomologySphere) (K : Set M.carrier) (τ : Circle × ℂ → M.carrier)
    (hτ : IsSeifertFramedTube M.orientation K τ) :
    ∃ Δ : ℤ[T;T⁻¹], IsNormalizedAlexanderPolynomialIn M.carrier K Δ :=
  let ⟨h, _⟩ := hτ
  h.exists_isNormalizedAlexanderPolynomialIn M.isIntegralHomologySphere

end Canon

end
