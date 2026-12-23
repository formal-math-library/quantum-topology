import Canon.Other.Proofs.CharacterVariety.KnotAPolynomial
import Canon.Other.Proofs.Lemmas.Knot.Isotopies
import Canon.Other.Proofs.Lemmas.Knot.Tube.Image
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# The A-polynomial of a knot under ambient isotopy

An orientation-preserving homeomorphism of the three-sphere carries an A-polynomial of a knot to
one of its image, so isotopic knots, and a knot and its reverse, have the same A-polynomials.

## Main results

* `Canon.CharacterVariety.IsKnotAPolynomial.image`
* `Canon.CharacterVariety.isKnotAPolynomial_iff_of_isIsotopic`
-/

noncomputable section

open Polynomial Topology

namespace Canon

open SphereThree

/-- The map of the sphere at time one of an ambient isotopy of space preserves orientation. -/
theorem AmbientIsotopy.isOrientationPreservingEmbedding_sphereHomeomorph (ψ : AmbientIsotopy) :
    IsOrientationPreservingEmbedding
      fun q : (Set.univ : Set SphereThree) => ψ.sphereHomeomorph q := by
  refine ⟨isOpen_univ,
    ψ.sphereHomeomorph.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal,
    fun p _ _ => ?_⟩
  have hc : chartExpression (fun q : (Set.univ : Set SphereThree) => ψ.sphereHomeomorph q) =
      ψ.toFun 1 :=
    funext fun x => by simp [chartExpression, AmbientIsotopy.sphereHomeomorph_toSphereThree,
      ofSphereThree_toSphereThree]
  have hd : Differentiable ℝ (ψ.toFun 1) :=
    (ψ.smooth.comp (contDiff_prodMk_right 1)).differentiable (by simp)
  have hpos := ψ.det_fderiv_pos 1 p
  let L := (fderiv ℝ (ψ.toFun 1) p).toContinuousLinearEquivOfDetNeZero hpos.ne'
  have hL : (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      fderiv ℝ (ψ.toFun 1) p := ContinuousLinearMap.ext fun _ => rfl
  rw [hc]
  refine (isOrientationPreservingAt_iff_det_pos (L := L) ?_
    (Filter.Eventually.of_forall fun x => hd.continuous.continuousAt)).2 (by rw [hL]; exact hpos)
  rw [hL]
  exact (hd p).hasFDerivAt

namespace CharacterVariety

variable {G H : Type*} [Group G] [Group H]

/-- An isomorphism of groups keeps the pairs of eigenvalues. -/
theorem eigenvalueSet_mulEquiv (e : G ≃* H) (μ lam : G) :
    eigenvalueSet (e μ) (e lam) = eigenvalueSet μ lam := by
  ext x
  constructor
  · rintro ⟨ρ, v, h⟩
    exact ⟨ρ.comp e.toMonoidHom, v, h⟩
  · rintro ⟨ρ, v, h⟩
    exact ⟨ρ.comp e.symm.toMonoidHom, v, by simpa using h⟩

/-- An orientation-preserving homeomorphism of the sphere carries A-polynomials along. -/
theorem IsKnotAPolynomial.image {K : Set SphereThree} {A : ℂ[X][X]} (hA : IsKnotAPolynomial K A)
    {h : SphereThree ≃ₜ SphereThree}
    (hh : IsOrientationPreservingEmbedding fun q : (Set.univ : Set SphereThree) => h q) :
    IsKnotAPolynomial (h '' K) A := by
  obtain ⟨τ, hτ, ho, hS, rfl, hA⟩ := hA
  have hcore := tubeCore_homeomorph_comp τ h
  refine ⟨h ∘ τ, hτ.homeomorph_comp h, ho.homeomorph_comp hh, hS.homeomorph_comp h, hcore, ?_⟩
  let φ : ↥(tubeCore τ)ᶜ ≃ₜ ↥(tubeCore (h ∘ τ))ᶜ :=
    (h.image _).trans (Homeomorph.setCongr (by rw [Set.image_compl_eq h.bijective, hcore]))
  let f := FundamentalGroup.map ⟨φ, φ.continuous⟩ (hτ.torusToCompl (1, 1))
  let e := MulEquiv.ofBijective f (show Function.Bijective f from
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv φ.toHomotopyEquiv).fullyFaithfulFunctor
      |>.map_bijective _ _)
  show IsAPolynomialOf (e hτ.meridianClass) (e hτ.longitudeClass) A
  unfold IsAPolynomialOf at hA ⊢
  rwa [eigenvalueSet_mulEquiv]

/-- Isotopic links have the same A-polynomials. -/
theorem isKnotAPolynomial_iff_of_isIsotopic {L L' : Link} (h : L.IsIsotopic L') (A : ℂ[X][X]) :
    IsKnotAPolynomial L.sphereImage A ↔ IsKnotAPolynomial L'.sphereImage A := by
  have key : ∀ {L L' : Link}, L.IsIsotopic L' → IsKnotAPolynomial L.sphereImage A →
      IsKnotAPolynomial L'.sphereImage A := by
    rintro L L' ⟨e, ψ, g, H⟩ hA
    have := hA.image ψ.isOrientationPreservingEmbedding_sphereHomeomorph
    rwa [Link.sphereImage, Set.image_image,
      show (fun x => ψ.sphereHomeomorph (toSphereThree x)) =
        fun x => toSphereThree (ψ.toFun 1 x) from
          funext ψ.sphereHomeomorph_toSphereThree,
      ← Set.image_image, Link.image_eq_of_isotopy e ψ g H] at this
  exact ⟨key h, key h.symm⟩

end CharacterVariety

end Canon

end
