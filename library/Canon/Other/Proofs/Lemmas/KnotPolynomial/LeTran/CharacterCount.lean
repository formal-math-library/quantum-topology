import Canon.Other.Proofs.CharacterVariety.KnotAPolynomial
import Canon.Other.Proofs.CharacterVariety.NonabelianPart
import Canon.Other.Proofs.Knot.Sphere.KnotGroup
import Canon.Other.Proofs.Lemmas.CharacterVariety.Birationality.CurveModel
import Canon.Other.Proofs.Lemmas.CharacterVariety.Birationality.LongitudeNonconstant
import Canon.Other.Proofs.Lemmas.CharacterVariety.Birationality.Main
import Canon.Other.Proofs.Lemmas.CharacterVariety.APolynomial.Reduced
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.PeripheralTrace
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.CuspShape
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.HolonomyFamily
import Canon.Other.Proofs.Lemmas.Skein.Localized.Span
import Canon.Other.Proofs.Manifold.Hyperbolic.Knot

/-!
# The A-polynomial and the localised skein module of a hyperbolic knot

For a hyperbolic knot with one abelian and one non-abelian component of characters, the
irreducible characters form a curve on which the peripheral eigenvalues separate almost all
points. So the A-polynomial without `L - 1` is irreducible and counts the irreducible characters
over almost every trace of the meridian; with a reduced character ring that count bounds the
number of classes that span the localised skein module.

## Main results

* `Canon.Knot.exists_irreducible_span`
-/

noncomputable section

open Complex Matrix Polynomial
open scoped MatrixGroups

-- Needed to find the module structure over a localisation.
set_option maxSynthPendingDepth 3

namespace Canon.Knot

open CharacterVariety

/-- For a hyperbolic knot with one abelian and one non-abelian component of characters, reduced
character ring and finitely generated localised skein module, the A-polynomial without `L - 1` is
irreducible over `ℤ`, and the module is spanned by as many classes as the degree in `L`. -/
theorem exists_irreducible_span {K : Knot} (hK : IsHyperbolicKnot K.1.sphereImage)
    (hG : ∀ x : ↥(K.1.sphereImage)ᶜ,
      HasAbelianAndNonabelianComponent (knotGroup K.1.sphereImage x))
    (hred : ∀ x : ↥(K.1.sphereImage)ᶜ, IsReduced (characterRing (knotGroup K.1.sphereImage x)))
    [Module.Finite LocalizedMeridianRing K.LocalizedSkeinModule] :
    ∃ A : ℂ[X][X], IsReducedKnotAPolynomial K.1.sphereImage A ∧
      (∃ B : ℤ[X][X], Irreducible B ∧ B.map (mapRingHom (Int.castRingHom ℂ)) = A) ∧
      ∃ g : Fin ((X - 1) * A).natDegree → K.LocalizedSkeinModule,
        Submodule.span LocalizedMeridianRing (Set.range g) = ⊤ := by
  obtain ⟨A, hA⟩ := exists_isReducedKnotAPolynomial K
  refine ⟨A, hA, ?_⟩
  obtain ⟨τ, hτ, -, hS, hcore, hA⟩ := hA
  rw [← hcore] at hG hred
  have hG' := hG (hτ.torusToCompl (1, 1))
  have := hred (hτ.torusToCompl (1, 1))
  obtain ⟨U, ρ₀, L, Γ, Φ, h, s, hU, h0, han, hL, hfam, heven, -, hΦ, -, hD, -, hnear⟩ :=
    exists_holonomyFamily hK hτ hcore
  have hml : Commute hτ.meridianClass hτ.longitudeClass :=
    hτ.commute_meridianClass_longitudeClass
  have := fg_fundamentalGroup_compl_tubeCore hτ (hτ.torusToCompl (1, 1))
  obtain ⟨P, S, ρ, ell, hP, hd, h0S, -, -, hentry, hcurve, hall⟩ :=
    exists_curveModel hml hG' hU h0 han (fun u hu => (hfam u hu).1) (hfam 0 h0).2.2 heven hnear
      ∅ (by simp)
  have hpt := fun x hx hxS =>
    (⟨(hcurve x hx hxS).1, (hcurve x hx hxS).2.1, (hcurve x hx hxS).2.2.2.1⟩ :
      (ρ x hτ.meridianClass).1 = !![x.2, 1; 0, x.2⁻¹] ∧
        (ρ x hτ.longitudeClass).1 *ᵥ ![1, 0] = ell x • ![1, 0] ∧
          CharacterVariety.IsIrreducible (ρ x))
  have hs : (ρ₀ 0 hτ.longitudeClass).1 0 1 / L 0 ≠ 0 := by
    rw [hD.apply_zero_one_div hΦ (hfam 0 h0).2.1]
    exact fun e => hD.tau_im_ne_zero () (by simp [e])
  obtain ⟨hdeg, hB, T, hT⟩ := hA.exists_int_and_not_injective hG' hP hd h0S hentry hpt hall
    (hS.abelianization_longitudeClass_eq_one hτ)
    (exists_longitude_ne_one hpt hall hU h0 han hL (fun u hu => (hfam u hu).1)
      (fun u hu => (hfam u hu).2.1) (fun u hu => (hfam u hu).2.2) hml hs)
    (hτ.exists_finset_character_eq hK hcore hG')
  rw [hdeg]
  exact ⟨hB, K.exists_span_of_character_count hτ hcore T hT⟩

end Canon.Knot

end
