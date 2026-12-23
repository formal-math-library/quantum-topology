import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.SmoothBalls
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.Alternative
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.FirstPiece
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Cancellation
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Empty
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.FilledSphere
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.ParallelAnnulus
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.ClaimChildren
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.StageInduction
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.Exterior
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.TautCap.Exists
import Canon.Other.Proofs.Lemmas.Manifold.ZeroSurgeryGenus.GenusBound
import Canon.Other.Proofs.Lemmas.Manifold.ZeroSurgeryGenus.Nonseparating

/-!
# Thin knots have taut caps

The claim that fillings with classes outside are taut goes up from the last stages of the first
piece of a thin knot to the first piece itself: across good sheets by pullback, across
cancellations, and at a piece without classes off the filled sutures by the alternative "taut or
polar", as thinness excludes polar stages with two ordinary sutures. So a Seifert surface of least
genus caps off to the level of a map with a taut slab in zero surgery.

## Main results

* `Canon.Sutured.claim_of_isPreconnected_of_isPolar`: the claim at a first piece.
* `Canon.Sutured.hasTautCap_of_isThin`: thin knots have taut caps.
* `Canon.Sutured.exists_areAmbientIsotopic_hasTautCap`: every knot is isotopic to one with a
  taut cap.
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {M : Type} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
variable {γ : ℝ → M} {P₀ P : Piece SphereThree}

/-- A taut piece has the claim if all its polar stages with planar edge off the filled sutures
have connected ordinary sutures. -/
theorem claim_of_isPreconnected_of_isPolar (hM : Chartwise.SpheresBoundBalls (univ : Set M))
    (o : ManifoldOrientation (𝓡 3) M) (h₀ : P₀.IsTaut) (hE₀ : IsConnected P₀.edge)
    (hex : ∀ P, IsStage P₀ P → P.filled.Nonempty → IsPolar P →
      (∃ F : Finset (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), Nonempty (↥(P.edge \ P.filled) ≃ₜ
        ↥((F : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ))) →
      IsPreconnected (P.sutures \ P.filled)) :
    Claim γ P₀ := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  refine property_of_stages (C := Claim γ) h₀ hE₀ (fun P φ ε hP hφ hε h => ?_)
    (fun P P' _ hc h => claim_of_cancellation hM o hc h)
    (fun P _ ht he => claim_of_filled_eq_empty ht he)
    (fun P hP hc hs => ?_)
    (fun P hP hc h => ?_)
  · rcases P.filled.eq_empty_or_nonempty with he | hne
    · exact claim_of_filled_eq_empty (hP.isTaut h₀) he
    · obtain ⟨hsh, hm, -, hb, ⟨-, hn, -⟩ | hprod⟩ := hφ
      · exact claim_of_children
          (isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3))
          hM o hsh hm hn hne hε h
      · exact claim_of_children_of_isProductSheet hM o hprod hb hne hε h
  · rcases hs with hs | ⟨φ, hφ, hpar⟩
    · exact claim_of_hasFilledSphere hM o hs hc
    · exact claim_of_parallel_annulus hM o hφ hpar
  · rcases P.filled.eq_empty_or_nonempty with he | hne
    · exact claim_of_filled_eq_empty (hP.isTaut h₀) he
    intro ι Q hQ hI
    rcases hQ.isTaut_or_isPolar hM o hne hc hI
      (fun P' hP' => by
        obtain ⟨Q', hQ', -, hI'⟩ := hQ.exists_demotion hP' hI
        exact ⟨Q', hQ', h P' hP' ι Q' hQ' hI'⟩) with ht | ⟨hp, hj, hF⟩
    · exact ht
    · exact absurd (hex P hP hne hp hF) hj

/-- Thin knots have taut caps in zero surgery. -/
theorem hasTautCap_of_isThin {K : Knot} (hK : ThinPosition.IsThin K)
    {N : Type} [TopologicalSpace N] (hN : IsZeroSurgery K.1.sphereImage N) :
    HasTautCap K N := by
  intro h h2 hh
  have hunk := Knot.not_isUnknotInSphere_of_hasSeifertGenus hh (by omega)
  have hirr := hN.isIrreducible_of_hasSeifertGenus hh (by omega)
  obtain ⟨F, hF⟩ := hh.1
  obtain ⟨τ, E, φ, hX⟩ := exists_isSurfaceExterior F
  refine hX.exists_isTautSlab hF hN fun M γ ⟨e⟩ _ => ?_
  have hM := Chartwise.spheresBoundBalls_univ_of_isIrreducible M.orientation
    (hirr.of_homeomorph e)
  filter_upwards [hX.eventually_isPreconnected_of_isPolar hK hunk hh hF] with ε hε P₀ h₁ h₂ h₃ h₄ hE
  obtain ⟨ht, -, hex⟩ := hε P₀ h₁ h₂ h₃ h₄
  exact claim_of_isPreconnected_of_isPolar hM M.orientation ht hE hex

/-- Every knot is isotopic to one with a taut cap in its zero surgery. -/
theorem exists_areAmbientIsotopic_hasTautCap {K : Knot} {N : Type} [TopologicalSpace N]
    (hN : IsZeroSurgery K.1.sphereImage N) :
    ∃ K' : Knot, AreAmbientIsotopic K.1.sphereImage K'.1.sphereImage ∧ HasTautCap K' N := by
  obtain ⟨K', hKK', hthin⟩ := ThinPosition.exists_isThin (K := K)
  exact ⟨K', hKK', hasTautCap_of_isThin hthin
    (IsRationalSurgery.of_areAmbientIsotopic hN hKK')⟩

end Canon.Sutured

end
