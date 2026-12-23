import Canon.Other.Proofs.Knot.PeripheralSystem.TopologicalTube
import Canon.Other.Proofs.Manifold.Isotopy
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.TopologicalTube
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.OfDiscsRetreat

/-!
# Proof that knots are determined by their peripheral systems
-/

noncomputable section

namespace Canon

/-- Directed knots are ambient isotopic exactly when an isomorphism of knot groups carries
meridian and longitude to meridian and longitude up to one conjugation.
Route: Waldhausen's theorem on peripheral isomorphisms of irreducible sufficiently large
manifolds is, for exteriors of tubes, `Chartwise.isPeripherallyRigid_of_discsRetreat`. An exterior
is such a side by `IsSmoothTube.exists_exteriorSide`, and rigidity gives the isotopy by
`areAmbientIsotopicOriented_of_mulEquiv`, filling the tubes. Of what that theorem rests on, the
hierarchy ends by `Chartwise.not_forall_isStageChain`, incompressible surfaces come from the loop
theorem by `exists_dualSurface`, surfaces with boundary are rigid by
`PolygonScheme.exists_homeomorph_of_boundaryPathIso` and balls by
`Chartwise.IsCompactSide.isPeripherallyRigid_of_sphere_mem_edge`. Departures: the isomorphism is
not realised by a homotopy equivalence to be deformed. The tree of a cut surface is pulled back by
it to a labelled surface with the prescribed trace, and the induction runs over the cores of cuts;
a topological embedding is first narrowed to a tube by
`IsTopologicalTube.IsPeripheralPair.exists_tube`, and tubes are then made smooth by
`IsTube.exists_smooth`. -/
theorem knots_determined_by_peripheral_system_proved {τ τ' : SolidTorus → SphereThree}
    (hτ : IsTopologicalTube τ) (hτ' : IsTopologicalTube τ') (p p' : Torus)
    (μ ℓ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusBasePoint p))
    (μ' ℓ' : FundamentalGroup ↥(tubeCore τ')ᶜ (hτ'.torusBasePoint p'))
    (h : hτ.IsPeripheralPair p μ ℓ) (h' : hτ'.IsPeripheralPair p' μ' ℓ') :
    (AreAmbientIsotopicOriented (τ ∘ SolidTorus.core) (τ' ∘ SolidTorus.core) ↔
      ∃ φ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusBasePoint p) ≃*
          FundamentalGroup ↥(tubeCore τ')ᶜ (hτ'.torusBasePoint p'),
        ∃ g : FundamentalGroup ↥(tubeCore τ')ᶜ (hτ'.torusBasePoint p'),
          φ μ = g * μ' * g⁻¹ ∧ φ ℓ = g * ℓ' * g⁻¹) ∧
      ((∃ φ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusBasePoint p) ≃*
          FundamentalGroup ↥(tubeCore τ')ᶜ (hτ'.torusBasePoint p'),
        φ μ = μ' ∧ φ ℓ = ℓ') →
        AreAmbientIsotopicOriented (τ ∘ SolidTorus.core) (τ' ∘ SolidTorus.core)) := by
  obtain ⟨ρ, hρ, hc, e, hp⟩ := h.exists_tube
  obtain ⟨ρ', hρ', hc', e', hp'⟩ := h'.exists_tube
  obtain ⟨hiff, hex⟩ := areAmbientIsotopicOriented_iff_of_rigid
    (fun _ _ hO hOb hk hkb hsub hr =>
      Chartwise.isPeripherallyRigid_of_discsRetreat (standardOrientation 3) hO hOb hk hkb hsub hr)
    hp hp'
  rw [← hc, ← hc']
  refine ⟨⟨fun hi => ?_, fun ⟨φ, g, hμ, hℓ⟩ => hiff.2 ⟨(e.symm.trans φ).trans e', e' g, ?_, ?_⟩⟩,
    fun ⟨φ, hμ, hℓ⟩ => hex ⟨(e.symm.trans φ).trans e', ?_, ?_⟩⟩
  · obtain ⟨φ, g, hμ, hℓ⟩ := hiff.1 hi
    exact ⟨(e.trans φ).trans e'.symm, e'.symm g,
      by simp only [MulEquiv.trans_apply, hμ, map_mul, map_inv, MulEquiv.symm_apply_apply],
      by simp only [MulEquiv.trans_apply, hℓ, map_mul, map_inv, MulEquiv.symm_apply_apply]⟩
  all_goals simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply, hμ, hℓ, map_mul, map_inv]

end Canon
