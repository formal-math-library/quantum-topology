/-
The theorem on peripheral systems of knots, for the meridian and longitude of a tube.
-/
import Canon.Lemmas.Port.Compare.OrientedIsotopy
import Canon.Lemmas.Port.Compare.PeripheralPair
import Canon.Lemmas.Port.Compare.TopologicalTube
import Canon.Lemmas.Port.Knot.PeripheralSystem.OfRigidity
import Canon.Lemmas.Port.Knot.PeripheralSystem.TopologicalTube
import Canon.Lemmas.Port.Manifold.PeripheralRigid.OfDiscsRetreat

/-!
# Peripheral systems determine knots of the 3-sphere

The rigidity of knot exteriors gives that two oriented tame knots of the 3-sphere are ambient
isotopic exactly when an isomorphism of their groups carries meridian and longitude to meridian
and longitude up to one conjugation.

## Main results

* `Knot.orientedAmbientIsotopic_iff_exists_mulEquiv_peripheral'`
-/

namespace Port

/-- Rigidity of exteriors of tubes, for the cores of two topological tubes with given peripheral
pairs. -/
theorem areAmbientIsotopicOriented_iff_of_isPeripheralPair {τ τ' : SolidTorus → SphereThree}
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

end Port

namespace Knot

/-- Oriented knots at the cores of orientation-preserving tubes of the 3-sphere are ambient
isotopic exactly when their groups are isomorphic respecting the peripheral pairs up to one
conjugation. -/
theorem orientedAmbientIsotopic_iff_exists_mulEquiv_peripheral'
    {K K' : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {ν ν' : Circle × Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hν : IsTube K ν) (hν' : IsTube K' ν') (hor : PreservesOrientation ν)
    (hor' : PreservesOrientation ν') (p p' : Circle × Circle) :
    (OrientedAmbientIsotopic (fun z => ν (z, 0)) (fun z => ν' (z, 0)) ↔
      ∃ (φ : FundamentalGroup ↥Kᶜ (hν.boundaryTorus p) ≃*
          FundamentalGroup ↥K'ᶜ (hν'.boundaryTorus p'))
        (g : FundamentalGroup ↥K'ᶜ (hν'.boundaryTorus p')),
        φ (hν.meridian p) = g * hν'.meridian p' * g⁻¹ ∧
          φ (hν.longitude p) = g * hν'.longitude p' * g⁻¹) ∧
    ∀ φ : FundamentalGroup ↥Kᶜ (hν.boundaryTorus p) ≃*
        FundamentalGroup ↥K'ᶜ (hν'.boundaryTorus p'),
      φ (hν.meridian p) = hν'.meridian p' →
        φ (hν.longitude p) = hν'.longitude p' →
          OrientedAmbientIsotopic (fun z => ν (z, 0)) (fun z => ν' (z, 0)) := by
  obtain rfl := hν.tubeCore_eq'
  obtain rfl := hν'.tubeCore_eq'
  have hτ := hν.isTopologicalTube' hor
  have hτ' := hν'.isTopologicalTube' hor'
  obtain ⟨hiff, hex⟩ := Port.areAmbientIsotopicOriented_iff_of_isPeripheralPair hτ hτ' p p'
    (hν.meridian p) (hν.longitude p) (hν'.meridian p') (hν'.longitude p')
    (hν.isPeripheralPair_meridian_longitude' hτ p) (hν'.isPeripheralPair_meridian_longitude' hτ' p')
  rw [← areAmbientIsotopicOriented_iff']
  exact ⟨hiff, fun φ hμ hℓ => hex ⟨φ, hμ, hℓ⟩⟩

end Knot
