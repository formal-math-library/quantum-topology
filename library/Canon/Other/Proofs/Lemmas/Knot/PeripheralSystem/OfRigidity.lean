import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.ExteriorSide
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.OfIsotopy
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.OfSystem
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.SmoothTube

/-!
# Knots and peripheral systems, given rigidity of exteriors

If sides in space to which discs retreat from an open set where spheres bound balls are
peripherally rigid, then directed knots are ambient isotopic exactly when an isomorphism of knot
groups carries meridian and longitude to meridian and longitude up to one conjugation.

## Main results

* `Canon.areAmbientIsotopicOriented_iff_of_rigid`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

open Chartwise

/-- The smooth tube of a peripheral pair: a smooth orientation-preserving tube about a knot
isotopic to the directed core, with an isomorphism of knot groups carrying the pair to its meridian
and longitude. -/
theorem IsTube.IsPeripheralPair.exists_smoothTube {τ : SolidTorus → SphereThree}
    {hτ : IsTube τ} {p : Torus}
    {μ ℓ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusBasePoint p)}
    (h : hτ.IsPeripheralPair p μ ℓ) :
    ∃ (ρ : SolidTorus → SphereThree) (hρ : IsTube ρ),
      IsSmoothTube ρ ∧ IsOrientationPreservingTube ρ ∧
      AreAmbientIsotopicParametrized (τ ∘ SolidTorus.core) (ρ ∘ SolidTorus.core) ∧
      ∃ e : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusBasePoint p) ≃*
          FundamentalGroup ↥(tubeCore ρ)ᶜ (hρ.torusToCompl 1),
        e μ = FundamentalGroup.mapOfEq hρ.torusToCompl rfl (torusBaseClass 1 0) ∧
        e ℓ = FundamentalGroup.mapOfEq hρ.torusToCompl rfl (torusBaseClass 0 1) := by
  obtain ⟨σ, hσ, ho, -, hcore, e, heμ, heℓ⟩ := h.exists_seifertTube
  obtain ⟨ρ, hρ, hρs, hρo, hiso, -, e₁, he₁⟩ := hσ.exists_smooth ho
  have hc : σ ∘ SolidTorus.core = τ ∘ SolidTorus.core := funext hcore
  refine ⟨ρ, hρ, hρs, hρo, hc ▸ hiso, e.trans e₁, ?_, ?_⟩
  · simpa [heμ] using he₁ (torusBaseClass 1 0)
  · simpa [heℓ] using he₁ (torusBaseClass 0 1)

variable {τ τ' : SolidTorus → SphereThree} {hτ : IsTube τ} {hτ' : IsTube τ'} {p p' : Torus}
  {μ ℓ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusBasePoint p)}
  {μ' ℓ' : FundamentalGroup ↥(tubeCore τ')ᶜ (hτ'.torusBasePoint p')}

/-- Given rigidity of sides, an isomorphism of knot groups carrying meridian and longitude to
meridian and longitude up to one conjugation gives an isotopy of the directed knots. -/
theorem areAmbientIsotopicOriented_of_peripheralPair
    (hrig : ∀ (O : Set (EuclideanSpace ℝ (Fin 3))) (k : EuclideanSpace ℝ (Fin 3) → ℝ),
      IsOpen O → SpheresBoundBalls O → IsCompactSide k → SpheresBoundBalls {x | 0 < k x} →
      {x | 0 ≤ k x} ⊆ O → DiscsRetreat O {x | 0 ≤ k x} →
        IsPeripherallyRigid (EuclideanSpace ℝ (Fin 3)) k)
    (h : hτ.IsPeripheralPair p μ ℓ) (h' : hτ'.IsPeripheralPair p' μ' ℓ')
    (φ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusBasePoint p) ≃*
      FundamentalGroup ↥(tubeCore τ')ᶜ (hτ'.torusBasePoint p'))
    (g : FundamentalGroup ↥(tubeCore τ')ᶜ (hτ'.torusBasePoint p'))
    (hμ : φ μ = g * μ' * g⁻¹) (hℓ : φ ℓ = g * ℓ' * g⁻¹) :
    AreAmbientIsotopicOriented (τ ∘ SolidTorus.core) (τ' ∘ SolidTorus.core) := by
  obtain ⟨ρ, hρ, hs, ho, ⟨Φ, hΦ, hΦc⟩, e, heμ, heℓ⟩ := h.exists_smoothTube
  obtain ⟨ρ', hρ', hs', ho', ⟨Φ', hΦ', hΦc'⟩, e', he'μ, he'ℓ⟩ := h'.exists_smoothTube
  obtain ⟨_, k, Θ, ε, -, -, -, -, hk, -, hkb, hΘ⟩ := hs.exists_exteriorSide hρ
  obtain ⟨O', k', Θ', ε', hO', hOb', hsub', hr', hk', -, hkb', hΘ'⟩ := hs'.exists_exteriorSide hρ'
  obtain ⟨c, hc, H, hH, hHc⟩ := areAmbientIsotopicOriented_of_mulEquiv hs hs' ho ho' hρ hρ' hk hkb
    (hrig O' k' hO' hOb' hk' hkb' hsub' hr') Θ ε hΘ Θ' ε' hΘ' ((e.symm.trans φ).trans e') (e' g)
    (by simp only [← heμ, ← he'μ, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, hμ, map_mul,
      map_inv])
    (by simp only [← heℓ, ← he'ℓ, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, hℓ, map_mul,
      map_inv])
  refine ⟨c, hc, (Φ.trans H).trans Φ'.symm, ?_, fun z => ?_⟩
  · exact AreIsotopic.trans_congr (AreIsotopic.trans_congr hΦ hH) (AreIsotopic.symm_congr hΦ')
  · show Φ'.symm (H (Φ ((τ ∘ SolidTorus.core) z))) = _
    rw [hΦc, hHc, Φ'.symm_apply_eq]
    exact (hΦc' (c z)).symm

/-- Given rigidity of sides, directed knots are isotopic exactly when their peripheral systems are
isomorphic up to one conjugation, and an isomorphism on the nose suffices. -/
theorem areAmbientIsotopicOriented_iff_of_rigid
    (hrig : ∀ (O : Set (EuclideanSpace ℝ (Fin 3))) (k : EuclideanSpace ℝ (Fin 3) → ℝ),
      IsOpen O → SpheresBoundBalls O → IsCompactSide k → SpheresBoundBalls {x | 0 < k x} →
      {x | 0 ≤ k x} ⊆ O → DiscsRetreat O {x | 0 ≤ k x} →
        IsPeripherallyRigid (EuclideanSpace ℝ (Fin 3)) k)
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
  refine ⟨⟨fun hi => ?_, fun ⟨φ, g, hμ, hℓ⟩ =>
    areAmbientIsotopicOriented_of_peripheralPair hrig h h' φ g hμ hℓ⟩, fun ⟨φ, hμ, hℓ⟩ =>
    areAmbientIsotopicOriented_of_peripheralPair hrig h h' φ 1 ?_ ?_⟩
  · obtain ⟨e, heμ, heℓ⟩ := exists_mulEquiv_of_areAmbientIsotopicOriented h h' hi
    exact ⟨e, 1, by rw [heμ, one_mul, inv_one, mul_one], by rw [heℓ, one_mul, inv_one, mul_one]⟩
  · rw [hμ, one_mul, inv_one, mul_one]
  · rw [hℓ, one_mul, inv_one, mul_one]

end Canon

end
