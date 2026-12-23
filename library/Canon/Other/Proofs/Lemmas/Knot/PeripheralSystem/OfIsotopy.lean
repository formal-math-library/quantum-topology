import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Orientation
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.PreferredFraming
import Canon.Other.Proofs.Lemmas.Knot.Tube.Comparison
import Canon.Other.Proofs.Lemmas.Knot.Tube.Image
import Canon.Other.Proofs.Lemmas.Manifold.Slope

/-!
# Isotopic knots have the same peripheral system

The end of an ambient isotopy carries a Seifert-framed tube about the first directed knot to one
about the second, and two such tubes have the same meridian and longitude.

## Main results

* `Canon.exists_mulEquiv_of_areAmbientIsotopicOriented`
-/

noncomputable section

open Topology

namespace Canon

/-- The fundamental groups of the complements correspond under a homeomorphism of the sphere,
straight loops of a tube going to those of the image tube. -/
private theorem exists_mulEquiv_homeomorph_comp {σ : SolidTorus → SphereThree} (hσ : IsTube σ)
    (h : SphereThree ≃ₜ SphereThree) :
    ∃ e : FundamentalGroup ↥(tubeCore σ)ᶜ (hσ.torusToCompl 1) ≃*
        FundamentalGroup ↥(tubeCore (h ∘ σ))ᶜ ((hσ.homeomorph_comp h).torusToCompl 1),
      ∀ i j, e (FundamentalGroup.mapOfEq hσ.torusToCompl rfl (torusBaseClass i j)) =
        FundamentalGroup.mapOfEq (hσ.homeomorph_comp h).torusToCompl rfl (torusBaseClass i j) := by
  let φ : ↥(tubeCore σ)ᶜ ≃ₜ ↥(tubeCore (h ∘ σ))ᶜ := h.subtype fun x => by
    rw [tubeCore_homeomorph_comp, Set.mem_compl_iff, Set.mem_compl_iff,
      h.injective.mem_set_image]
  have hφ : ∀ x, φ (hσ.torusToCompl x) = (hσ.homeomorph_comp h).torusToCompl x := fun x =>
    Subtype.ext rfl
  obtain ⟨e, he⟩ := exists_mulEquiv_mapOfEq φ (hφ 1)
  exact ⟨e, fun i j => (he _).trans <| (mapOfEq_comp _ _ _ _ (hφ 1) _).trans
    (mapOfEq_congr (ContinuousMap.ext hφ) _ _ _)⟩

variable {τ τ' : SolidTorus → SphereThree} {hτ : IsTube τ} {hτ' : IsTube τ'} {p p' : Torus}
  {μ ℓ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusBasePoint p)}
  {μ' ℓ' : FundamentalGroup ↥(tubeCore τ')ᶜ (hτ'.torusBasePoint p')}

/-- Knots isotopic as knots directed by their tubes have knot groups related by an isomorphism
that carries meridian and longitude to meridian and longitude. -/
theorem exists_mulEquiv_of_areAmbientIsotopicOriented
    (h : hτ.IsPeripheralPair p μ ℓ) (h' : hτ'.IsPeripheralPair p' μ' ℓ')
    (hiso : AreAmbientIsotopicOriented (τ ∘ SolidTorus.core) (τ' ∘ SolidTorus.core)) :
    ∃ e : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusBasePoint p) ≃*
        FundamentalGroup ↥(tubeCore τ')ᶜ (hτ'.torusBasePoint p'),
      e μ = μ' ∧ e ℓ = ℓ' := by
  obtain ⟨φ, hφ, g, hg, hgφ⟩ := hiso
  obtain ⟨σ, hσ, ho, hS, hcore, e, heμ, heℓ⟩ := h.exists_seifertTube
  obtain ⟨σ', hσ', ho', hS', hcore', e', he'μ, he'ℓ⟩ := h'.exists_seifertTube
  have hc : ∀ z, (g ∘ σ) (SolidTorus.core z) = σ' (SolidTorus.core (φ z)) := fun z => by
    rw [Function.comp_apply, hcore, hcore']
    exact hgφ z
  have hK : tubeCore (g ∘ σ) = tubeCore σ' := by
    rw [tubeCore, show (g ∘ σ) ∘ SolidTorus.core = (σ' ∘ SolidTorus.core) ∘ φ from funext hc]
    exact φ.surjective.range_comp _
  obtain ⟨e₁, he₁⟩ := exists_mulEquiv_homeomorph_comp hσ g
  obtain ⟨e₂, he₂⟩ := exists_mulEquiv_torusBaseClass hσ' (hσ.homeomorph_comp g) ho'
    (ho.homeomorph_comp hg.isOrientationPreservingEmbedding) hS' (hS.homeomorph_comp g) hK
    (φ := (φ : C(Circle, Circle))) (hφ.homotopic_comp (ContinuousMap.id Circle)).symm hc
  refine ⟨((e.trans e₁).trans e₂.symm).trans e'.symm, ?_, ?_⟩
  · simp only [MulEquiv.trans_apply, heμ, he₁, ← he₂, MulEquiv.symm_apply_apply, ← he'μ]
  · simp only [MulEquiv.trans_apply, heℓ, he₁, ← he₂, MulEquiv.symm_apply_apply, ← he'ℓ]

end Canon
