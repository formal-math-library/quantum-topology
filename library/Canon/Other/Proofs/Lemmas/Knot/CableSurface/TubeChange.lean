import Canon.Other.Proofs.Lemmas.Knot.SmoothTubeIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Tube.Uniqueness

/-!
# Changing the tube of a knot

Smooth, orientation-preserving, Seifert-framed tubes about isotopic knots have exteriors that are
homeomorphic by a map which on the boundary tori is `x ↦ x` or `x ↦ x⁻¹`.

## Main results

* `Canon.exists_exteriorHomeomorph_of_isIsotopicUnoriented`
-/

noncomputable section

open Set Topology

namespace Canon

/-- Smooth, orientation-preserving, Seifert-framed tubes about isotopic knots have exteriors
homeomorphic by a map that is `x ↦ x ^ ε` on the boundary tori, for `ε = ±1`. -/
theorem exists_exteriorHomeomorph_of_isIsotopicUnoriented {L L' : Link}
    (hI : L.IsIsotopicUnoriented L') {τ τ' : SolidTorus → SphereThree} (hτ : IsTube τ)
    (hτ' : IsTube τ') (ho : IsOrientationPreservingTube τ)
    (ho' : IsOrientationPreservingTube τ') (hS : IsSeifertFramed τ) (hS' : IsSeifertFramed τ')
    (hs : IsSmoothTube τ) (hs' : IsSmoothTube τ') (hL : tubeCore τ = L.sphereImage)
    (hL' : tubeCore τ' = L'.sphereImage) :
    ∃ (e : knotExterior τ ≃ₜ knotExterior τ') (ε : ℤ), ε * ε = 1 ∧
      ∀ x, e (hτ.isTubeFamily.boundaryTorus () x) =
        hτ'.isTubeFamily.boundaryTorus () (x ^ ε) := by
  obtain ⟨g, hg, hgL⟩ := hI.exists_diffeomorph
  obtain ⟨e₁, he₁⟩ := hτ.exists_exteriorHomeomorph g.toHomeomorph
  obtain ⟨H, σ, ψ, hψ, hσ, hσψ, hH⟩ := exists_homeomorph_tube_of_smooth
    (hτ.homeomorph_comp g.toHomeomorph) hτ' (ho.homeomorph_comp hg)
    ho' (hS.homeomorph_comp g.toHomeomorph) hS'
    (by
      rw [hL', ← hgL, ← hL]
      exact (tubeCore_homeomorph_comp τ g.toHomeomorph).symm)
    (hs.diffeomorph_comp g) hs'
  have hmem : ∀ x, x ∈ knotExterior (g.toHomeomorph ∘ τ) ↔ H x ∈ knotExterior τ' := fun x => by
    simp only [tubeExterior, iUnion_const, mem_compl_iff]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨σ p, (hσ p).2 hp, (hH p).symm⟩
    · rintro ⟨y, hy, e⟩
      refine ⟨σ.symm y, (hσ _).1 (by rwa [σ.apply_symm_apply]), H.injective ?_⟩
      rw [hH, σ.apply_symm_apply, e]
  have hb : ∀ x, (e₁.trans (H.subtype hmem)) (hτ.isTubeFamily.boundaryTorus () x) =
      hτ'.isTubeFamily.boundaryTorus () (ψ x) := fun x => by
    rw [Homeomorph.trans_apply, he₁]
    exact Subtype.ext ((hH _).trans (congrArg τ' (hσψ x)))
  obtain rfl | rfl := hψ
  · exact ⟨_, 1, rfl, fun x => (hb x).trans (by simp)⟩
  · exact ⟨_, -1, rfl, fun x => (hb x).trans (by simp)⟩

end Canon

end
