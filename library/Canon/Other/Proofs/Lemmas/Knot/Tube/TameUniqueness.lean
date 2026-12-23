import Canon.Other.Proofs.Lemmas.Knot.SmoothTubeIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Tube.Rigidity
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Surgeries

/-!
# Uniqueness of tame tubes

Two orientation-preserving Seifert-framed tubes about one core in the three-sphere have exteriors
which are homeomorphic by the identity or the reversal of both factors of the boundary torus, with
no smoothness asked of the tubes or of the core: a motion makes the core smooth, and a tame tube
about a smooth knot is carried onto a smooth one.

## Main results

* `Canon.exists_homeomorph_knotExterior_eq`
* `Canon.exists_homeomorph_knotExterior`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

/-- The exterior of the reversal of a smooth tube is that of the tube, with both factors of the
boundary torus reversed. -/
private theorem exists_exteriorHomeomorph_tubeReversal {T : Circle × ℂ → SphereThree}
    (hT : IsTube (closedUnitTube T)) (hR : IsTube (closedUnitTube (T ∘ tubeReversal))) :
    ∃ e : knotExterior (closedUnitTube (T ∘ tubeReversal)) ≃ₜ knotExterior (closedUnitTube T),
      ∀ t, hT.isTubeFamily.boundaryTorus () (Homeomorph.inv Torus t) =
        e (hR.isTubeFamily.boundaryTorus () t) := by
  have hext : knotExterior (closedUnitTube (T ∘ tubeReversal)) =
      knotExterior (closedUnitTube T) := by
    simp only [tubeExterior, iUnion_const]
    refine congrArg compl (Set.ext fun x => ⟨?_, ?_⟩) <;> rintro ⟨p, hp, rfl⟩ <;>
      exact ⟨(p.1⁻¹, ⟨(starRingEnd ℂ) p.2, mem_closedBall_zero_iff.2
        ((Complex.norm_conj _).trans_le (mem_closedBall_zero_iff.1 p.2.2))⟩),
        (Complex.norm_conj _).trans_lt hp, by simp [closedUnitTube, tubeReversal_apply]⟩
  refine ⟨Homeomorph.setCongr hext, fun t => Subtype.ext (congrArg T ?_)⟩
  exact Prod.ext rfl (Circle.coe_inv_eq_conj t.2)

/-- A tame tube about the core of a smooth Seifert-framed tube has the exterior of that tube, by a
map which is the identity or the reversal of both factors on the boundary torus. -/
private theorem exists_exteriorHomeomorph_closedUnitTube {σ : SolidTorus → SphereThree}
    (hσ : IsTube σ) (ho : IsOrientationPreservingTube σ) (hS : IsSeifertFramed σ)
    {T : Circle × ℂ → SphereThree}
    (hT : IsSeifertFramedTube (ManifoldOrientation.sphere 3) (tubeCore σ) T)
    (hT' : IsTube (closedUnitTube T)) :
    ∃ (e : knotExterior σ ≃ₜ knotExterior (closedUnitTube T)) (ψ : Torus ≃ₜ Torus),
      (ψ = Homeomorph.refl _ ∨ ψ = Homeomorph.inv Torus) ∧
      ∀ t, hT'.isTubeFamily.boundaryTorus () (ψ t) = e (hσ.isTubeFamily.boundaryTorus () t) := by
  obtain ⟨R, hR, hR', e, he⟩ := hσ.exists_exteriorHomeomorph_smooth ho hS rfl hT
  rcases hR with rfl | rfl
  · exact ⟨e, Homeomorph.refl _, Or.inl rfl, fun t => (he t).symm⟩
  obtain ⟨eR, heR⟩ := exists_exteriorHomeomorph_tubeReversal hT' hR'
  exact ⟨e.trans eR, Homeomorph.inv Torus, Or.inr rfl,
    fun t => by rw [Homeomorph.trans_apply, he, heR]⟩

/-- Two orientation-preserving Seifert-framed tubes about one core, smooth or not, have exteriors
which are homeomorphic by a map that is the identity or the reversal of both factors in the
coordinates of the boundary tori. -/
theorem exists_homeomorph_knotExterior_eq {τ τ' : SolidTorus → SphereThree} (hτ : IsTube τ)
    (hτ' : IsTube τ') (ho : IsOrientationPreservingTube τ) (ho' : IsOrientationPreservingTube τ')
    (hS : IsSeifertFramed τ) (hS' : IsSeifertFramed τ') (hK : tubeCore τ' = tubeCore τ) :
    ∃ (e : knotExterior τ ≃ₜ knotExterior τ') (ψ : Torus ≃ₜ Torus),
      (ψ = Homeomorph.refl _ ∨ ψ = Homeomorph.inv Torus) ∧
      ∀ t, hτ'.isTubeFamily.boundaryTorus () (ψ t) =
        e (hτ.isTubeFamily.boundaryTorus () t) := by
  obtain ⟨ρ, -, ⟨f, hf, hfs, hfd, hfρ⟩, -, ⟨Φ, hΦ, hΦc⟩, -⟩ := hτ.exists_smooth ho
  have hcore : Φ '' tubeCore τ = tubeCore ρ := by
    rw [tubeCore, tubeCore, ← range_comp]
    exact congrArg range (funext hΦc)
  obtain ⟨T, hT⟩ := exists_isSeifertFramedTube (o := ManifoldOrientation.sphere 3)
    (K := tubeCore ρ) isIntegralHomologySphere_sphereThree hf hfs hfd
    (congrArg range (funext fun z => (hfρ (SolidTorus.core z)).symm))
  have hT' : IsTube (closedUnitTube T) := ⟨T, hT.1.isOpenEmbedding, fun _ => rfl⟩
  have key : ∀ {σ : SolidTorus → SphereThree} (hσ : IsTube σ), IsOrientationPreservingTube σ →
      IsSeifertFramed σ → tubeCore σ = tubeCore τ →
      ∃ (e : knotExterior σ ≃ₜ knotExterior (closedUnitTube T)) (ψ : Torus ≃ₜ Torus),
        (ψ = Homeomorph.refl _ ∨ ψ = Homeomorph.inv Torus) ∧
        ∀ t, hT'.isTubeFamily.boundaryTorus () (ψ t) =
          e (hσ.isTubeFamily.boundaryTorus () t) := fun {σ} hσ hσo hσS hσK => by
    obtain ⟨e₀, he₀⟩ := hσ.exists_exteriorHomeomorph Φ
    obtain ⟨e, ψ, hψ, he⟩ := exists_exteriorHomeomorph_closedUnitTube (hσ.homeomorph_comp Φ)
      (hσo.homeomorph_comp hΦ.isOrientationPreservingEmbedding) (hσS.homeomorph_comp Φ)
      (by rwa [tubeCore_homeomorph_comp, hσK, hcore]) hT'
    exact ⟨e₀.trans e, ψ, hψ, fun t => by rw [Homeomorph.trans_apply, he₀, he]⟩
  obtain ⟨e, ψ, hψ, he⟩ := key hτ ho hS rfl
  obtain ⟨e', ψ', hψ', he'⟩ := key hτ' ho' hS' hK
  refine ⟨e.trans e'.symm, ψ.trans ψ'.symm, ?_, fun t => ?_⟩
  · rcases hψ with rfl | rfl <;> rcases hψ' with rfl | rfl
    · exact Or.inl (Homeomorph.ext fun _ => rfl)
    · exact Or.inr (Homeomorph.ext fun _ => rfl)
    · exact Or.inr (Homeomorph.ext fun _ => rfl)
    · exact Or.inl (Homeomorph.ext fun t => inv_inv t)
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, ← he, eq_comm, e'.symm_apply_eq, ← he',
      ψ'.apply_symm_apply]

/-- Two orientation-preserving Seifert-framed tubes about one core, smooth or not, have exteriors
which are homeomorphic by a map that keeps every slope of the boundary torus. -/
theorem exists_homeomorph_knotExterior {τ τ' : SolidTorus → SphereThree} (hτ : IsTube τ)
    (hτ' : IsTube τ') (ho : IsOrientationPreservingTube τ) (ho' : IsOrientationPreservingTube τ')
    (hS : IsSeifertFramed τ) (hS' : IsSeifertFramed τ') (hK : tubeCore τ' = tubeCore τ) :
    ∃ (e : knotExterior τ ≃ₜ knotExterior τ') (ψ : Torus ≃ₜ Torus),
      (∀ (r : OnePoint ℚ) C, (Slope.ofRat r).IsRepresentedBy C →
        (Slope.ofRat r).IsRepresentedBy (ψ '' C)) ∧
      ∀ t, hτ'.isTubeFamily.boundaryTorus () (ψ t) =
        e (hτ.isTubeFamily.boundaryTorus () t) := by
  obtain ⟨e, ψ, hψ, he⟩ := exists_homeomorph_knotExterior_eq hτ hτ' ho ho' hS hS' hK
  refine ⟨e, ψ, fun r C hC => ?_, he⟩
  rcases hψ with rfl | rfl
  · simpa using hC
  · exact hC.inv

end Canon

end
