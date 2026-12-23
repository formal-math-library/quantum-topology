import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Knot.Tube.Rigidity
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Surgeries
import Canon.Other.Proofs.Lemmas.Manifold.FillingTransfer
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoefficientSlope
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingUnique
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedFilling
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.OrientedTubeRestrict
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGermGluing

/-!
# A smooth model of zero surgery

Zero surgery on a smooth knot, taken along any tame tube, is homeomorphic to the smooth surgery
along a smooth Seifert-framed tube of the knot. The tame tube becomes smooth by a motion, which
keeps the isomorphism class of meridian and longitude; as exteriors are peripherally rigid, they
are then homeomorphic along the longitudes, and a filling is determined by its slope.

## Main results

* `Canon.IsZeroSurgery.isDehnSurgery_longitude`
* `Canon.IsZeroSurgery.exists_smoothModel_of_tube`, `Canon.IsZeroSurgery.exists_smoothModel`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon

open SolidTorus Chartwise

/-- Filling along the longitude passes along a homeomorphism of exteriors that keeps the
longitude. -/
private theorem IsDehnSurgery.transfer_longitude {X N : Type*} [TopologicalSpace X]
    [TopologicalSpace N] {τ σ : SolidTorus → X} (hτ : IsTube τ) (hσ : IsTube σ)
    (e : knotExterior τ ≃ₜ knotExterior σ) (g : Torus ≃ₜ Torus)
    (he : ∀ t, e (hτ.isTubeFamily.boundaryTorus () t) = hσ.isTubeFamily.boundaryTorus () (g t))
    (hg : g '' range (torusCurve 0 1) = range (torusCurve 0 1))
    (hN : IsDehnSurgery τ (Slope.ofCoprime 0 1 isCoprime_one_right) N) :
    IsDehnSurgery σ (Slope.ofCoprime 0 1 isCoprime_one_right) N := by
  obtain ⟨_, hN⟩ := hN
  exact ⟨hσ.isTubeFamily, hN.transfer e (fun _ => g) (fun _ t => he t)
    fun _ _ hC => hC.map_ofCoprime g hg⟩

/-- The exterior of the reversal of a tube is that of the tube, longitude to longitude. -/
private theorem exists_exteriorHomeomorph_reversed {T : Circle × ℂ → SphereThree}
    (hT : IsTube (closedUnitTube T)) (hR : IsTube (closedUnitTube (T ∘ tubeReversal))) :
    ∃ (e : knotExterior (closedUnitTube (T ∘ tubeReversal)) ≃ₜ knotExterior (closedUnitTube T))
      (g : Torus ≃ₜ Torus),
      (∀ t, e (hR.isTubeFamily.boundaryTorus () t) = hT.isTubeFamily.boundaryTorus () (g t)) ∧
      g '' range (torusCurve 0 1) = range (torusCurve 0 1) := by
  let g : Torus ≃ₜ Torus := (Homeomorph.inv Circle).prodCongr (Homeomorph.inv Circle)
  have hgT : ∀ t, closedUnitTube (T ∘ tubeReversal) (boundaryMap t) =
      closedUnitTube T (boundaryMap (g t)) := fun t => by
    refine congrArg T (Prod.ext rfl ?_)
    exact (Circle.coe_inv_eq_conj t.2).symm
  have hext : knotExterior (closedUnitTube (T ∘ tubeReversal)) =
      knotExterior (closedUnitTube T) := by
    simp only [tubeExterior, iUnion_const]
    refine congrArg compl (Set.ext fun x => ⟨?_, ?_⟩) <;> rintro ⟨p, hp, rfl⟩ <;>
      exact ⟨(p.1⁻¹, ⟨(starRingEnd ℂ) p.2, mem_closedBall_zero_iff.2
        ((Complex.norm_conj _).trans_le (mem_closedBall_zero_iff.1 p.2.2))⟩),
        (Complex.norm_conj _).trans_lt hp, by simp [closedUnitTube, tubeReversal_apply]⟩
  refine ⟨Homeomorph.setCongr hext, g, fun t => Subtype.ext (hgT t), ?_⟩
  rw [← range_comp]
  refine Set.ext fun x => ⟨?_, ?_⟩ <;> rintro ⟨z, rfl⟩ <;>
    exact ⟨z⁻¹, by simp [g, torusCurve]⟩

/-- The exterior of an orientation-preserving Seifert-framed tame tube of a smooth knot is that of
any smooth Seifert-framed tube of the knot, longitude to longitude. -/
private theorem exists_longitudeHomeomorph {K : Set SphereThree} {τ : SolidTorus → SphereThree}
    (hτ : IsTube τ) (hτo : IsOrientationPreservingTube τ) (hτS : IsSeifertFramed τ)
    (hτK : tubeCore τ = K) {T : Circle × ℂ → SphereThree}
    (hT : IsSeifertFramedTube (ManifoldOrientation.sphere 3) K T)
    (hT' : IsTube (closedUnitTube T)) :
    ∃ (e : knotExterior τ ≃ₜ knotExterior (closedUnitTube T)) (g : Torus ≃ₜ Torus),
      (∀ t, e (hτ.isTubeFamily.boundaryTorus () t) = hT'.isTubeFamily.boundaryTorus () (g t)) ∧
      g '' range (torusCurve 0 1) = range (torusCurve 0 1) := by
  obtain ⟨R, hR, hR', e, he⟩ := hτ.exists_exteriorHomeomorph_smooth hτo hτS hτK hT
  rcases hR with rfl | rfl
  · exact ⟨e, Homeomorph.refl Torus, he, image_id _⟩
  obtain ⟨eR, g, heR, hg⟩ := exists_exteriorHomeomorph_reversed hT' hR'
  exact ⟨e.trans eR, g, fun t => by simp [he, heR], hg⟩

/-- Zero surgery on a smooth knot is the filling along the longitude of any orientation-preserving
Seifert-framed tube about it. -/
theorem IsZeroSurgery.isDehnSurgery_longitude {K : Knot} {N : Type*} [TopologicalSpace N]
    (hN : IsZeroSurgery K.1.sphereImage N) {τ : SolidTorus → SphereThree}
    (hτo : IsOrientationPreservingTube τ) (hτS : IsSeifertFramed τ)
    (hτK : tubeCore τ = K.1.sphereImage) :
    IsDehnSurgery τ (Slope.ofCoprime 0 1 isCoprime_one_right) N := by
  obtain ⟨σ, hσo, hσS, hσK, hN⟩ := hN
  obtain ⟨hτ, -⟩ := id hτS
  obtain ⟨hσ, -⟩ := id hσS
  obtain ⟨T, hT⟩ : ∃ T, IsSeifertFramedTube (ManifoldOrientation.sphere 3) K.1.sphereImage T :=
    Knot.exists_isSeifertFramedTube K
  have hT' : IsTube (closedUnitTube T) := ⟨T, hT.1.isOpenEmbedding, fun _ => rfl⟩
  have hz : ((0 : ℚ) : OnePoint ℚ) = if (1 : ℤ) = 0 then OnePoint.infty
      else ((((0 : ℤ) : ℚ) / (1 : ℤ) : ℚ) : OnePoint ℚ) := by simp
  rw [hz, Slope.ofRat_ite_eq_ofCoprime isCoprime_one_right] at hN
  obtain ⟨e, g, he, hg⟩ := exists_longitudeHomeomorph hσ hσo hσS hσK hT hT'
  obtain ⟨e', g', he', hg'⟩ := exists_longitudeHomeomorph hτ hτo hτS hτK hT hT'
  refine (hN.transfer_longitude hσ hT' e g he hg).transfer_longitude hT' hτ e'.symm g'.symm
    (fun t => e'.injective (by simp [he'])) ?_
  conv_lhs => rw [← hg', ← image_comp, Homeomorph.symm_comp_self, image_id]

/-- Zero surgery on a smooth knot is homeomorphic to a smooth surgery along any given smooth
Seifert-framed tube of the knot. -/
theorem IsZeroSurgery.exists_smoothModel_of_tube {K : Knot} {N : Type} [TopologicalSpace N]
    (hN : IsZeroSurgery K.1.sphereImage N) {T : Circle × ℂ → SphereThree}
    (hT : IsSeifertFramedTube (ManifoldOrientation.sphere 3) K.1.sphereImage T) :
    ∃ (N₀ : ClosedOrientedManifold 3) (σ : Circle × ℂ → N₀.carrier)
      (ψ : SphereThree → N₀.carrier),
      IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) N₀.orientation (fun _ : Unit => T)
        (fun _ => σ) ψ ∧
      Nonempty (N ≃ₜ N₀.carrier) := by
  obtain ⟨hTo, -⟩ := id hT
  have hTN : IsDehnSurgery (closedUnitTube T) (Slope.ofCoprime 0 1 isCoprime_one_right) N :=
    hN.isDehnSurgery_longitude hTo.isOrientationPreservingTube_restrict
      hT.isSeifertFramed_restrict.1 hT.isSeifertFramed_restrict.2
  have htubes : IsFramedLinkTubes (ManifoldOrientation.sphere 3) fun _ : Unit => T :=
    ⟨fun _ => (show coreCircle T = K.1.sphereImage from hTo.range_core).symm ▸ hTo,
      Subsingleton.pairwise, inferInstance⟩
  have : CompactSpace SphereThree :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)
  obtain ⟨N₀, σ, ψ, G⟩ := htubes.exists_isFramedSurgery
  exact ⟨N₀, σ (), ψ, G,
    IsDehnFilling.nonempty_homeomorph hTN.choose_spec G.isLinkSurgery.choose_spec⟩

/-- Zero surgery on a smooth knot is homeomorphic to a smooth surgery along a smooth Seifert-framed
tube of the knot. -/
theorem IsZeroSurgery.exists_smoothModel {K : Knot} {N : Type} [TopologicalSpace N]
    (hN : IsZeroSurgery K.1.sphereImage N) :
    ∃ (f : Circle × ℂ → SphereThree) (N₀ : ClosedOrientedManifold 3)
      (σ : Circle × ℂ → N₀.carrier) (ψ : SphereThree → N₀.carrier),
      IsSeifertFramedTube (ManifoldOrientation.sphere 3) K.1.sphereImage f ∧
      IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) N₀.orientation (fun _ : Unit => f)
        (fun _ => σ) ψ ∧
      Nonempty (N ≃ₜ N₀.carrier) := by
  obtain ⟨T, hT⟩ : ∃ T, IsSeifertFramedTube (ManifoldOrientation.sphere 3) K.1.sphereImage T :=
    Knot.exists_isSeifertFramedTube K
  obtain ⟨N₀, σ, ψ, G, hφ⟩ := hN.exists_smoothModel_of_tube hT
  exact ⟨T, N₀, σ, ψ, hT, G, hφ⟩

end Canon

end
