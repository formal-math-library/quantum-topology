import Canon.Other.Proofs.Lemmas.CharacterVariety.APolynomial.Isotopy
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Compact
import Canon.Other.Proofs.Lemmas.Knot.Tube.Image
import Canon.Other.Proofs.Manifold.SmoothTube

/-!
# Smooth tubes carried along isotopies

An orientation-preserving diffeomorphism of the three-sphere carries the knot image of one of two
isotopic links onto the other, and smooth, orientation-preserving, Seifert-framed tubes to tubes
of the same kind with homeomorphic exteriors.

## Main results

* `Canon.IsSmoothTube.diffeomorph_comp`
* `Canon.Link.IsIsotopicUnoriented.exists_diffeomorph`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

/-- A diffeomorphism of the sphere carries smooth tubes to smooth tubes. -/
theorem IsSmoothTube.diffeomorph_comp {τ : SolidTorus → SphereThree} (hτ : IsSmoothTube τ)
    (g : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree) : IsSmoothTube (g ∘ τ) := by
  obtain ⟨f, hf, hfs, hfi, hfτ⟩ := hτ
  refine ⟨g ∘ f, g.toHomeomorph.isOpenEmbedding.comp hf, g.contMDiff.comp hfs, fun p => ?_,
    fun x => congrArg g (hfτ x)⟩
  rw [mfderiv_comp p (g.contMDiff.mdifferentiableAt (by simp))
    (hfs.mdifferentiableAt (by simp))]
  exact (g.mfderivToContinuousLinearEquiv (by simp) (f p)).injective.comp (hfi p)

/-- The tubes of the image under a homeomorphism have homeomorphic exteriors, compatibly with
the boundary tori. -/
theorem IsTube.exists_exteriorHomeomorph {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    (h : SphereThree ≃ₜ SphereThree) :
    ∃ e : knotExterior τ ≃ₜ knotExterior (h ∘ τ), ∀ x,
      e (hτ.isTubeFamily.boundaryTorus () x) =
        (hτ.homeomorph_comp h).isTubeFamily.boundaryTorus () x := by
  have hmem : ∀ x, x ∈ knotExterior τ ↔ h x ∈ knotExterior (h ∘ τ) := fun x => by
    simp only [tubeExterior, iUnion_const, image_comp, mem_compl_iff, h.injective.mem_set_image]
  exact ⟨h.subtype hmem, fun x => Subtype.ext rfl⟩

/-- Links that are isotopic up to direction differ by an orientation-preserving diffeomorphism of
the sphere. -/
theorem Link.IsIsotopicUnoriented.exists_diffeomorph {L L' : Link}
    (h : L.IsIsotopicUnoriented L') :
    ∃ g : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree,
      IsOrientationPreservingEmbedding (fun q : (univ : Set SphereThree) => g q) ∧
        g '' L.sphereImage = L'.sphereImage := by
  obtain ⟨r, e, ψ, g, H⟩ := h
  obtain ⟨φ, hφ, hφψ⟩ := ψ.exists_compactEnd_eqOn (L.reverseComponents r).isCompact_image
  let Φ : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree :=
    { toEquiv := φ.sphereHomeomorph.toEquiv
      contMDiff_toFun := AmbientIsotopy.contMDiff_sphereHomeomorph hφ
      contMDiff_invFun := (AmbientIsotopy.contMDiff_sphereHomeomorph
        (AmbientIsotopy.compactEnd_symm hφ)).congr fun _ => rfl }
  refine ⟨Φ, φ.isOrientationPreservingEmbedding_sphereHomeomorph, ?_⟩
  rw [← Link.sphereImage_reverseComponents L r, Link.sphereImage, Link.sphereImage,
    ← Link.image_eq_of_isotopy e ψ g H, image_image, image_image]
  exact image_congr fun p hp => (AmbientIsotopy.sphereHomeomorph_toSphereThree φ p).trans
    (congrArg _ ((hφψ.filter_mono (nhds_le_nhdsSet hp)).self_of_nhds))

end Canon

end
