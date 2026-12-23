import Canon.Other.Proofs.Knot.KnotType
import Canon.Other.Proofs.Lemmas.CharacterVariety.APolynomial.Isotopy
import Canon.Other.Proofs.Lemmas.Knot.Tube.BoundarySlopeTransport
import Canon.Other.Proofs.Lemmas.Knot.Tube.Image

/-!
# Boundary slopes under ambient isotopy

An orientation-preserving homeomorphism of the three-sphere carries tubes, exteriors and essential
surfaces along, so isotopic knots have the same boundary slopes.
-/

noncomputable section

open Set Topology

namespace Canon

/-- An orientation-preserving homeomorphism of the sphere carries boundary slopes of a knot to
boundary slopes of its image. -/
theorem boundarySlopes_subset_of_homeomorph (K : Set SphereThree)
    (h : SphereThree ≃ₜ SphereThree)
    (hh : IsOrientationPreservingEmbedding fun q : (Set.univ : Set SphereThree) => h q) :
    boundarySlopes K ⊆ boundarySlopes (h '' K) := by
  rintro r ⟨τ, hτ, ho, hn, rfl, S, hS⟩
  have hmem : ∀ x, x ∈ knotExterior τ ↔ h x ∈ knotExterior (h ∘ τ) := fun x => by
    simp only [tubeExterior, iUnion_const, image_comp, mem_compl_iff, h.injective.mem_set_image]
  exact ⟨h ∘ τ, hτ.homeomorph_comp h, ho.homeomorph_comp hh, hn.homeomorph_comp h,
    tubeCore_homeomorph_comp τ h, _, hS.image (hτ.homeomorph_comp h) (h.subtype hmem)
      (ψ := Homeomorph.refl Torus) (fun C hC => by simpa using hC) fun t => Subtype.ext rfl⟩

/-- The image of a knot under an ambient isotopy has the same boundary slopes. -/
theorem boundarySlopes_sphereImage_subset {L L' : Link} (h : L.IsIsotopic L') :
    boundarySlopes L.sphereImage ⊆ boundarySlopes L'.sphereImage := by
  obtain ⟨e, ψ, g, H⟩ := h
  have himg : ψ.sphereHomeomorph '' L.sphereImage = L'.sphereImage := by
    rw [Link.sphereImage, Link.sphereImage, ← Link.image_eq_of_isotopy e ψ g H, Set.image_image,
      Set.image_image]
    simp [AmbientIsotopy.sphereHomeomorph_toSphereThree]
  exact himg ▸ boundarySlopes_subset_of_homeomorph _ ψ.sphereHomeomorph
    ψ.isOrientationPreservingEmbedding_sphereHomeomorph

/-- Isotopic knots have the same boundary slopes. -/
theorem boundarySlopes_eq_of_isIsotopic {L L' : Link} (h : L.IsIsotopic L') :
    boundarySlopes L.sphereImage = boundarySlopes L'.sphereImage :=
  (boundarySlopes_sphereImage_subset h).antisymm (boundarySlopes_sphereImage_subset h.symm)

/-- Knots that are isotopic up to direction have the same boundary slopes. -/
theorem boundarySlopes_eq_of_isIsotopicUnoriented {L L' : Link} (h : L.IsIsotopicUnoriented L') :
    boundarySlopes L.sphereImage = boundarySlopes L'.sphereImage := by
  obtain ⟨r, hr⟩ := h
  exact Link.sphereImage_reverseComponents L r ▸ boundarySlopes_eq_of_isIsotopic hr

end Canon

end
