import Canon.Other.Proofs.Knot.Families.FigureEight
import Canon.Other.Proofs.Lemmas.Braid.CodeSoundness
import Canon.Other.Proofs.Lemmas.Knot.KnotDiagramOrientation
import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Knot.TubularNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Certificate.Core
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Certificate.Drilled
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Certificate.DrilledPath
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Certificate.DrilledTable
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Certificate.Subdivided
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Covolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.SphereTriangulation
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Quotient
import Canon.Other.Proofs.Manifold.Hyperbolic.Knot

/-!
# The complement of the figure-eight knot

The complement of a figure-eight knot is the quotient of hyperbolic space by the figure-eight
group, so the knot is hyperbolic, of volume twice that of the regular ideal tetrahedron.
-/

noncomputable section

namespace Canon.UpperHalfSpace3.FigureEight

open FacetComplex Certificate KnotExample

/-- The complement of the standard figure eight is the orbit space of the figure-eight group. -/
theorem nonempty_eightKnot_compl_homeomorph :
    Nonempty (↥(eightKnot.sphereImage)ᶜ ≃ₜ OrbitSpace) := by
  obtain ⟨a⟩ := nonempty_homeomorph_eightKnot_compl
  obtain ⟨b⟩ :=
    (isPairHomeomorphic_subdivided.trans isPairHomeomorphic_core).nonempty_homeomorph_diff
  obtain ⟨c⟩ := nonempty_homeomorph_coneOff canConeOff_knot
  obtain ⟨d⟩ := isPairHomeomorphic_drilledPath.nonempty_homeomorph_diff
  obtain ⟨s⟩ := GluedTetrahedra.nonempty_homeomorph_of_checkFacets checkFacets_drilledTable
  obtain ⟨m⟩ := GluedTetrahedra.nonempty_homeomorph_of_checkMoves checkMoves_drilledTable
  obtain ⟨t⟩ := nonempty_homeomorph_tileTable
  have hcone := Set.Subset.antisymm
    (realization_subset_of_coversFaces (N := 192) coversFaces_drilledFacets.2)
    (realization_subset_of_coversFaces coversFaces_drilledFacets.1)
  rw [hcone] at c
  exact ⟨(((((a.symm.trans b.symm).trans c.symm).trans d.symm).trans s).trans m).trans t⟩

/-- The complement of every figure-eight knot is the orbit space of the figure-eight group. -/
theorem nonempty_isFigureEight_compl_homeomorph {K : Knot} (hK : K.1.IsFigureEight) :
    Nonempty (↥(K.1.sphereImage)ᶜ ≃ₜ OrbitSpace) := by
  have himage : ∀ L : Link, LinkDiagram.figureEight.Represents L →
      Nonempty (↥(L.sphereImage)ᶜ ≃ₜ OrbitSpace) := fun L hL => by
    obtain ⟨h, -, himg⟩ :=
      (hL.isIsotopic
        KnotExample.figureEight_isProjectionOf.represents).areAmbientIsotopic_sphereImage
    obtain ⟨e⟩ := nonempty_eightKnot_compl_homeomorph
    exact ⟨(h.subtype fun x => by
      rw [← himg, Set.mem_compl_iff, Set.mem_compl_iff, h.injective.mem_set_image]).trans e⟩
  rcases hK.represents_or_represents_reverse K.2 (UnorientedDiagram.isIso_refl _) with h | h
  · exact himage _ h
  · have := himage _ h
    rwa [show K.1.reverse.sphereImage = K.1.sphereImage from
      Link.sphereImage_reverseComponents _ _] at this

/-- The complement of a figure-eight knot has volume twice that of the regular ideal
tetrahedron, `6 Λ(π/3)`. -/
theorem hasHyperbolicVolume_isFigureEight {K : Knot} (hK : K.1.IsFigureEight) :
    HasHyperbolicVolume ↥(K.1.sphereImage)ᶜ (2 * regularIdealTetrahedronVolume) :=
  (nonempty_isFigureEight_compl_homeomorph hK).elim fun e =>
    hasHyperbolicVolume_quotient.congr e.symm

/-- A figure-eight knot is hyperbolic. -/
theorem isHyperbolicKnot_isFigureEight {K : Knot} (hK : K.1.IsFigureEight) :
    IsHyperbolicKnot K.1.sphereImage :=
  ⟨K.2.isTameKnot_sphereImage, _, hasHyperbolicVolume_isFigureEight hK⟩

end Canon.UpperHalfSpace3.FigureEight
