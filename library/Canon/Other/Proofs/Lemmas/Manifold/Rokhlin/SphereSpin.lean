import Canon.Other.Proofs.KnotPolynomial.KauffmanSkeinModule
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.FlatResidue
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SublinkOfSpin
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SumDefs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EmptyLink

/-!
# The spin structures of the three-sphere

The empty link presents every spin structure of the three-sphere, with residue zero.

## Main results

* `Canon.SpatialFramedLink.exists_presentsSpin_sphere`.
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon.SpatialFramedLink

/-- The empty link presents every spin structure of the three-sphere with residue zero. -/
theorem exists_presentsSpin_sphere
    (s : ManifoldSpinStructure orientedSphereThree.orientation 3) :
    ∃ (G : SpatialFramedLink) (C : Finset (Fin G.numComponents)), G.PresentsSpin C s ∧
      G.HasRokhlinResidue C 0 ∧ G.IsFlat := by
  have h : (flatUnlink 0).numComponents = 0 := rfl
  have : IsEmpty (Fin (flatUnlink 0).numComponents) := by rw [h]; infer_instance
  have hτ : (flatUnlink 0).toLink.HasTubeFramings isEmptyElim (flatUnlink 0).framingNumber :=
    ⟨Link.isOpenTubeFamily_of_numComponents_eq_zero h _, fun i => isEmptyElim i⟩
  have g : (flatUnlink 0).toLink.IsSurgeryGluing orientedSphereThree.orientation isEmptyElim id
      isEmptyElim :=
    Link.isSurgeryGluing_id_of_numComponents_eq_zero h _ _
  obtain ⟨C, -, hC⟩ := exists_sublink hτ g s
  have hflat := isFlat_of_numComponents_eq_zero h
  exact ⟨flatUnlink 0, C, ⟨_, _, _, hτ, g, hC⟩, hflat.2 C, hflat⟩

end Canon.SpatialFramedLink

end
