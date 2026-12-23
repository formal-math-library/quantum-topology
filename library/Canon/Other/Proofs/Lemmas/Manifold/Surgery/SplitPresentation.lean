import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Matrix
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HomologySphereDet
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyEasyDirection
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationUnique
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentedExistence

/-!
# Homology spheres have algebraically split presentations

Kirby equivalent framed links present one manifold, so the diagonal link to which blow-ups and
slides lead from any presentation of a homology sphere presents it too.

## Main results

* `Canon.ClosedOrientedManifold.IsPresentedBy.of_isKirbyEquivalent`
* `Canon.ClosedOrientedManifold.exists_isPresentedBy_diagonal_units`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.ClosedOrientedManifold

variable {M : ClosedOrientedManifold 3} {L L' : SpatialFramedLink}

/-- Kirby equivalent framed links present the same manifolds. -/
theorem IsPresentedBy.of_isKirbyEquivalent (h : M.IsPresentedBy L) (hK : L.IsKirbyEquivalent L') :
    M.IsPresentedBy L' := by
  obtain ⟨N, hN, e⟩ := h
  obtain ⟨Y, hY⟩ := L'.exists_isSurgeryPresentation
  obtain ⟨f, hf⟩ := SpatialFramedLink.IsKirbyEquivalent.exists_diffeomorph hK hN hY
  refine ⟨Y, hY, AreOrientedHomeomorphic.trans
    (AreOrientedHomeomorphic.symm ⟨f.toHomeomorph, ?_⟩) e⟩
  exact isTopologicallyOrientationPreserving_of_mdifferentiable (f.mdifferentiable (by simp)) hf

/-- An integral homology sphere is presented by an algebraically split link with framings `±1`. -/
theorem exists_isPresentedBy_diagonal_units (hM : IsIntegralHomologySphere M.carrier) :
    ∃ (L : SpatialFramedLink) (w : Fin L.numComponents → ℤ),
      (∀ i, w i = 1 ∨ w i = -1) ∧ L.linkingMatrix = Matrix.diagonal w ∧ M.IsPresentedBy L := by
  have : ConnectedSpace M.carrier := hM.connectedSpace
  obtain ⟨L₀, hL₀⟩ := M.exists_isPresentedBy
  obtain ⟨L, w, hK, hw, hdiag⟩ :=
    L₀.exists_isKirbyEquivalent_diagonal (hL₀.isUnit_det hM)
  exact ⟨L, w, fun i => Int.isUnit_iff.1 (hw i), hdiag, hL₀.of_isKirbyEquivalent hK⟩

end Canon.ClosedOrientedManifold

end
