import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold

/-!
# Presentations of one manifold are Kirby equivalent

By Kirby's theorem the framed links that present a given manifold form one class of the calculus.
-/

namespace Canon.ClosedOrientedManifold

variable {M : ClosedOrientedManifold 3} {L L' : SpatialFramedLink}

/-- The presentations of one manifold are Kirby equivalent. -/
theorem IsPresentedBy.isKirbyEquivalent (h : M.IsPresentedBy L) (h' : M.IsPresentedBy L') :
    L.IsKirbyEquivalent L' :=
  let ⟨_, hN, e⟩ := h
  let ⟨_, hN', e'⟩ := h'
  (hN.areOrientedHomeomorphic_iff_isKirbyEquivalent hN').1 (e.trans e'.symm)

end Canon.ClosedOrientedManifold
