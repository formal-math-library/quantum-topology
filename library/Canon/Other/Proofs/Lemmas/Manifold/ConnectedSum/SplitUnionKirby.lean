import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.SplitUnion
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Unique
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyEasyDirection
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem

/-!
# Split unions of Kirby equivalent framed links

Split unions present connected sums, which depend only on the summands, so by Kirby's theorem
split unions of Kirby equivalent framed links are Kirby equivalent.

## Main results

* `Canon.SpatialFramedLink.IsSplitUnion.isKirbyEquivalent`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.SpatialFramedLink

/-- Split unions of Kirby equivalent framed links are Kirby equivalent. -/
theorem IsSplitUnion.isKirbyEquivalent {A B L A' B' L' : SpatialFramedLink}
    (h : A.IsSplitUnion B L) (h' : A'.IsSplitUnion B' L') (hA : A.IsKirbyEquivalent A')
    (hB : B.IsKirbyEquivalent B') : L.IsKirbyEquivalent L' := by
  obtain ⟨P, hP⟩ := A.exists_isSurgeryPresentation
  obtain ⟨Q, hQ⟩ := B.exists_isSurgeryPresentation
  obtain ⟨P', hP'⟩ := A'.exists_isSurgeryPresentation
  obtain ⟨Q', hQ'⟩ := B'.exists_isSurgeryPresentation
  obtain ⟨X, G, hX, hL, hXG⟩ := h.exists_presented_connectedSum hP hQ
  obtain ⟨X', G', hX', hL', hXG'⟩ := h'.exists_presented_connectedSum hP' hQ'
  obtain ⟨f, hf⟩ := hA.exists_diffeomorph hP hP'
  obtain ⟨g, hg⟩ := hB.exists_diffeomorph hQ hQ'
  obtain ⟨k, hk⟩ := hX.exists_diffeomorph (by norm_num) hX' hf hg
  exact (hL.areOrientedHomeomorphic_iff_isKirbyEquivalent hL').1
    ((hXG.symm.trans ⟨k.toHomeomorph, isTopologicallyOrientationPreserving_of_mdifferentiable
      (k.mdifferentiable (by simp)) hk⟩).trans hXG')

end Canon.SpatialFramedLink

end
