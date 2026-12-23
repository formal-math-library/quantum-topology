import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.EqualGenus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGenus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Setting
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SurfaceType

/-!
# The genus of a middle surface

The middle surface of a flow with one source and one sink has as genus the number of saddles of
index one, and there are equally many saddles of index two.

## Main results

* `HeegaardFlow.MiddleSurface.isSurfaceOfType`;
* `HeegaardFlow.MiddleSurface.card_zeros_two`.
-/

noncomputable section

open Function
open scoped Manifold ContDiff

namespace Canon.HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

include m in
/-- There are as many saddles of index two as of index one. -/
theorem card_zeros_two : (H.zeros 2).card = (H.zeros 1).card := by
  refine m.card_zeros_two_eq fun n x y hx hy => ?_
  obtain ⟨T, hT, h⟩ := exists_isTwistGenerated_image_eq m.surface.orientation hx hy
  exact ⟨T, hT.contMDiff.continuous, hT.bijective, h⟩

/-- The genus of the middle surface is the number of saddles of index one. -/
theorem isSurfaceOfType : IsSurfaceOfType (H.zeros 1).card 0 m.surface.carrier := by
  have := m.connectedSpace
  obtain ⟨B⟩ := m.nonempty_saddleBands
  obtain ⟨e, -⟩ := (B.cutVertex (Fintype.equivFinOfCardEq
    (Fintype.card_coe (H.zeros 1))).symm).exists_diffeomorph_standardSurface
  exact (StandardSurface.isSurfaceOfType _).of_homeomorph e.toHomeomorph.symm

end Canon.HeegaardFlow.MiddleSurface
