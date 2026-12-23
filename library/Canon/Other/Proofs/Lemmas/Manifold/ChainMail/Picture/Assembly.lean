import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.MapClass
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.PictureFraming
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.PictureLink
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.PictureTraced

/-!
# The chain mail placed in space

The picture of the dual handlebody puts its rings on a framed link that the chain-mail word
represents, with the tubes along the levels of the height.

## Main results

* `Canon.ChainMail.exists_placement`.
-/

noncomputable section

namespace Canon.ChainMail

open Set SlicedTangle

variable {V : Type} [DecidableEq V] [Fintype V] [Nontrivial V] {T : OrientedSingularManifold V}

/-- **A placement of the chain mail along a framed link of its word.** -/
theorem exists_placement {m : ℕ} (e : T.Simplex 1 ⊕ T.Simplex 2 ≃ Fin m) :
    ∃ L : SpatialFramedLink, (word T (e ∘ Sum.inl) (e ∘ Sum.inr) :
      SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.RepresentsFramed L ∧
        Nonempty (Placement T L) := by
  obtain ⟨L₀, hL⟩ := exists_pictureLink (T := T)
  have hproj := hL.isProjectionOf_word (e ∘ Sum.inl) (e ∘ Sum.inr)
  obtain ⟨comp, hW, tube, hcomp, htube, hheight, hlo, hhi, hblack⟩ :=
    hL.exists_tubes hproj.1.immersed
  exact ⟨_, ⟨L₀, hproj, hblack.symm⟩,
    ⟨{ map := ⟨pictureMap T, continuous_pictureMap⟩
       injective := pictureMap_injective
       oriented := pictureMap_oriented
       comp := comp
       range_curve := hcomp
       tube := tube
       hasTubeFramings := htube
       tube_height := hheight
       mem_lowSet_iff := hlo
       mem_highSet_iff := hhi }⟩⟩

end Canon.ChainMail

end
