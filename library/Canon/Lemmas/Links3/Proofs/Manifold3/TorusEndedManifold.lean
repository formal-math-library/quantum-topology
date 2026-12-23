import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Basic
import Canon.Published3.Manifold3.TorusEnds

/-!
# Oriented 3-manifolds with torus ends

## Main results

* `Published3.Links.TorusEnds.equiv`: the manifolds `SeibergWitten.TorsionSide.TorusManifold` are
  the manifolds `Published3.TorusEndedManifold` with numbered ends.
-/

noncomputable section

namespace Published3.Links.TorusEnds

open SeibergWitten.TorsionSide Set
open scoped Manifold ContDiff

/-- **Oriented 3-manifolds with torus ends**, compact outside them, are the same as the official
ones with numbered ends. -/
def equiv : TorusManifold ≃ Σ n : ℕ, TorusEndedManifold.{0} (Fin n) where
  toFun E := ⟨E.numEnds,
    { carrier := E.carrier
      orientation := E.orientation
      finite_ends := inferInstance
      torusEnd := fun i => E.torusEnd i
      injective_torusEnd := fun i j p q h => by
        by_cases hij : i = j
        · subst hij
          exact ⟨rfl, (E.isOpenEmbedding_torusEnd i).injective h⟩
        · exact absurd ⟨q, h.symm⟩ (disjoint_left.1 (E.disjoint_torusEnd hij) ⟨p, rfl⟩)
      isLocalDiffeomorph_torusEnd := E.isLocalDiffeomorph_torusEnd
      isClosed_image_torusEnd := E.isClosed_image_torusEnd
      isCompact_compl := E.isCompact_compl }⟩
  invFun N :=
    { carrier := N.2.carrier
      orientation := N.2.orientation
      numEnds := N.1
      torusEnd := fun i =>
        ⟨N.2.torusEnd i, (N.2.isLocalDiffeomorph_torusEnd i).contMDiff.continuous⟩
      isOpenEmbedding_torusEnd := fun i =>
        (N.2.isLocalDiffeomorph_torusEnd i).isLocalHomeomorph.isOpenEmbedding_of_injective
          fun p q h => (N.2.injective_torusEnd i i p q h).2
      isLocalDiffeomorph_torusEnd := N.2.isLocalDiffeomorph_torusEnd
      disjoint_torusEnd := fun i j hij => disjoint_left.2 fun x ⟨p, hp⟩ ⟨q, hq⟩ =>
        hij (N.2.injective_torusEnd i j p q (hp.trans hq.symm)).1
      isClosed_image_torusEnd := N.2.isClosed_image_torusEnd
      isCompact_compl := N.2.isCompact_compl }
  left_inv _ := rfl
  right_inv _ := rfl

end Published3.Links.TorusEnds
