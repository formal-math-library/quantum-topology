/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StatementNotions.PLBlobs.Parts
import Canon.Lemmas.StatementNotions.PLBlobs.Whole

/-!
# The balls that represent a blob

A blob is a ball with a map, up to reparametrisation.  The ball and the map of a blob are one of its
representatives, and each other representative differs from it by exactly one homeomorphism.

## Main results

* `PLBlob.Blob.existsUnique_of_isPart`: the blob of a ball with a map.
-/

namespace PLBlob.Blob

open PLTopology

variable {k : ℕ} {X D : Manifold (k + 1)} {p : D → X}

/-- **Representatives of a blob**: every ball `D` that is a part of `X`, with its map `p`, represents
exactly one blob, and exactly one homeomorphism takes the ball and the map of this blob to it. -/
theorem existsUnique_of_isPart (hD : D.IsBall) (hp : IsPart p) :
    ∃! b : Blob X, ∃! e : b.ball.Homeo D, p ∘ e = b.map := by
  obtain ⟨b, e, he⟩ := exists_of_isPart hD hp
  refine ⟨b, ⟨e, he, fun e' he' => ?_⟩, fun b' ⟨e', he', _⟩ => ?_⟩
  · exact DFunLike.coe_injective (hp.eq_of_comp_eq
      ⟨_, .homeo e', GluingSequence.hasPart_homeo _ _⟩ e.isPL.continuous (he'.trans he.symm))
  · exact Quotient.out_equiv_out.1 ⟨e'.trans e.symm, funext fun x => (congrFun he _).symm.trans
      ((congrArg p (e.apply_symm_apply _)).trans (congrFun he' x))⟩

end PLBlob.Blob
