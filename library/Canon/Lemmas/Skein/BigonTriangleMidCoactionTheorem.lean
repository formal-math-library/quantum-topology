/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonTriangleMidCoaction
import Canon.Lemmas.Skein.Cut.Theorem

/-!
# The coaction of the middle line of the model triangle exists

The stated skein module of the model triangle has a coaction of its middle line in the sense of
`Skein.BigonTriangle.IsMidCoaction`: the linear map to the tensor product of the stated skein
modules of the bigon and of the triangle which sends a stated tangle vertically transverse to the
middle line to the sum, over the states on the cut, of the tensor products of its two pieces.

The two halves of the triangle, charted over the half-plane, are a cut of the triangle along its
middle line (`Skein.BigonTriangle.isWallCut_halves`), so the cut theorem
(`Skein.IsWallCut.existsUnique_linearMap_finsum_lifts`) gives the linear state sum, and
`Skein.BigonTriangle.exists_isMidCoaction_of_cut` makes it the coaction.

## Main statements

* `Skein.BigonTriangle.exists_isMidCoaction`: the coaction of the middle line exists.
-/

open scoped TensorProduct

namespace Skein.BigonTriangle

/-- The coaction of the middle line of the model triangle exists. -/
theorem exists_isMidCoaction (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ Δ : StatedSkein orientation R r →ₗ[R]
      StatedSkein Bigon.orientation R r ⊗[R] StatedSkein orientation R r, IsMidCoaction R r Δ :=
  exists_isMidCoaction_of_cut R r isWallCut_halves.existsUnique_linearMap_finsum_lifts.exists

end Skein.BigonTriangle
