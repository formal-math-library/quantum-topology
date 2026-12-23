/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonCoproductOfCut
import Canon.Lemmas.Skein.BigonHalvesWallCut
import Canon.Lemmas.Skein.Cut.Theorem

/-!
# The coproduct of the bigon exists

The stated skein algebra of the bigon has a coproduct in the sense of `Skein.Bigon.IsCoproduct`:
the algebra map to the tensor square which sends a stated tangle transverse to the middle line
to the sum, over the states on the cut, of the two halves.

The two halves of the strip are a cut of the strip along its middle line
(`Skein.Bigon.isWallCut_halves`), so the cut theorem
(`Skein.IsWallCut.existsUnique_linearMap_finsum_lifts`) gives the linear state sum, and
`Skein.Bigon.exists_isCoproduct_of_cut` makes it the coproduct.

## Main statements

* `Skein.Bigon.exists_isCoproduct`: the coproduct of the bigon exists.
-/

open scoped TensorProduct

namespace Skein.Bigon

/-- The coproduct of the bigon exists. -/
theorem exists_isCoproduct (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r,
      IsCoproduct R r Δ :=
  exists_isCoproduct_of_cut R r isWallCut_halves.existsUnique_linearMap_finsum_lifts.exists

end Skein.Bigon
