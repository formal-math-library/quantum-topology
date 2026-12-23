/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonComultiplication
import Canon.Lemmas.Skein.BigonCoproductTheorem

/-!
# The comultiplication of the bigon exists

The coproduct of the bigon, which the cut theorem gives with values in the tensor product indexed
by the two halves (`Skein.Bigon.exists_isCoproduct`), read in the tensor product of two factors,
is a comultiplication of the stated skein algebra of the bigon in the sense of
`Skein.Bigon.IsComultiplication`.

## Main statements

* `Skein.Bigon.exists_isComultiplication`: the comultiplication of the bigon exists, over every
  commutative ring and for every parameter.
-/

open scoped TensorProduct

namespace Skein.Bigon

/-- The comultiplication of the stated skein algebra of the bigon exists: it is the coproduct
of the cut theorem, read in the tensor product of two factors. -/
theorem exists_isComultiplication (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ Δ : StatedSkein orientation R r →ₐ[R]
        StatedSkein orientation R r ⊗[R] StatedSkein orientation R r,
      IsComultiplication R r Δ := by
  obtain ⟨Δ₀, h⟩ := exists_isCoproduct R r
  let e := AlgEquiv.ofBijective (IsComultiplication.pair R (StatedSkein orientation R r))
    IsComultiplication.pair_bijective
  refine ⟨(e.symm : _ →ₐ[R] _).comp Δ₀, ?_⟩
  have he : (IsComultiplication.pair R (StatedSkein orientation R r)).comp
      ((e.symm : _ →ₐ[R] _).comp Δ₀) = Δ₀ := by
    ext x
    exact e.apply_symm_apply (Δ₀ x)
  rw [IsComultiplication, he]
  exact h

end Skein.Bigon
