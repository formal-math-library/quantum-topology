/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonCoproductTheorem

/-!
# The coproduct of the bigon is unique

Two algebra homomorphisms that are coproducts of the bigon in the sense of
`Skein.Bigon.IsCoproduct` are equal: every isotopy class of stated tangles of the strip has a
representative transverse to the middle line (`Skein.KRel.exists_isWallTransverse_class`), on
which both are the state sum, and these classes span the stated skein algebra.  With the
existence of the coproduct (`Skein.Bigon.exists_isCoproduct`) there is exactly one coproduct,
over every commutative ring and for every parameter, and no isomorphism with `O_{q²}(SL(2))` is
needed for it.

## Main statements

* `Skein.Bigon.IsCoproduct.eq`: two coproducts of the bigon are equal.
* `Skein.Bigon.existsUnique_isCoproduct`: the bigon has exactly one coproduct.
-/

open scoped Manifold TensorProduct
open Set

namespace Skein.Bigon

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- **The coproduct of the bigon is unique.**  Two coproducts agree on the class of every stated
tangle that is transverse to the middle line, and every isotopy class has such a
representative. -/
theorem IsCoproduct.eq
    {Δ Δ' : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r}
    (hΔ : IsCoproduct R r Δ) (hΔ' : IsCoproduct R r Δ') : Δ = Δ' := by
  refine StatedSkein.algHom_ext orientation R r fun T => ?_
  obtain ⟨T', hT', e⟩ := KRel.exists_isWallTransverse_class (by simp) orientation
    isWallCurve_midLine (Quot.mk _ T)
  have hmk : StatedSkein.mk orientation R r T = StatedSkein.mk orientation R r T' := by
    rw [StatedSkein.mk, StatedSkein.mk, e]
  have hv := (isWallTransverse_midLine_iff T').1 hT'
  rw [hmk, hΔ.apply_mk hv, hΔ'.apply_mk hv]

/-- **The bigon has exactly one coproduct**, over every commutative ring and for every
parameter. -/
theorem existsUnique_isCoproduct (R : Type*) [CommRing R] (r : Rˣ) :
    ∃! Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r,
      IsCoproduct R r Δ := by
  obtain ⟨Δ, hΔ⟩ := exists_isCoproduct R r
  exact ⟨Δ, hΔ, fun _ h => h.eq hΔ⟩

end Skein.Bigon
