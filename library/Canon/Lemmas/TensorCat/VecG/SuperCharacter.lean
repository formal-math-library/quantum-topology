/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Super vector spaces times the lines of a ring with an additive character

For a ring `R` with an additive character `ψ`, the form `ψ (b * b')` is a braiding of `R`-graded
vector spaces.  Its product with super vector spaces has only the super vector spaces as transparent
objects when `ψ` is primitive and `2` is invertible in `R`, so there is such a category for every
odd prime `p`, with `2 * p` lines.

* `TensorCat.VecG.sVecCharCocycle ψ`: the braiding of the product.
* `TensorCat.VecG.essImage_sVecToSVecChar`: its transparent objects.
-/

universe u

namespace TensorCat.VecG

open groupCohomology

variable {k : Type u} [CommRing k] {R : Type*} [CommRing R] (ψ : AddChar R kˣ)

/-- The abelian 3-cocycle on `ℤ/2 × R` with trivial associator and braiding
`(-1)^(a a') ψ(b b')` on the pair `(a, b)`, `(a', b')`. -/
def sVecCharCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × R)) kˣ :=
  mulAbelianCocycles₃.ofBicharacter
    (fun x y => zsign k (x.toAdd.1 * y.toAdd.1) * ψ (x.toAdd.2 * y.toAdd.2))
    (fun x y z => by
      rw [toAdd_mul, Prod.fst_add, Prod.snd_add, add_mul, add_mul, zsign_add, ψ.map_add_eq_mul,
        mul_mul_mul_comm])
    (fun x y z => by
      rw [toAdd_mul, Prod.fst_add, Prod.snd_add, mul_add, mul_add, zsign_add, ψ.map_add_eq_mul,
        mul_mul_mul_comm])

/-- The double braiding of two lines. -/
theorem sVecCharCocycle_pairing (x y : Multiplicative (ZMod 2 × R)) :
    (sVecCharCocycle ψ).1.2 x y * (sVecCharCocycle ψ).1.2 y x =
      ψ (2 * x.toAdd.2 * y.toAdd.2) := by
  change zsign k (x.toAdd.1 * y.toAdd.1) * ψ (x.toAdd.2 * y.toAdd.2) *
    (zsign k (y.toAdd.1 * x.toAdd.1) * ψ (y.toAdd.2 * x.toAdd.2)) = _
  rw [mul_mul_mul_comm, ← zsign_add, mul_comm y.toAdd.1, CharTwo.add_self_eq_zero, zsign_zero,
    one_mul, ← ψ.map_add_eq_mul]
  ring_nf

/-- The embedding of super vector spaces as the first factor. -/
def sVecToSVecChar : AbelianCocycleHom (sVecCocycle k) (sVecCharCocycle ψ) where
  toMonoidHom := AddMonoidHom.toMultiplicative (AddMonoidHom.inl (ZMod 2) R)
  map_cocycle _ _ _ := rfl
  map_braid a b := by
    change zsign k (a.toAdd * b.toAdd) * ψ (0 * 0) = zsign k (a.toAdd * b.toAdd)
    rw [mul_zero, ψ.map_zero_eq_one, mul_one]

/-- The embedding of super vector spaces is full. -/
theorem pushforward_sVecToSVecChar_full : (pushforward (sVecToSVecChar ψ).toCocycleHom).Full :=
  pushforward_full _ fun _ _ h =>
    Multiplicative.toAdd.injective
      (congrArg (fun x : Multiplicative (ZMod 2 × R) => x.toAdd.1) h)

/-- The transparent objects are the super vector spaces when the character is primitive and `2` is
invertible. -/
theorem essImage_sVecToSVecChar [Nontrivial k] (hψ : ψ.IsPrimitive) (h2 : IsUnit (2 : R)) :
    (pushforward (sVecToSVecChar ψ).toCocycleHom).essImage =
      mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle (sVecCharCocycle ψ))) := by
  ext X
  rw [essImage_pushforward_iff, mugerCenter_iff]
  refine forall_congr' fun i => ⟨?_, fun h => ?_⟩
  · rintro ⟨a, ha⟩ g
    rw [← ha, sVecCharCocycle_pairing]
    change ψ (2 * 0 * _) = 1
    rw [mul_zero, zero_mul, ψ.map_zero_eq_one]
  · have h₀ : (X.deg i).toAdd.2 = 0 := by
      by_contra hx
      refine hψ (a := 2 * (X.deg i).toAdd.2) (fun h₀ => hx (h2.mul_right_eq_zero.1 h₀)) ?_
      ext r
      have := h (Multiplicative.ofAdd (0, r))
      rw [sVecCharCocycle_pairing] at this
      rw [AddChar.mulShift_apply, AddChar.one_apply, ← this]
      rfl
    exact ⟨Multiplicative.ofAdd (X.deg i).toAdd.1,
      Multiplicative.toAdd.injective (Prod.ext rfl h₀.symm)⟩

end TensorCat.VecG
