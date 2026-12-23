/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonComultiplication
import Canon.Lemmas.Skein.BigonEndWeightArcs

/-!
# What a comultiplication of the bigon cannot be

Over a ring with `3 = 0` and for a unit `r` with `r² = -1` the end weights of the strip are
linear forms on the stated skein module of the bigon, with the values `r⁻¹ (s - t)` and `s + t`
on the single arc with the states `s`, `t` (`Skein.Bigon.endWeightForm_one_one_arcs`,
`Skein.Bigon.endWeightForm_one_neg_one_arcs`).  Their products tell
tensors of single arcs apart in the tensor square, with no knowledge of the structure of the
algebra.  So, with no isomorphism assumed:

## Main statements

* `Skein.Bigon.not_isComultiplication_includeLeft_of_three`: the homomorphism `x ↦ x ⊗ 1` is not
  a comultiplication.
* `Skein.Bigon.IsComultiplication.not_comm_of_three`: a comultiplication followed by the
  exchange of the two factors is not a comultiplication.
-/

open scoped Manifold TensorProduct
open Set

namespace Skein

namespace Bigon

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- **Not every homomorphism is a comultiplication.**  Over a non-trivial ring with `3 = 0` and
for a unit `r` with `r² = -1`, the homomorphism `x ↦ x ⊗ 1` is not a comultiplication of the
stated skein algebra of the bigon: it sends `α₊₋` to `α₊₋ ⊗ 1`, a comultiplication sends it to
`α₊₊ ⊗ α₊₋ + α₊₋ ⊗ α₋₋`, and the end weight for equal signs of the two edges, applied to both
factors, has the values `(2 r⁻¹) · 1` and `0` on them. -/
theorem not_isComultiplication_includeLeft_of_three [Nontrivial R] (h3 : (3 : R) = 0)
    (hr : (r : R) ^ 2 = -1) :
    ¬ IsComultiplication R r (Algebra.TensorProduct.includeLeft :
      StatedSkein orientation R r →ₐ[R]
        StatedSkein orientation R r ⊗[R] StatedSkein orientation R r) := by
  intro h
  have h1 := h.apply_arcs_single 1 (-1)
  rw [Algebra.TensorProduct.includeLeft_apply] at h1
  have h2 := congrArg ((LinearMap.mul' R R).comp
    (TensorProduct.map (endWeightForm orientation 1 1 h3 hr)
      (endWeightForm orientation 1 1 h3 hr))) h1
  simp only [LinearMap.comp_apply, map_add, TensorProduct.map_tmul, LinearMap.mul'_apply,
    endWeightForm_one, endWeightForm_one_one_arcs, Units.val_one, Units.val_neg, Int.cast_one,
    Int.cast_neg, sub_self, mul_zero, zero_mul, add_zero, mul_one] at h2
  have h4 : ((r⁻¹ : Rˣ) : R) = 0 := by linear_combination ((r⁻¹ : Rˣ) : R) * h3 - h2
  exact (r⁻¹).isUnit.ne_zero h4

/-- **The order of the two halves matters.**  Over a non-trivial ring with `3 = 0` and for a
unit `r` with `r² = -1`, a comultiplication of the stated skein algebra of the bigon followed by
the exchange of the two tensor factors is not a comultiplication: it sends `α₊₋` to
`α₊₋ ⊗ α₊₊ + α₋₋ ⊗ α₊₋`, a comultiplication sends it to `α₊₊ ⊗ α₊₋ + α₊₋ ⊗ α₋₋`, and the end
weight for equal signs on the first factor times the end weight for opposite signs on the
second has the values `4 r⁻¹` and `-4 r⁻¹` on them. -/
theorem IsComultiplication.not_comm_of_three [Nontrivial R] (h3 : (3 : R) = 0)
    (hr : (r : R) ^ 2 = -1)
    {Δ : StatedSkein orientation R r →ₐ[R]
      StatedSkein orientation R r ⊗[R] StatedSkein orientation R r}
    (hΔ : IsComultiplication R r Δ) :
    ¬ IsComultiplication R r
      ((Algebra.TensorProduct.comm R (StatedSkein orientation R r)
        (StatedSkein orientation R r) : _ →ₐ[R] _).comp Δ) := by
  intro h
  have h1 := h.apply_arcs_single 1 (-1)
  rw [AlgHom.comp_apply, hΔ.apply_arcs_single 1 (-1), map_add, AlgEquiv.coe_toAlgHom,
    Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul] at h1
  have h2 := congrArg ((LinearMap.mul' R R).comp
    (TensorProduct.map (endWeightForm orientation 1 1 h3 hr)
      (endWeightForm orientation 1 (-1) h3 hr))) h1
  simp only [LinearMap.comp_apply, map_add, TensorProduct.map_tmul, LinearMap.mul'_apply,
    endWeightForm_one_one_arcs, endWeightForm_one_neg_one_arcs, Units.val_one, Units.val_neg,
    Int.cast_one, Int.cast_neg, sub_self, mul_zero, add_zero, zero_add,
    add_neg_cancel] at h2
  have h4 : ((r⁻¹ : Rˣ) : R) = 0 := by
    linear_combination (3 : R) * ((r⁻¹ : Rˣ) : R) * h3 - h2
  exact (r⁻¹).isUnit.ne_zero h4

end Bigon

end Skein
