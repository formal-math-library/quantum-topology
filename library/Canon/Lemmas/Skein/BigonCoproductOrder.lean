/-
The order of the two factors of the coproduct of the bigon.
-/
import Canon.Lemmas.Skein.BigonCoproduct
import Canon.Lemmas.Skein.BigonEndWeight

/-!
# The order of the two factors of the coproduct of the bigon

Let `φ` be an algebra isomorphism of the stated skein algebra of the bigon onto `O_{q²}(SL(2))`
that sends the four single arcs to the four generators.  The monomial basis of `O_{q²}(SL(2))`
then gives a linear form on the tensor square of the stated skein algebra, the product of the
coefficient of `a` in the first factor and of the coefficient of `b` in the second.  It takes the
value `1` on `α₊₊ ⊗ α₊₋ + α₊₋ ⊗ α₋₋`, the coproduct of the single arc `α₊₋`, and the value `0` on
`α₊₋ ⊗ α₊₊ + α₋₋ ⊗ α₊₋`, the same sum with the two factors exchanged, and on `α₊₋ ⊗ 1`.  So over
a non-trivial ring the coproduct is not the opposite coproduct, and the homomorphism `x ↦ x ⊗ 1`
is not a coproduct.

With no isomorphism, over a ring with `3 = 0` and for a unit `r` with `r² = -1`, the end weights
of the strip (`Skein.Bigon.endWeightForm`) are linear forms on the stated skein algebra, and
their products tell the same tensors apart.

## Main results

* `Skein.Bigon.triangularDecomposition_mk_arcs_single_ne_swap`: the coproduct of `α₊₋` is not
  the sum with the factors exchanged.
* `Skein.Bigon.not_isCoproduct_singleAlgHom`: the homomorphism `x ↦ x ⊗ 1` is not a coproduct.
* `Skein.Bigon.IsCoproduct.apply_arcs_single_ne_swap_of_three`,
  `Skein.Bigon.not_isCoproduct_singleAlgHom_of_three`: the same two statements over a ring with
  `3 = 0`, with no isomorphism assumed.
-/

open scoped Manifold TensorProduct
open Set QuantumGroup

noncomputable section

namespace QuantumGroup

namespace OqSL2

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- The generator `a` is the vector of the monomial basis with index `inl (0, 1, 0)`. -/
theorem monomialBasis_inl_a : monomialBasis R q (Sum.inl (0, 1, 0)) = a := by
  rw [monomialBasis_inl, pow_zero, pow_one, pow_zero, one_mul, mul_one]

/-- The generator `b` is the vector of the monomial basis with index `inl (0, 0, 1)`. -/
theorem monomialBasis_inl_b : monomialBasis R q (Sum.inl (0, 0, 1)) = b := by
  rw [monomialBasis_inl, pow_zero, pow_zero, pow_one, one_mul, one_mul]

/-- The generator `d` is the vector of the monomial basis with index `inr (0, 0, 0)`. -/
theorem monomialBasis_inr_d : monomialBasis R q (Sum.inr (0, 0, 0)) = d := by
  rw [monomialBasis_inr, pow_zero, zero_add, pow_one, pow_zero, one_mul, mul_one]

end OqSL2

end QuantumGroup

namespace Skein

namespace Bigon

/-! ### With an isomorphism onto the quantum coordinate ring -/

section Iso

variable (R : Type*) [CommRing R] (r : Rˣ)
  (φ : StatedSkein orientation R r ≃ₐ[R] OqSL2 R (r ^ 4))
  (hφ : φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![1])) = OqSL2.a ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![-1])) = OqSL2.b ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![-1] ![1])) = OqSL2.c ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![-1] ![-1])) = OqSL2.d)

include hφ in
/-- **The linear form that reads the coefficient of `α₊₊ ⊗ α₊₋`.**  There is a linear form on the
tensor square of the stated skein algebra of the bigon with the value `1` on `α₊₊ ⊗ α₊₋` and the
value `0` on the tensors `α₊₋ ⊗ y` and `α₋₋ ⊗ y` for every `y`: the product of the coefficient of
`a` in the first factor and of the coefficient of `b` in the second, in the monomial basis of
`O_{q²}(SL(2))`. -/
theorem exists_linearMap_tprod_mk_arcs_single :
    ∃ Λ : (⨂[R] _ : Fin 2, StatedSkein orientation R r) →ₗ[R] R,
      Λ (PiTensorProduct.tprod R ![StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![1]),
        StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![-1])]) = 1 ∧
      (∀ y, Λ (PiTensorProduct.tprod R
        ![StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![-1]), y]) = 0) ∧
      ∀ y, Λ (PiTensorProduct.tprod R
        ![StatedSkein.mk orientation R r (arcs.tangle 1 ![-1] ![-1]), y]) = 0 := by
  obtain ⟨Λ, hΛ⟩ := exists_linearMap_tprod_pair_mul
    (((OqSL2.monomialBasis R (r ^ 4)).coord (Sum.inl (0, 1, 0))).comp φ.toLinearMap)
    (((OqSL2.monomialBasis R (r ^ 4)).coord (Sum.inl (0, 0, 1))).comp φ.toLinearMap)
  refine ⟨Λ, ?_, fun y => ?_, fun y => ?_⟩
  · rw [hΛ, LinearMap.comp_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      AlgEquiv.toLinearMap_apply, hφ.1, hφ.2.1, ← OqSL2.monomialBasis_inl_a,
      ← OqSL2.monomialBasis_inl_b, Module.Basis.coord_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_eq_same,
      Finsupp.single_eq_same, one_mul]
  · rw [hΛ, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, hφ.2.1,
      ← OqSL2.monomialBasis_inl_b, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (by decide), zero_mul]
  · rw [hΛ, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, hφ.2.2.2,
      ← OqSL2.monomialBasis_inr_d, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (by decide), zero_mul]

include hφ in
/-- **The coproduct of `α₊₋` is not the sum with the factors exchanged.**  Over a non-trivial
ring the tensor `α₊₊ ⊗ α₊₋ + α₊₋ ⊗ α₋₋` is not `α₊₋ ⊗ α₊₊ + α₋₋ ⊗ α₊₋`. -/
theorem tprod_mk_arcs_single_ne_swap [Nontrivial R] :
    PiTensorProduct.tprod R ![StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![1]),
        StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![-1])] +
      PiTensorProduct.tprod R ![StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![-1]),
        StatedSkein.mk orientation R r (arcs.tangle 1 ![-1] ![-1])] ≠
    PiTensorProduct.tprod R ![StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![-1]),
        StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![1])] +
      PiTensorProduct.tprod R ![StatedSkein.mk orientation R r (arcs.tangle 1 ![-1] ![-1]),
        StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![-1])] := by
  intro h
  obtain ⟨Λ, h1, h2, h3⟩ := exists_linearMap_tprod_mk_arcs_single R r φ hφ
  have key := congrArg Λ h
  rw [map_add, map_add, h1, h2, h2, h3, add_zero, add_zero] at key
  exact one_ne_zero key

variable (Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r)
  (hΔ : IsCoproduct R r Δ)

include hφ hΔ in
/-- **The left half is the first factor.**  Over a non-trivial ring a coproduct of the bigon
does not send the single arc `α₊₋` to `α₊₋ ⊗ α₊₊ + α₋₋ ⊗ α₊₋`, the value of the opposite
coproduct. -/
theorem triangularDecomposition_mk_arcs_single_ne_swap [Nontrivial R] :
    Δ (StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![-1])) ≠
      PiTensorProduct.tprod R ![StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![-1]),
          StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![1])] +
        PiTensorProduct.tprod R ![StatedSkein.mk orientation R r (arcs.tangle 1 ![-1] ![-1]),
          StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![-1])] := by
  rw [triangularDecomposition_mk_arcs_single R r Δ hΔ]
  exact tprod_mk_arcs_single_ne_swap R r φ hφ

omit Δ hΔ in
include hφ in
/-- **The homomorphism `x ↦ x ⊗ 1` is not a coproduct**, over a non-trivial ring: a coproduct
sends the single arc `α₊₋` to `α₊₊ ⊗ α₊₋ + α₊₋ ⊗ α₋₋`, which is not `α₊₋ ⊗ 1`. -/
theorem not_isCoproduct_singleAlgHom [Nontrivial R] :
    ¬ IsCoproduct R r (PiTensorProduct.singleAlgHom (R := R)
      (A := fun _ : Fin 2 => StatedSkein orientation R r) 0) := by
  intro h
  have key := triangularDecomposition_mk_arcs_single R r _ h 1 (-1)
  have hsingle : ∀ x : StatedSkein orientation R r,
      (Pi.mulSingle (0 : Fin 2) x : Fin 2 → StatedSkein orientation R r) = ![x, 1] := by
    intro x
    funext j
    revert j
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  rw [PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply, hsingle] at key
  obtain ⟨Λ, h1, h2, -⟩ := exists_linearMap_tprod_mk_arcs_single R r φ hφ
  have key' := congrArg Λ key
  rw [map_add, h1, h2, h2, add_zero] at key'
  exact zero_ne_one key'

end Iso

/-! ### Without an isomorphism, over a ring with `3 = 0` -/

section EndWeight

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- **The left half is the first factor**, with no isomorphism assumed.  Over a non-trivial ring
with `3 = 0` and for a unit `r` with `r² = -1`, a coproduct of the bigon does not send the
single arc `α₊₋` to `α₊₋ ⊗ α₊₊ + α₋₋ ⊗ α₊₋`, the value of the opposite coproduct: the end weight
for equal signs of the two edges on the first factor times the end weight for opposite signs on
the second has the value `-4 r⁻¹` on `Δ α₊₋ = α₊₊ ⊗ α₊₋ + α₊₋ ⊗ α₋₋` and the value `4 r⁻¹` on the
sum with the factors exchanged. -/
theorem IsCoproduct.apply_arcs_single_ne_swap_of_three [Nontrivial R] (h3 : (3 : R) = 0)
    (hr : (r : R) ^ 2 = -1)
    {Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r}
    (hΔ : IsCoproduct R r Δ) :
    Δ (arcs R r ![1] ![-1]) ≠
      PiTensorProduct.tprod R ![arcs R r ![1] ![-1], arcs R r ![1] ![1]] +
        PiTensorProduct.tprod R ![arcs R r ![-1] ![-1], arcs R r ![1] ![-1]] := by
  intro h
  have hw : ∀ s t : ℤˣ, endWeightForm orientation 1 1 h3 hr (arcs R r ![s] ![t]) =
      ((r⁻¹ : Rˣ) : R) * ((((s : ℤˣ) : ℤ) : R) - (((t : ℤˣ) : ℤ) : R)) := fun s t => by
    rw [arcs, arcs_one_eq_levelTangle]
    exact endWeightForm_one_one_mk orientation _ _ _ h3 hr s t
  have hw' : ∀ s t : ℤˣ, endWeightForm orientation 1 (-1) h3 hr (arcs R r ![s] ![t]) =
      (((s : ℤˣ) : ℤ) : R) + (((t : ℤˣ) : ℤ) : R) := fun s t => by
    rw [arcs, arcs_one_eq_levelTangle]
    exact endWeightForm_one_neg_one_mk orientation _ _ _ h3 hr s t
  obtain ⟨Λ, hΛ⟩ := exists_linearMap_tprod_pair_mul (endWeightForm orientation 1 1 h3 hr)
    (endWeightForm orientation 1 (-1) h3 hr)
  have h1 : Δ (arcs R r ![1] ![-1]) =
      PiTensorProduct.tprod R ![arcs R r ![1] ![1], arcs R r ![1] ![-1]] +
        PiTensorProduct.tprod R ![arcs R r ![1] ![-1], arcs R r ![-1] ![-1]] :=
    triangularDecomposition_mk_arcs_single R r Δ hΔ 1 (-1)
  have h2 := congrArg Λ (h1.symm.trans h)
  simp only [map_add, hΛ, hw, hw', Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg,
    sub_self, mul_zero, add_zero, zero_add, add_neg_cancel] at h2
  have h4 : ((r⁻¹ : Rˣ) : R) = 0 := by
    linear_combination (3 : R) * ((r⁻¹ : Rˣ) : R) * h3 + h2
  exact (r⁻¹).isUnit.ne_zero h4

/-- **The homomorphism `x ↦ x ⊗ 1` is not a coproduct**, with no isomorphism assumed.  Over a
non-trivial ring with `3 = 0` and for a unit `r` with `r² = -1`: a coproduct sends the single
arc `α₊₋` to `α₊₊ ⊗ α₊₋ + α₊₋ ⊗ α₋₋`, and the end weight for equal signs of the two edges,
applied to both factors, tells this sum from `α₊₋ ⊗ 1`. -/
theorem not_isCoproduct_singleAlgHom_of_three [Nontrivial R] (h3 : (3 : R) = 0)
    (hr : (r : R) ^ 2 = -1) :
    ¬ IsCoproduct R r (PiTensorProduct.singleAlgHom (R := R)
      (A := fun _ : Fin 2 => StatedSkein orientation R r) 0) := by
  intro h
  have key := triangularDecomposition_mk_arcs_single R r _ h 1 (-1)
  have hsingle : ∀ x : StatedSkein orientation R r,
      (Pi.mulSingle (0 : Fin 2) x : Fin 2 → StatedSkein orientation R r) = ![x, 1] := by
    intro x
    funext j
    revert j
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  rw [PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply, hsingle] at key
  simp only [arcs_one_eq_levelTangle] at key
  exact tprod_mk_one_ne orientation _ _ _ h3 hr _ _ _ _ _ _ key

end EndWeight

end Bigon

end Skein
