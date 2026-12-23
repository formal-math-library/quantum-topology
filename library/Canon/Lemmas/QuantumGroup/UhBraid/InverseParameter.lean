/-
Lusztig's braid operators on the h-adic quantized enveloping algebra for the inverse parameter.
-/
import Canon.Lemmas.QuantumGroup.UhBraid.Transfer
import Canon.Lemmas.QuantumGroup.UhIntegral.RootVector

/-!
# The braid operators of `U_h(𝔤)` for the inverse parameter

The root vectors `UhB.posRootVectorInv`, `UhB.negRootVectorInv` of `U_h(𝔤) = UhB k C t` are
formed with the substitutions of Lusztig's braid operators at the inverse `e^{-t h}` of the
parameter of the algebra, with `K_j⁻¹` in the place of `K_j`.  The corresponding algebra
endomorphisms of `U_h(𝔤)` are the braid operators of the algebra at the parameter `-t`, which
has the same generators and relations, transported along the isomorphism `UhB.negHom` that
fixes the generators.  In the letters `v = e^{t h}`, `K_j` of the algebra at `t` they have the
values of Lusztig's `T''_{i,-1}`:

* `T_i (E_i) = -F_i K_i⁻¹` and `T_i (F_i) = -K_i E_i`;
* `T_i (E_j) = ∑_{s=0}^{r} (-1)^s v_i^s E_i^(r-s) E_j E_i^(s)` and
  `T_i (F_j) = ∑_{s=0}^{r} (-1)^s v_i^(-s) F_i^(s) F_j F_i^(r-s)` for `j ≠ i`, `r = -a_ij`;
* `T_i (H_j) = H_j - a_ji H_i`, so that `T_i (K_j) = K_j K_i^(-a_ij)`.

## Main definitions and statements

* `QuantumGroup.UhB.braidHomNeg k C t hC ht i`: the operator.
* `QuantumGroup.UhB.braidHomNeg_E_self`, …, `QuantumGroup.UhB.braidHomNeg_K_inv`: its values.
* `QuantumGroup.UhB.posRootVectorInv_eq_foldr_braidHomNeg`,
  `QuantumGroup.UhB.negRootVectorInv_eq_foldr_braidHomNeg`: the root vectors for the inverse
  parameter are the iterated images of the generators.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] (k : Type v) [Field k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

omit [Fintype I] [DecidableEq I] [Algebra ℚ k] in
/-- The constant coefficient of `-t` is not zero when that of `t` is not. -/
theorem constantCoeff_neg_ne_zero {t : k⟦X⟧} (ht : constantCoeff t ≠ 0) :
    constantCoeff (-t) ≠ 0 := by
  rwa [map_neg, neg_ne_zero]

/-- **Lusztig's braid operator for the inverse parameter** on `U_h(𝔤)`: the braid operator
`T_i` of the algebra at the parameter `-t`, transported to the algebra at `t` along the
isomorphism that fixes the generators `E_j`, `F_j`, `H_j`.  In the letters of the algebra at
`t` it has the values of Lusztig's `T''_{i,-1}`. -/
noncomputable def braidHomNeg (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I) :
    UhB k C t →ₐ[k⟦X⟧] UhB k C t :=
  (negHomSymm k C t).comp
    ((braidHom k C (-t) hC (constantCoeff_neg_ne_zero k ht) i).comp (negHom k C t))

variable {k C t}

/-- The braid operator for the inverse parameter, through the algebra at `-t`. -/
theorem braidHomNeg_apply (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I)
    (x : UhB k C t) :
    braidHomNeg k C t hC ht i x =
      negHomSymm k C t
        (braidHom k C (-t) hC (constantCoeff_neg_ne_zero k ht) i (negHom k C t x)) :=
  rfl

/-- The braid operator for the inverse parameter is intertwined with the braid operator of the
algebra at `-t` by the isomorphism that fixes the generators. -/
theorem braidHomNeg_negHomSymm (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I)
    (y : UhB k C (-t)) :
    braidHomNeg k C t hC ht i (negHomSymm k C t y) =
      negHomSymm k C t (braidHom k C (-t) hC (constantCoeff_neg_ne_zero k ht) i y) := by
  rw [braidHomNeg_apply, negHom_negHomSymm]

/-- `T_i (E_i) = -F_i K_i⁻¹` for the braid operator of the inverse parameter. -/
theorem braidHomNeg_E_self (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I) :
    braidHomNeg k C t hC ht i (E k C t i) =
      -(F k C t i * (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) := by
  rw [braidHomNeg_apply, negHom_E, braidHom_E_self, map_neg, map_mul, negHomSymm_F, negHomSymm_K]

/-- `T_i (F_i) = -K_i E_i` for the braid operator of the inverse parameter. -/
theorem braidHomNeg_F_self (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I) :
    braidHomNeg k C t hC ht i (F k C t i) = -((K k C t i : UhB k C t) * E k C t i) := by
  rw [braidHomNeg_apply, negHom_F, braidHom_F_self, map_neg, map_mul, negHomSymm_E,
    negHomSymm_K_inv]

/-- `T_i (E_j) = ∑_{s=0}^{r} (-1)^s v_i^s E_i^(r-s) E_j E_i^(s)` for the braid operator of the
inverse parameter, `j ≠ i`, `r = -a_ij`: the powers of `v_i = e^{d_i t h}` are written as
powers of `e^{-d_i t h}`, at which the divided powers are taken. -/
theorem braidHomNeg_E_of_ne (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) {i j : I}
    (hj : j ≠ i) :
    braidHomNeg k C t hC ht i (E k C t j) =
      ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
        ((-1 : k⟦X⟧) ^ s * (((q k (-t) ^ C.d i) ^ (-(s : ℤ)) : (k⟦X⟧)ˣ) : k⟦X⟧)) •
          (dividedPowerB (q k (-t) ^ C.d i) (E k C t i) ((-C.cartan i j).toNat - s) *
            E k C t j * dividedPowerB (q k (-t) ^ C.d i) (E k C t i) s) := by
  rw [braidHomNeg_apply, negHom_E, braidHom_E_of_ne _ _ hj, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, map_mul, map_mul, map_dividedPower_of_commRing, map_dividedPower_of_commRing,
    negHomSymm_E, negHomSymm_E]

/-- `T_i (F_j) = ∑_{s=0}^{r} (-1)^s v_i^(-s) F_i^(s) F_j F_i^(r-s)` for the braid operator of
the inverse parameter, `j ≠ i`, `r = -a_ij`: the powers of `v_i = e^{d_i t h}` are written as
powers of `e^{-d_i t h}`, at which the divided powers are taken. -/
theorem braidHomNeg_F_of_ne (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) {i j : I}
    (hj : j ≠ i) :
    braidHomNeg k C t hC ht i (F k C t j) =
      ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
        ((-1 : k⟦X⟧) ^ s * (((q k (-t) ^ C.d i) ^ (s : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧)) •
          (dividedPowerB (q k (-t) ^ C.d i) (F k C t i) s * F k C t j *
            dividedPowerB (q k (-t) ^ C.d i) (F k C t i) ((-C.cartan i j).toNat - s)) := by
  rw [braidHomNeg_apply, negHom_F, braidHom_F_of_ne _ _ hj, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, map_mul, map_mul, map_dividedPower_of_commRing, map_dividedPower_of_commRing,
    negHomSymm_F, negHomSymm_F]

/-- `T_i (H_j) = H_j - a_ji H_i` for the braid operator of the inverse parameter. -/
theorem braidHomNeg_H (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i j : I) :
    braidHomNeg k C t hC ht i (H k C t j) = H k C t j - C.cartan j i • H k C t i := by
  rw [braidHomNeg_apply, negHom_H, braidHom_H, map_sub, map_zsmul, negHomSymm_H, negHomSymm_H]

/-- `T_i (K_j) = K_j K_i^(-a_ij)` for the braid operator of the inverse parameter, with the
integer power of `K_i` written as a product of natural powers of `K_i` and of `K_i⁻¹`. -/
theorem braidHomNeg_K (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i j : I) :
    braidHomNeg k C t hC ht i (K k C t j : UhB k C t) =
      (K k C t j : UhB k C t) * (K k C t i : UhB k C t) ^ (-C.cartan i j).toNat *
        (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) ^ (C.cartan i j).toNat := by
  rw [braidHomNeg_apply, negHom_K, braidHom_K_inv]
  simp only [map_mul, map_pow, negHomSymm_K, negHomSymm_K_inv]

/-- `T_i (K_j⁻¹) = K_j⁻¹ K_i^(a_ij)` for the braid operator of the inverse parameter, with the
integer power of `K_i` written as a product of natural powers of `K_i⁻¹` and of `K_i`. -/
theorem braidHomNeg_K_inv (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i j : I) :
    braidHomNeg k C t hC ht i (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
      (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t) *
          (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) ^ (-C.cartan i j).toNat *
        (K k C t i : UhB k C t) ^ (C.cartan i j).toNat := by
  rw [braidHomNeg_apply, negHom_K_inv, braidHom_K]
  simp only [map_mul, map_pow, negHomSymm_K, negHomSymm_K_inv]

/-- Iterated braid operators for the inverse parameter are intertwined with the iterated braid
operators of the algebra at `-t`. -/
theorem foldr_braidHomNeg_negHomSymm (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)
    (l : List I) (y : UhB k C (-t)) :
    l.foldr (fun i x => braidHomNeg k C t hC ht i x) (negHomSymm k C t y) =
      negHomSymm k C t
        (l.foldr (fun i x => braidHom k C (-t) hC (constantCoeff_neg_ne_zero k ht) i x) y) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, List.foldr_cons, ih, braidHomNeg_negHomSymm]

/-- **The root vectors `E_β` for the inverse parameter through the braid operators**: the root
vector at position `r` of a word `w` is `T_(w_0) (T_(w_1) (⋯ T_(w_(r-1)) (E_(w_r))))` for the
braid operators of the inverse parameter. -/
theorem posRootVectorInv_eq_foldr_braidHomNeg (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)
    (w : List I) (r : Fin w.length) :
    posRootVectorInv k C t w r =
      (w.take r).foldr (fun i y => braidHomNeg k C t hC ht i y) (E k C t (w.get r)) := by
  rw [posRootVectorInv_eq_negHomSymm,
    posRootVector_eq_foldr_braidHom hC (constantCoeff_neg_ne_zero k ht),
    ← foldr_braidHomNeg_negHomSymm hC ht, negHomSymm_E]

/-- **The root vectors `F_β` for the inverse parameter through the braid operators**: the root
vector at position `r` of a word `w` is `T_(w_0) (T_(w_1) (⋯ T_(w_(r-1)) (F_(w_r))))` for the
braid operators of the inverse parameter. -/
theorem negRootVectorInv_eq_foldr_braidHomNeg (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)
    (w : List I) (r : Fin w.length) :
    negRootVectorInv k C t w r =
      (w.take r).foldr (fun i y => braidHomNeg k C t hC ht i y) (F k C t (w.get r)) := by
  rw [negRootVectorInv_eq_negHomSymm,
    negRootVector_eq_foldr_braidHom hC (constantCoeff_neg_ne_zero k ht),
    ← foldr_braidHomNeg_negHomSymm hC ht, negHomSymm_F]

end UhB

end QuantumGroup
