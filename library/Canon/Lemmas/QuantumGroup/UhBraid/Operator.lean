/-
Lusztig's braid operators on the h-adic quantized enveloping algebra of finite type.
-/
import Canon.Lemmas.QuantumGroup.UhBraid.Values
import Canon.Lemmas.QuantumGroup.RMatrix.Transfer
import Canon.Lemmas.QuantumGroup.HadicPBW.LongestWord
import Canon.Lemmas.QuantumGroup.PBW.Braid
import Canon.Lemmas.QuantumGroup.PBW.BraidCompat
import Canon.Lemmas.RootSystem.ReducedWord
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# The braid operators `T_i` of `U_h(𝔤)`

Let `k` be a field of characteristic zero, `C` a Cartan datum of finite type and `t` a power
series with nonzero constant coefficient, so that `q = e^{t h}` is not a root of unity in the
field of fractions `K` of `k⟦X⟧`.  The values `UhB.braidE`, `UhB.braidF`, `UhB.braidH` of
Lusztig's braid operator `T_i` on the generators of `U_h(𝔤) = UhB k C t` satisfy the defining
relations of `U_h(𝔤)`, so that `T_i` is a `k⟦X⟧`-algebra endomorphism `UhB.braidHom` of
`U_h(𝔤)`.

The relations with the Cartan generators are those of `Canon.Lemmas.QuantumGroup.UhBraid.Values`.
The other relations are transferred from the quantum group `U_q(𝔤)` over `K`, where the braid
operators `Uq.braidHom` exist: the comparison map `UhB.ofUq : U_q(𝔤) → K ⊗ U_h(𝔤)` carries the
values of the braid operator of `U_q(𝔤)` on `E_j`, `F_j`, `K_j` to the images of the values in
`U_h(𝔤)`, and `U_h(𝔤)` embeds into `K ⊗ U_h(𝔤)` because it has a topological basis.  For the
relation between `E_j` and `F_j` one first multiplies by `q_j - q_j⁻¹`, which is not a zero
divisor on `U_h(𝔤)`.

## Main definitions

* `QuantumGroup.UhB.braidHom k C t hC ht i`: the braid operator `T_i` of `U_h(𝔤)`.

## Main statements

* `QuantumGroup.UhB.ofUq_braidE`, `QuantumGroup.UhB.ofUq_braidF`: the comparison map carries the
  values of the braid operators to each other.
* `QuantumGroup.UhB.qSerre_braidE`, `QuantumGroup.UhB.qSerre_braidF`,
  `QuantumGroup.UhB.braidE_mul_braidF_of_ne`, `QuantumGroup.UhB.braidE_mul_braidF_sub`: the
  relations between the values.
* `QuantumGroup.UhB.braidHom_E`, `QuantumGroup.UhB.braidHom_F`, `QuantumGroup.UhB.braidHom_H`,
  `QuantumGroup.UhB.map_braidHom_K`: the values of `T_i` on `E_j`, `F_j`, `H_j`, `K_j`.
* `QuantumGroup.UhB.braidHom_E_self`, …, `QuantumGroup.UhB.braidHom_K_inv`: the values in the
  form of Lusztig's formulas.
-/

open PowerSeries TensorProduct

namespace QuantumGroup

namespace UhB

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] (k : Type v) [Field k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

section Comparison

variable {k C t}

omit [Fintype I] [DecidableEq I] in
/-- The image in the field of fractions of a signed power of `q_i = q ^ d_i`. -/
theorem algebraMap_neg_one_pow_mul_q_zpow (d s : ℕ) (z : ℤ) :
    algebraMap k⟦X⟧ (FractionRing k⟦X⟧)
        ((-1 : k⟦X⟧) ^ s * (((q k t ^ d) ^ z : (k⟦X⟧)ˣ) : k⟦X⟧)) =
      (-1 : FractionRing k⟦X⟧) ^ s *
        (((qFrac k t ^ d) ^ z : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) := by
  rw [map_mul, map_pow, map_neg, map_one, qFrac, ← map_pow, ← map_zpow]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- Divided powers in the extension of scalars of `U_h(𝔤)`, at the image of `q_i` in the field
of fractions and at `q_i` itself, agree. -/
theorem dividedPower_qFrac (d : ℕ) (y : FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t) (n : ℕ) :
    dividedPowerB (qFrac k t ^ d) y n = dividedPowerB (q k t ^ d) y n := by
  rw [qFrac, ← map_pow]
  exact dividedPower_baseChange _ (isUnit_qFactorial_q_pow k t d) y n

omit [Fintype I] in
/-- The comparison map carries the value on `E_j` of the braid operator `T_i` of `U_q(𝔤)` over
the field of fractions to the image of the value of the braid operator of `U_h(𝔤)`. -/
theorem ofUq_braidE (ht : constantCoeff t ≠ 0) (i j : I) :
    ofUq k C t ht (Uq.braidE (FractionRing k⟦X⟧) (qFrac k t) C i j) =
      Hadic.fracMk k (UhB k C t) (braidE k C t i j) := by
  by_cases hj : j = i
  · subst hj
    rw [Uq.braidE, if_pos rfl, braidE, if_pos rfl, map_neg, map_neg, map_mul, map_mul, ofUq_F,
      ofUq_K_single]
  · rw [Uq.braidE_eq_sum (qFrac_pow_ne_one k t ht) hj, braidE, if_neg hj, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, map_smul, map_mul, map_mul, map_mul, map_mul, map_dividedPower_of_commRing,
      map_dividedPower_of_commRing, map_dividedPower_of_commRing, map_dividedPower_of_commRing,
      ofUq_E, ofUq_E, dividedPower_qFrac, dividedPower_qFrac,
      ← algebraMap_neg_one_pow_mul_q_zpow, algebraMap_smul]

omit [Fintype I] in
/-- The comparison map carries the value on `F_j` of the braid operator `T_i` of `U_q(𝔤)` over
the field of fractions to the image of the value of the braid operator of `U_h(𝔤)`. -/
theorem ofUq_braidF (ht : constantCoeff t ≠ 0) (i j : I) :
    ofUq k C t ht (Uq.braidF (FractionRing k⟦X⟧) (qFrac k t) C i j) =
      Hadic.fracMk k (UhB k C t) (braidF k C t i j) := by
  by_cases hj : j = i
  · subst hj
    rw [Uq.braidF, if_pos rfl, braidF, if_pos rfl, map_neg, map_neg, map_mul, map_mul, ofUq_E,
      ofUq_K_single_neg]
  · rw [Uq.braidF_eq_sum (qFrac_pow_ne_one k t ht) hj, braidF, if_neg hj, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, map_smul, map_mul, map_mul, map_mul, map_mul, map_dividedPower_of_commRing,
      map_dividedPower_of_commRing, map_dividedPower_of_commRing, map_dividedPower_of_commRing,
      ofUq_F, ofUq_F, dividedPower_qFrac, dividedPower_qFrac,
      ← algebraMap_neg_one_pow_mul_q_zpow, algebraMap_smul]

omit [Fintype I] [DecidableEq I] in
/-- The comparison map on the generator `K_(z α_i)` of the torus, for an integer `z`. -/
theorem ofUq_K_single_int (ht : constantCoeff t ≠ 0) (i : I) (z : ℤ) :
    ofUq k C t ht (Uq.K _ _ (RootDatum.rootLattice C) (Finsupp.single i z)) =
      Hadic.fracMk k (UhB k C t) ((K k C t i ^ z : (UhB k C t)ˣ) : UhB k C t) := by
  have h : Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) (Finsupp.single i z) =
      Uq.K _ _ (RootDatum.rootLattice C) (Finsupp.single i 1) ^ z.toNat *
        Uq.K _ _ (RootDatum.rootLattice C) (Finsupp.single i (-1)) ^ (-z).toNat := by
    rw [← Uq.K_nsmul, ← Uq.K_nsmul, Uq.K_mul_K, Finsupp.smul_single, Finsupp.smul_single,
      ← Finsupp.single_add]
    congr 2
    rw [nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_neg_one, ← sub_eq_add_neg,
      Int.toNat_sub_toNat_neg]
  rw [h, map_mul, map_pow, map_pow, ofUq_K_single, ofUq_K_single_neg, ← map_pow, ← map_pow,
    ← map_mul, Units.val_zpow_eq_pow_toNat_mul]

omit [Fintype I] [DecidableEq I] in
/-- The comparison map on the value `K_(s_i α_j)` of the braid operator `T_i` of `U_q(𝔤)` on
`K_j`: the image of `K_j K_i^(-a_ij)`. -/
theorem ofUq_K_reflection (ht : constantCoeff t ≠ 0) (i j : I) :
    ofUq k C t ht (Uq.K _ _ (RootDatum.rootLattice C)
        (C.rootLatticeReflection i (Finsupp.single j 1))) =
      Hadic.fracMk k (UhB k C t)
        ((K k C t j * K k C t i ^ (-C.cartan i j) : (UhB k C t)ˣ) : UhB k C t) := by
  rw [C.rootLatticeReflection_single, one_mul, sub_eq_add_neg, ← Finsupp.single_neg,
    ← Uq.K_mul_K, map_mul, ofUq_K_single, ofUq_K_single_int, ← map_mul, Units.val_mul]

omit [Fintype I] [DecidableEq I] in
/-- The comparison map on the value `K_(-s_i α_j)` of the braid operator `T_i` of `U_q(𝔤)` on
`K_j⁻¹`: the image of the inverse of `K_j K_i^(-a_ij)`. -/
theorem ofUq_K_reflection_neg (ht : constantCoeff t ≠ 0) (i j : I) :
    ofUq k C t ht (Uq.K _ _ (RootDatum.rootLattice C)
        (C.rootLatticeReflection i (-Finsupp.single j 1))) =
      Hadic.fracMk k (UhB k C t)
        (((K k C t j * K k C t i ^ (-C.cartan i j))⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  have hcomm : Commute (K k C t j) (K k C t i) := Units.ext (K_commute_K k C t j i)
  have h1 : (K k C t j * K k C t i ^ (-C.cartan i j))⁻¹ =
      (K k C t j)⁻¹ * K k C t i ^ C.cartan i j := by
    rw [mul_inv_rev, ← zpow_neg, neg_neg]
    exact ((hcomm.inv_left.zpow_right _).eq).symm
  rw [map_neg, C.rootLatticeReflection_single, one_mul, neg_sub, sub_eq_add_neg, add_comm,
    ← Finsupp.single_neg, ← Uq.K_mul_K, map_mul, ofUq_K_single_neg, ofUq_K_single_int,
    ← map_mul, h1, Units.val_mul]

end Comparison

section Relations

variable {k C t}

/-- For a datum of finite type and a parameter with nonzero constant coefficient, `U_h(𝔤)`
embeds into its extension of scalars to the field of fractions of `k⟦X⟧`. -/
theorem fracMk_injective (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) :
    Function.Injective (Hadic.fracMk k (UhB k C t)) := by
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  exact (isTopologicalBasis_pbwFamily_of_isLongestWord k C t ht hw).fracMk_injective

/-- For a datum of finite type and a parameter with nonzero constant coefficient, `U_h(𝔤)` has
no torsion over `k⟦X⟧`. -/
theorem eq_zero_of_smul_eq_zero (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) {c : k⟦X⟧}
    (hc : c ≠ 0) {x : UhB k C t} (h : c • x = 0) : x = 0 := by
  apply fracMk_injective hC ht
  have h1 := congrArg (Hadic.fracMk k (UhB k C t)) h
  rw [← Hadic.algebraMap_smul_fracMk, map_zero] at h1
  rw [map_zero]
  exact (smul_eq_zero.mp h1).resolve_left
    fun h0 => hc ((IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧)) (by rw [h0, map_zero]))

/-- **The values of `T_i` on the `E_j` satisfy the quantum Serre relations** in `U_h(𝔤)`. -/
theorem qSerre_braidE (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I) {j l : I}
    (hjl : j ≠ l) :
    qSerre k⟦X⟧ (q k t ^ C.d j) (C.serreExp j l) (braidE k C t i j) (braidE k C t i l) = 0 := by
  have h := congrArg (ofUq k C t ht)
    (Uq.qSerre_braidE (k := FractionRing k⟦X⟧) hC (qFrac_pow_ne_one k t ht) i hjl)
  rw [map_qSerre, map_zero, ofUq_braidE, ofUq_braidE, qFrac, ← map_pow, qSerre_units_map,
    ← map_qSerre] at h
  exact fracMk_injective hC ht (h.trans (map_zero _).symm)

/-- **The values of `T_i` on the `F_j` satisfy the quantum Serre relations** in `U_h(𝔤)`. -/
theorem qSerre_braidF (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I) {j l : I}
    (hjl : j ≠ l) :
    qSerre k⟦X⟧ (q k t ^ C.d j) (C.serreExp j l) (braidF k C t i j) (braidF k C t i l) = 0 := by
  have h := congrArg (ofUq k C t ht)
    (Uq.qSerre_braidF (k := FractionRing k⟦X⟧) hC (qFrac_pow_ne_one k t ht) i hjl)
  rw [map_qSerre, map_zero, ofUq_braidF, ofUq_braidF, qFrac, ← map_pow, qSerre_units_map,
    ← map_qSerre] at h
  exact fracMk_injective hC ht (h.trans (map_zero _).symm)

/-- The values of `T_i` on `E_j` and on `F_l` commute in `U_h(𝔤)` for `j ≠ l`. -/
theorem braidE_mul_braidF_of_ne (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I)
    {j l : I} (hjl : j ≠ l) :
    braidE k C t i j * braidF k C t i l = braidF k C t i l * braidE k C t i j := by
  have h := congrArg (ofUq k C t ht) (congrArg
    (Uq.braidHom (FractionRing k⟦X⟧) (qFrac k t) hC (qFrac_pow_ne_one k t ht) i)
    (Uq.E_mul_F_comm (k := FractionRing k⟦X⟧) (q := qFrac k t)
      (R := RootDatum.rootLattice C) hjl))
  simp only [map_mul, Uq.braidHom_E, Uq.braidHom_F, ofUq_braidE, ofUq_braidF] at h
  rw [← map_mul, ← map_mul] at h
  exact fracMk_injective hC ht h

/-- The relation between the values of `T_i` on `E_j` and `F_j` in `U_h(𝔤)`, in the form
`(q_j - q_j⁻¹) (T_i E_j T_i F_j - T_i F_j T_i E_j) = K_j K_i^(-a_ij) - (K_j K_i^(-a_ij))⁻¹`. -/
theorem smul_braidE_mul_braidF_sub (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i j : I) :
    (((q k t ^ C.d j : (k⟦X⟧)ˣ) : k⟦X⟧) - (((q k t ^ C.d j)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
        (braidE k C t i j * braidF k C t i j - braidF k C t i j * braidE k C t i j) =
      ((K k C t j * K k C t i ^ (-C.cartan i j) : (UhB k C t)ˣ) : UhB k C t) -
        (((K k C t j * K k C t i ^ (-C.cartan i j))⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  have h := congrArg (ofUq k C t ht) (congrArg
    (Uq.braidHom (FractionRing k⟦X⟧) (qFrac k t) hC (qFrac_pow_ne_one k t ht) i)
    (Uq.E_mul_F_sub (k := FractionRing k⟦X⟧) (q := qFrac k t)
      (R := RootDatum.rootLattice C) j))
  rw [show (RootDatum.rootLattice C).root j = Finsupp.single j 1 from rfl] at h
  simp only [map_sub, map_mul, map_smul, Uq.braidHom_E, Uq.braidHom_F, Uq.braidHom_K,
    ofUq_braidE, ofUq_braidF, ofUq_K_reflection, ofUq_K_reflection_neg] at h
  have h0 : algebraMap k⟦X⟧ (FractionRing k⟦X⟧)
      (((q k t ^ C.d j : (k⟦X⟧)ˣ) : k⟦X⟧) - (((q k t ^ C.d j)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) ≠ 0 :=
    fun h' => q_pow_sub_inv_ne_zero k C t ht j
      ((IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧)) (by rw [h', map_zero]))
  have h1 : (((qFrac k t ^ C.d j : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) -
      (((qFrac k t ^ C.d j)⁻¹ : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧)) =
      algebraMap k⟦X⟧ (FractionRing k⟦X⟧)
        (((q k t ^ C.d j : (k⟦X⟧)ˣ) : k⟦X⟧) - (((q k t ^ C.d j)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) := by
    rw [map_sub, qFrac, ← map_pow, ← map_inv]
    rfl
  rw [← map_mul (Hadic.fracMk k (UhB k C t)) (braidE k C t i j),
    ← map_mul (Hadic.fracMk k (UhB k C t)) (braidF k C t i j),
    ← map_sub (Hadic.fracMk k (UhB k C t)) (braidE k C t i j * braidF k C t i j)] at h
  apply fracMk_injective hC ht
  rw [← Hadic.algebraMap_smul_fracMk, h, h1, smul_smul, mul_inv_cancel₀ h0, one_smul, map_sub]

/-- **The relation between the values of `T_i` on `E_j` and `F_j`** in `U_h(𝔤)`: their
commutator is the value at `T_i (H_j)` of the series `sinh(d_j t h T) / sinh(d_j t h)`. -/
theorem braidE_mul_braidF_sub (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i j : I) :
    braidE k C t i j * braidF k C t i j - braidF k C t i j * braidE k C t i j =
      cartanEval k (braidH k C t i j) (cartanSeries k (C.d j • t)) := by
  have h1 := smul_braidE_mul_braidF_sub hC ht i j
  have h2 := smul_cartanEval_cartanSeries (C.d j • t) (braidH k C t i j)
  rw [← expUnit_val, ← expUnit_inv_val, expUnit_braidH, ← q_pow_val, ← q_pow_inv_val] at h2
  rw [← sub_eq_zero]
  refine eq_zero_of_smul_eq_zero hC ht (q_pow_sub_inv_ne_zero k C t ht j) ?_
  rw [smul_sub, h1, h2, sub_self]

end Relations

section Operator

/-- **Lusztig's braid operator `T_i`** (his `T''_{i,1}`) on the `h`-adic quantized enveloping
algebra `U_h(𝔤)` of a Cartan datum of finite type over a field of characteristic zero, for a
parameter with nonzero constant coefficient: the `k⟦X⟧`-algebra endomorphism with
`T_i (E_i) = -F_i K_i`, `T_i (F_i) = -K_i⁻¹ E_i`, `T_i (H_j) = H_j - a_ji H_i` and, for `j ≠ i`
and `r = -a_ij`, `T_i (E_j) = ∑_{s=0}^{r} (-1)^s q_i^(-s) E_i^(r-s) E_j E_i^(s)` and
`T_i (F_j) = ∑_{s=0}^{r} (-1)^s q_i^s F_i^(s) F_j F_i^(r-s)`. -/
noncomputable def braidHom (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I) :
    UhB k C t →ₐ[k⟦X⟧] UhB k C t :=
  lift k C t (braidE k C t i) (braidF k C t i) (braidH k C t i)
    (preEval_eq_zero_of_relations _ _ _ (braidH_mul_braidH k C t i)
      (braidH_mul_braidE_sub k C t i) (braidH_mul_braidF_sub k C t i)
      (braidE_mul_braidF_sub hC ht i) (fun _ _ hjl => braidE_mul_braidF_of_ne hC ht i hjl)
      (fun _ _ hjl => qSerre_braidE hC ht i hjl) (fun _ _ hjl => qSerre_braidF hC ht i hjl))

variable {k C t}

/-- The value of the braid operator `T_i` of `U_h(𝔤)` on `E_j`. -/
@[simp]
theorem braidHom_E (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i j : I) :
    braidHom k C t hC ht i (E k C t j) = braidE k C t i j :=
  lift_E _ _ _ _ j

/-- The value of the braid operator `T_i` of `U_h(𝔤)` on `F_j`. -/
@[simp]
theorem braidHom_F (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i j : I) :
    braidHom k C t hC ht i (F k C t j) = braidF k C t i j :=
  lift_F _ _ _ _ j

/-- The value of the braid operator `T_i` of `U_h(𝔤)` on `H_j`: `T_i (H_j) = H_j - a_ji H_i`. -/
@[simp]
theorem braidHom_H (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i j : I) :
    braidHom k C t hC ht i (H k C t j) = H k C t j - C.cartan j i • H k C t i :=
  lift_H _ _ _ _ j

/-- The value of the braid operator `T_i` of `U_h(𝔤)` on the unit `K_j`:
`T_i (K_j) = K_j K_i^(-a_ij)`. -/
theorem map_braidHom_K (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i j : I) :
    Units.map (braidHom k C t hC ht i : UhB k C t →* UhB k C t) (K k C t j) =
      K k C t j * K k C t i ^ (-C.cartan i j) := by
  rw [← expUnit_braidH]
  refine Units.ext ?_
  rw [Units.coe_map, MonoidHom.coe_coe, K_val, map_cartan, expUnit_val, braidHom_H, braidH]

/-- `T_i (E_i) = -F_i K_i` in `U_h(𝔤)`. -/
theorem braidHom_E_self (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I) :
    braidHom k C t hC ht i (E k C t i) = -(F k C t i * (K k C t i : UhB k C t)) := by
  rw [braidHom_E, braidE, if_pos rfl]

/-- `T_i (F_i) = -K_i⁻¹ E_i` in `U_h(𝔤)`. -/
theorem braidHom_F_self (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I) :
    braidHom k C t hC ht i (F k C t i) =
      -((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i) := by
  rw [braidHom_F, braidF, if_pos rfl]

/-- `T_i (E_j) = ∑_{s=0}^{r} (-1)^s q_i^(-s) E_i^(r-s) E_j E_i^(s)` in `U_h(𝔤)`, for `j ≠ i` and
`r = -a_ij`. -/
theorem braidHom_E_of_ne (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) {i j : I}
    (hj : j ≠ i) :
    braidHom k C t hC ht i (E k C t j) =
      ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
        ((-1 : k⟦X⟧) ^ s * (((q k t ^ C.d i) ^ (-(s : ℤ)) : (k⟦X⟧)ˣ) : k⟦X⟧)) •
          (dividedPowerB (q k t ^ C.d i) (E k C t i) ((-C.cartan i j).toNat - s) * E k C t j *
            dividedPowerB (q k t ^ C.d i) (E k C t i) s) := by
  rw [braidHom_E, braidE, if_neg hj]

/-- `T_i (F_j) = ∑_{s=0}^{r} (-1)^s q_i^s F_i^(s) F_j F_i^(r-s)` in `U_h(𝔤)`, for `j ≠ i` and
`r = -a_ij`. -/
theorem braidHom_F_of_ne (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) {i j : I}
    (hj : j ≠ i) :
    braidHom k C t hC ht i (F k C t j) =
      ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
        ((-1 : k⟦X⟧) ^ s * (((q k t ^ C.d i) ^ (s : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧)) •
          (dividedPowerB (q k t ^ C.d i) (F k C t i) s * F k C t j *
            dividedPowerB (q k t ^ C.d i) (F k C t i) ((-C.cartan i j).toNat - s)) := by
  rw [braidHom_F, braidF, if_neg hj]

/-- `T_i (K_j) = K_j K_i^(-a_ij)` in `U_h(𝔤)`, with the integer power of `K_i` written as a
product of natural powers of `K_i` and of `K_i⁻¹`. -/
theorem braidHom_K (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i j : I) :
    braidHom k C t hC ht i (K k C t j : UhB k C t) =
      (K k C t j : UhB k C t) * (K k C t i : UhB k C t) ^ (-C.cartan i j).toNat *
        (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) ^ (C.cartan i j).toNat := by
  have h := congrArg (fun u : (UhB k C t)ˣ => (u : UhB k C t)) (map_braidHom_K hC ht i j)
  simp only [Units.coe_map, MonoidHom.coe_coe, Units.val_mul] at h
  rw [h, Units.val_zpow_eq_pow_toNat_mul, neg_neg, mul_assoc]

/-- `T_i (K_j⁻¹) = K_j⁻¹ K_i^(a_ij)` in `U_h(𝔤)`, with the integer power of `K_i` written as a
product of natural powers of `K_i⁻¹` and of `K_i`. -/
theorem braidHom_K_inv (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i j : I) :
    braidHom k C t hC ht i (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
      (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t) *
          (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) ^ (-C.cartan i j).toNat *
        (K k C t i : UhB k C t) ^ (C.cartan i j).toNat := by
  have hcomm : Commute (K k C t j) (K k C t i) := Units.ext (K_commute_K k C t j i)
  have h1 : (K k C t j * K k C t i ^ (-C.cartan i j))⁻¹ =
      (K k C t j)⁻¹ * (K k C t i)⁻¹ ^ (-C.cartan i j) := by
    rw [mul_inv_rev, ← inv_zpow]
    exact (((hcomm.inv_left.inv_right).zpow_right _).eq).symm
  have h := congrArg (fun u : (UhB k C t)ˣ => ((u⁻¹ : (UhB k C t)ˣ) : UhB k C t))
    (map_braidHom_K hC ht i j)
  simp only [← map_inv, Units.coe_map, MonoidHom.coe_coe] at h
  rw [h, h1, Units.val_mul, Units.val_zpow_eq_pow_toNat_mul, neg_neg, inv_inv, mul_assoc]

end Operator

end UhB

end QuantumGroup
