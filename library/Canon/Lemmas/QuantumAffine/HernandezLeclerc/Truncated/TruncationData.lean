/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.Exponents
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.HighestRational
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.ResidueData

/-!
# The residue data of a truncation

For a monomial `m` in the variables of `C_1` with multiplicities `a`, `b` of `Y (k, q ^ ξ)` and
`Y (k, q ^ (ξ + 2))` at the node `k`, the point `c k = q ^ (ξ k + 1)` is a pole of order `a` and
a zero of order `b` of the eigenvalue series.  If `a = 0` both are raised by one, the rational
function being multiplied and divided by `z - c k`, so that every node has a pole.

## Main definitions

* `QuantumGroup.QuantumAffine.truncationData`: the data.

## Main statements

* `QuantumGroup.QuantumAffine.truncationData_order`: the difference of the orders.
-/

open Polynomial

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {n : ℕ} {C : CartanDatum (Fin n)} {q : ℂˣ}

/-- Two powers of `q` with different exponents differ. -/
theorem coe_zpow_ne (hq : ¬ IsOfFinOrder q) {x y : ℤ} (h : x ≠ y) :
    ((q ^ x : ℂˣ) : ℂ) ≠ ((q ^ y : ℂˣ) : ℂ) := fun he =>
  h (injective_zpow_iff_not_isOfFinOrder.mpr hq (Units.ext he))

/-- In a simply laced bipartite diagram two nodes without an edge into the first do not exchange,
unless the first is a source and the second a target. -/
theorem cartan_eq_zero_of_notMem_bipartiteEdges (hd : C.IsSymmetric) {I₀ : Finset (Fin n)}
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) {k l : Fin n} (hkl : k ≠ l)
    (he : (l, k) ∉ bipartiteEdges C I₀) (h : k ∉ I₀ ∨ l ∈ I₀) : C.cartan k l = 0 := by
  by_contra h0
  have hlt := lt_of_le_of_ne (C.cartan_nonpos k l hkl) h0
  have hsym := C.symm k l
  rw [hd k, hd l, Nat.cast_one, one_mul, one_mul] at hsym
  have := hI₀ k l hlt
  rw [mem_bipartiteEdges, ← hsym] at he
  tauto

/-- The degree of the exchange along an edge is `q`. -/
theorem exchangeDegree_of_mem_bipartiteEdges (hC : C.IsFiniteType) (hd : C.IsSymmetric)
    {I₀ : Finset (Fin n)} {i j : Fin n} (he : (i, j) ∈ bipartiteEdges C I₀) :
    LoopAction.exchangeDegree (fun i j => C.cartan i j) C.d q j i = (q : ℂ) := by
  have hlt : C.cartan i j < 0 := (mem_bipartiteEdges.mp he).2
  have hne : i ≠ j := fun h => absurd hlt (by rw [h, C.cartan_diag]; norm_num)
  have h1 := neg_one_le_cartan_of_isSymmetric hC hd hne
  have hsym := C.symm i j
  rw [hd i, hd j, Nat.cast_one, one_mul, one_mul] at hsym
  rw [LoopAction.exchangeDegree, hd j, ← hsym, show C.cartan i j = -1 by omega]
  norm_num

/-- **The residue data of the truncation at `m`.** -/
noncomputable def truncationData (hC : C.IsFiniteType) (hd : C.IsSymmetric)
    {I₀ : Finset (Fin n)} (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    (hq : ¬ IsOfFinOrder q) {m : Fin n × ℂˣ →₀ ℤ} (hnn : ∀ x, 0 ≤ m x)
    (hsupp : ∀ x, m x ≠ 0 → x ∈ categoryVariables q (bipartiteHeight I₀) 1) :
    ResidueData ℂ (Fin n) where
  targets := Finset.univ \ I₀
  edges := bipartiteEdges C I₀
  degree := LoopAction.exchangeDegree (fun i j => C.cartan i j) C.d q
  ratio := ((q ^ (-2 : ℤ) : ℂˣ) : ℂ)
  point k := (truncationPoint q I₀ k : ℂ)
  series i := PowerSeries.mk fun k => monomialEigen C.d q m (.inl (i, k))
  zeroMode i := monomialEigen C.d q m (.inr (i, 0))
  scalar i := ((q : ℂ) ^ C.d i - ((q : ℂ) ^ C.d i)⁻¹)⁻¹
  zeroOrder k := (m (k, q ^ (bipartiteHeight I₀ k + 2))).toNat +
    (1 - (m (k, q ^ bipartiteHeight I₀ k)).toNat)
  poleOrder k := (m (k, q ^ bipartiteHeight I₀ k)).toNat +
    (1 - (m (k, q ^ bipartiteHeight I₀ k)).toNat)
  num k := Polynomial.C ((q : ℂ) ^ ((m (k, q ^ bipartiteHeight I₀ k)).toNat +
      (m (k, q ^ (bipartiteHeight I₀ k + 2))).toNat)) *
    (X - Polynomial.C ((q ^ (bipartiteHeight I₀ k - 1) : ℂˣ) : ℂ)) ^
      (m (k, q ^ bipartiteHeight I₀ k)).toNat
  den k := (X - Polynomial.C ((q ^ (bipartiteHeight I₀ k + 3) : ℂˣ) : ℂ)) ^
    (m (k, q ^ (bipartiteHeight I₀ k + 2))).toNat
  edge_source e he := by simpa using (mem_bipartiteEdges.mp he).1
  edge_target e he := by simpa using notMem_of_mem_bipartiteEdges hI₀ he
  point_ne_zero k := (truncationPoint q I₀ k).ne_zero
  ratio_ne_zero := Units.ne_zero _
  ratio_ne_one := by
    rw [← Units.val_one, ← zpow_zero q]
    exact coe_zpow_ne hq (by norm_num)
  degree_self k := by
    rw [LoopAction.exchangeDegree, hd k, C.cartan_diag]
    norm_num
  degree_edge i j he := by
    rw [exchangeDegree_of_mem_bipartiteEdges hC hd he, truncationPoint, truncationPoint,
      bipartiteHeight, bipartiteHeight, if_pos (show i ∈ I₀ from (mem_bipartiteEdges.mp he).1),
      if_neg (show j ∉ I₀ from notMem_of_mem_bipartiteEdges hI₀ he), ← Units.val_mul,
      ← zpow_one_add]
    norm_num
  degree_edge_ne i j he := by
    rw [exchangeDegree_of_mem_bipartiteEdges hC hd he, truncationPoint, truncationPoint,
      bipartiteHeight, bipartiteHeight, if_pos (show i ∈ I₀ from (mem_bipartiteEdges.mp he).1),
      if_neg (show j ∉ I₀ from notMem_of_mem_bipartiteEdges hI₀ he), ← Units.val_mul,
      ← zpow_one_add]
    exact coe_zpow_ne hq (by norm_num)
  degree_eq_one k l hkl he h := by
    rw [LoopAction.exchangeDegree, cartan_eq_zero_of_notMem_bipartiteEdges hd hI₀ hkl he
      (by simpa using h), mul_zero, neg_zero, zpow_zero, Units.val_one]
  scalar_ne_zero i := inv_ne_zero (qPow_sub_inv_ne_zero (C := C) hq i)
  poleOrder_pos k := by omega
  num_eval k := by
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    refine mul_ne_zero (pow_ne_zero _ q.ne_zero) (pow_ne_zero _ (sub_ne_zero.mpr ?_))
    exact coe_zpow_ne hq (by omega)
  den_eval k := by
    simp only [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (coe_zpow_ne hq (by omega)))
  den_monic k := (monic_X_sub_C _).pow _
  rational k := by
    set a := (m (k, q ^ bipartiteHeight I₀ k)).toNat with hadef
    set b := (m (k, q ^ (bipartiteHeight I₀ k + 2))).toNat with hbdef
    have h := isRationalSeries_categoryVariables hd hq hsupp
      (Int.toNat_of_nonneg (hnn (k, q ^ bipartiteHeight I₀ k))).symm
      (Int.toNat_of_nonneg (hnn (k, q ^ (bipartiteHeight I₀ k + 2)))).symm
    rw [← hadef, ← hbdef] at h
    -- a factor `z - c k` above and below changes nothing
    have hp : IsRationalSeries (1 : PowerSeries ℂ) 1
        ((X - Polynomial.C ((truncationPoint q I₀ k : ℂˣ) : ℂ)) ^ (1 - a))
        ((X - Polynomial.C ((truncationPoint q I₀ k : ℂˣ) : ℂ)) ^ (1 - a)) :=
      ⟨(monic_X_sub_C _).pow _, le_rfl, one_mul _, (one_mul _).symm⟩
    have e0 : (q : ℂ) * (q ^ bipartiteHeight I₀ k : ℂˣ) = (truncationPoint q I₀ k : ℂˣ) := by
      rw [truncationPoint, zpow_add_one, Units.val_mul, mul_comm]
    have e2 : (q : ℂ) * (q ^ (bipartiteHeight I₀ k + 2) : ℂˣ) =
        ((q ^ (bipartiteHeight I₀ k + 3) : ℂˣ) : ℂ) := by
      rw [show bipartiteHeight I₀ k + 3 = bipartiteHeight I₀ k + 2 + 1 by ring, zpow_add_one,
        Units.val_mul, mul_comm]
    have e1 : ∀ x : ℤ, Polynomial.C (q : ℂ) * X - Polynomial.C ((q ^ x : ℂˣ) : ℂ) =
        Polynomial.C (q : ℂ) * (X - Polynomial.C ((q ^ (x - 1) : ℂˣ) : ℂ)) := fun x => by
      rw [mul_sub, ← Polynomial.C_mul, zpow_sub_one, Units.val_mul, Units.val_inv_eq_inv_val,
        mul_left_comm, mul_inv_cancel₀ q.ne_zero, mul_one]
    have h' := h.mul hp
    rw [mul_one, mul_one, e0, e2, e1, e1,
      show bipartiteHeight I₀ k + 2 - 1 = bipartiteHeight I₀ k + 1 by ring,
      show q ^ (bipartiteHeight I₀ k + 1) = truncationPoint q I₀ k from rfl] at h'
    convert h' using 1
    · rfl
    · rw [pow_add (q : ℂ), map_mul, map_pow, map_pow, mul_pow, mul_pow, pow_add]
      ring
    · rw [pow_add, mul_right_comm]

/-- The difference of the orders of pole and zero. -/
theorem truncationData_order (hC : C.IsFiniteType) (hd : C.IsSymmetric) {I₀ : Finset (Fin n)}
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q)
    {m : Fin n × ℂˣ →₀ ℤ} (hnn : ∀ x, 0 ≤ m x)
    (hsupp : ∀ x, m x ≠ 0 → x ∈ categoryVariables q (bipartiteHeight I₀) 1) (k : Fin n) :
    ((truncationData hC hd hI₀ hq hnn hsupp).poleOrder k : ℤ) -
        (truncationData hC hd hI₀ hq hnn hsupp).zeroOrder k =
      if k ∈ I₀ then truncationExponents q I₀ m k else -truncationExponents q I₀ m k := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_nat_eq_truncationExponents I₀ hnn (q := q) k
  simp only [truncationData, ha, hb, Int.toNat_natCast, h]
  split_ifs <;> push_cast <;> ring

end QuantumGroup.QuantumAffine
