import Canon.Lemmas.QuantumGroup.RMatrixSeries
import Canon.Lemmas.QuantumGroup.Sl2BraidingThree

/-!
# The braiding of the three-dimensional module of quantum `sl₂` as a series

The braiding `QuantumGroup.Sl2BraidingThree.braid` of the three-dimensional module of quantum
`sl₂` with itself is the flip composed with the series
`R₀ ∑ q ^ (n (n - 1) / 2) (q - q⁻¹) ^ n / [n]_q! E ^ n ⊗ F ^ n`: on `v ⊗ w`, for `v` of weight
`x` and `w` of weight `y`, it is the sum of the terms `QuantumGroup.rMatrixTerm` of index `n < N`,
for any `N` with `E ^ N v = 0`. The terms of index `0`, `1` and `2` occur.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Sl2BraidingThree

open Sl2Braiding (datum index_datum scaledWeightForm_datum)

variable {k : Type*} [Field k] (s : kˣ) (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1)

/-- The coordinates of the weights of `e₀`, `e₁` and `e₂`: `2`, `0` and `-2`. -/
def wt (j : Fin 3) : Unit → ℤ := fun _ => ![2, 0, -2] j

/-- A weight vector of the three-dimensional module is zero or a multiple of a basis vector,
whose weight it has. -/
theorem eq_zero_or_exists_eq_smul_e {x : Unit → ℤ} {v : V s hs}
    (hv : v ∈ weightSpace (s ^ datum.index) (RootDatum.rootLattice datum) (V s hs)
      (datum.weight x)) :
    v = 0 ∨ ∃ (j : Fin 3) (a : k), x = wt j ∧ v = a • e s hs j := by
  obtain ⟨a, b, c, rfl⟩ := exists_eq_smul_add s hs v
  rw [mem_weightSpace_iff] at hv
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · by_cases hc : c = 0
      · left
        rw [ha, hb, hc, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
      · right
        refine ⟨2, c, funext fun _ => hv.2.2.resolve_left hc, ?_⟩
        rw [ha, hb, zero_smul, zero_smul, zero_add, zero_add]
    · right
      have hx : x () = 0 := hv.2.1.resolve_left hb
      have hc : c = 0 := hv.2.2.resolve_right (by omega)
      refine ⟨1, b, funext fun _ => hx, ?_⟩
      rw [ha, hc, zero_smul, zero_smul, zero_add, add_zero]
  · right
    have hx : x () = 2 := hv.1.resolve_left ha
    have hb : b = 0 := hv.2.1.resolve_right (by omega)
    have hc : c = 0 := hv.2.2.resolve_right (by omega)
    refine ⟨0, a, funext fun _ => hx, ?_⟩
    rw [hb, hc, zero_smul, zero_smul, add_zero, add_zero]

/-- The basis vectors are not zero. -/
theorem e_ne_zero (j : Fin 3) : e s hs j ≠ 0 := by
  rw [← basis_apply]
  exact Module.Basis.ne_zero _ _

/-- The braiding on the tensors of basis vectors is the sum of the terms of the series. -/
theorem braid_series_e (i j : Fin 3) (N : ℕ)
    (hN : Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) () ^ N • e s hs i = 0) :
    braid s hs (e s hs i ⊗ₜ[k] e s hs j) =
      ∑ n ∈ Finset.range N, rMatrixTerm datum s () (wt i) (wt j) (e s hs i) (e s hs j) n := by
  have hd : datum.d () = 1 := rfl
  have hc : datum.cartan () () = 2 := rfl
  have h2 : (s : k) ^ 2 + ((s : k) ^ 2)⁻¹ ≠ 0 := two_ne_zero s hs
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  fin_cases i
  · have h1 : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with rfl | h
      · rw [pow_zero, one_smul] at hN
        exact absurd hN (e_ne_zero s hs 0)
      · exact h
    have hE : Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) () ^ 1 • e s hs 0 = 0 := by
      rw [pow_one, E_smul_e_zero]
    rw [show ((⟨0, by omega⟩ : Fin 3)) = 0 from rfl, sum_range_rMatrixTerm () _ _ _ hE h1,
      Finset.sum_range_one, rMatrixTerm_zero, scaledWeightForm_datum, braid_tmul]
    fin_cases j <;> simp [wt, zpow_ofNat, zpow_neg]
  · have hN2 : 2 ≤ N := by
      rcases N with _ | _ | N
      · rw [pow_zero, one_smul] at hN
        exact absurd hN (e_ne_zero s hs 1)
      · rw [pow_one] at hN
        erw [E_smul_e_one] at hN
        exact absurd hN (smul_ne_zero h2 (e_ne_zero s hs 0))
      · omega
    have hE : Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) () ^ 2 • e s hs 1 = 0 := by
      rw [pow_two, mul_smul, E_smul_e_one, smul_algebra_smul_comm, E_smul_e_zero, smul_zero]
    rw [show ((⟨1, by omega⟩ : Fin 3)) = 1 from rfl, sum_range_rMatrixTerm () _ _ _ hE hN2,
      Finset.sum_range_succ, Finset.sum_range_one, rMatrixTerm_zero, scaledWeightForm_datum,
      braid_tmul]
    fin_cases j
    · simp [rMatrixTerm, wt, scaledWeightForm_datum, E_smul_e_one, F_smul_e_zero, qFactorial,
        qInt, index_datum, hd, hc, smul_smul, TensorProduct.tmul_smul]
      match_scalars
      ring
    · simp [rMatrixTerm, wt, scaledWeightForm_datum, E_smul_e_one, F_smul_e_one, qFactorial,
        qInt, index_datum, hd, hc, smul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      congr 2
      field_simp
      ring
    · simp [rMatrixTerm, wt, scaledWeightForm_datum, E_smul_e_one, F_smul_e_two, qFactorial,
        qInt, index_datum, hd, hc, TensorProduct.tmul_smul]
  · have hN3 : 3 ≤ N := by
      rcases N with _ | _ | _ | N
      · rw [pow_zero, one_smul] at hN
        exact absurd hN (e_ne_zero s hs 2)
      · rw [pow_one] at hN
        erw [E_smul_e_two] at hN
        exact absurd hN (e_ne_zero s hs 1)
      · rw [pow_two, mul_smul] at hN
        erw [E_smul_e_two, E_smul_e_one] at hN
        exact absurd hN (smul_ne_zero h2 (e_ne_zero s hs 0))
      · omega
    have hE : Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) () ^ 3 • e s hs 2 = 0 := by
      rw [pow_succ, pow_two, mul_smul, mul_smul, E_smul_e_two, E_smul_e_one,
        smul_algebra_smul_comm, E_smul_e_zero, smul_zero]
    have hE2 : Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) () ^ 2 • e s hs 2 =
        ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹) • e s hs 0 := by
      rw [pow_two, mul_smul, E_smul_e_two, E_smul_e_one]
    rw [show ((⟨2, by omega⟩ : Fin 3)) = 2 from rfl, sum_range_rMatrixTerm () _ _ _ hE hN3,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, rMatrixTerm_zero,
      scaledWeightForm_datum, braid_tmul]
    have hF0 : Uq.F k (s ^ datum.index) (RootDatum.rootLattice datum) () ^ 2 • e s hs 0 =
        ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹) • e s hs 2 := by
      rw [pow_two, mul_smul, F_smul_e_zero, F_smul_e_one]
    have hF1 : Uq.F k (s ^ datum.index) (RootDatum.rootLattice datum) () ^ 2 • e s hs 1 = 0 := by
      rw [pow_two, mul_smul, F_smul_e_one, smul_algebra_smul_comm, F_smul_e_two, smul_zero]
    have hF2 : Uq.F k (s ^ datum.index) (RootDatum.rootLattice datum) () ^ 2 • e s hs 2 = 0 := by
      rw [pow_two, mul_smul, F_smul_e_two, smul_zero]
    fin_cases j
    · simp [rMatrixTerm, wt, scaledWeightForm_datum, E_smul_e_two, hE2, F_smul_e_zero, hF0,
        qFactorial, qInt, index_datum, hd, hc, smul_smul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', Finset.prod_range_succ, Finset.sum_range_succ]
      congr 2
      field_simp
    · simp [rMatrixTerm, wt, scaledWeightForm_datum, E_smul_e_two, hE2, F_smul_e_one, hF1,
        qFactorial, qInt, index_datum, hd, hc, smul_smul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', Finset.prod_range_succ, Finset.sum_range_succ]
      congr 2
      ring
    · simp [rMatrixTerm, wt, scaledWeightForm_datum, E_smul_e_two, hE2, F_smul_e_two, hF2,
        qFactorial, qInt, index_datum, hd, hc, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', Finset.prod_range_succ, Finset.sum_range_succ]

/-- The braiding is the flip composed with the series of the R-matrix: on `v ⊗ w`, for `v` of
weight `x` and `w` of weight `y`, it is the sum of the terms of index `n < N`, for any `N` with
`E ^ N v = 0`. -/
theorem braid_series (x y : Unit → ℤ) (v w : V s hs) (N : ℕ)
    (hv : v ∈ weightSpace (s ^ datum.index) (RootDatum.rootLattice datum) (V s hs)
      (datum.weight x))
    (hN : Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) () ^ N • v = 0)
    (hw : w ∈ weightSpace (s ^ datum.index) (RootDatum.rootLattice datum) (V s hs)
      (datum.weight y)) :
    braid s hs (v ⊗ₜ[k] w) = ∑ n ∈ Finset.range N, rMatrixTerm datum s () x y v w n := by
  rcases eq_zero_or_exists_eq_smul_e s hs hv with rfl | ⟨i, a, rfl, rfl⟩
  · simp [rMatrixTerm]
  rcases eq_zero_or_exists_eq_smul_e s hs hw with rfl | ⟨j, b, rfl, rfl⟩
  · simp [rMatrixTerm]
  by_cases ha : a = 0
  · subst ha
    simp [rMatrixTerm]
  have hN' : Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) () ^ N • e s hs i = 0 := by
    rw [smul_algebra_smul_comm] at hN
    exact (smul_eq_zero.1 hN).resolve_left ha
  simp only [rMatrixTerm_smul_left, rMatrixTerm_smul_right, ← Finset.smul_sum]
  rw [TensorProduct.smul_tmul_smul, map_smul, braid_series_e s hs i j N hN', smul_smul,
    mul_comm]

end Sl2BraidingThree

end QuantumGroup
