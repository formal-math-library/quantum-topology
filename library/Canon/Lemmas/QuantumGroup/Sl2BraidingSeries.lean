import Canon.Lemmas.QuantumGroup.RMatrixSeries
import Canon.Lemmas.QuantumGroup.Sl2Braiding

/-!
# The braiding of the two-dimensional module of quantum `sl₂` as a series

The braiding `QuantumGroup.Sl2Braiding.braid` of the two-dimensional module of quantum `sl₂` with
itself is the flip composed with the series
`R₀ ∑ q ^ (n (n - 1) / 2) (q - q⁻¹) ^ n / [n]_q! E ^ n ⊗ F ^ n`: on `v ⊗ w`, for `v` of weight
`x` and `w` of weight `y`, it is the sum of the terms `QuantumGroup.rMatrixTerm` of index `n < N`,
for any `N` with `E ^ N v = 0`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Sl2Braiding

variable {k : Type*} [Field k] (s : kˣ) (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1)

/-- The coordinates of the weights of `e₀` and `e₁`: `1` and `-1`. -/
def wt (j : Fin 2) : Unit → ℤ := fun _ => ![1, -1] j

/-- A weight vector of the two-dimensional module is zero or a multiple of a basis vector, whose
weight it has. -/
theorem eq_zero_or_exists_eq_smul_e {x : Unit → ℤ} {v : V s hs}
    (hv : v ∈ weightSpace (s ^ datum.index) (RootDatum.rootLattice datum) (V s hs)
      (datum.weight x)) :
    v = 0 ∨ ∃ (j : Fin 2) (a : k), x = wt j ∧ v = a • e s hs j := by
  obtain ⟨a, b, rfl⟩ := exists_eq_smul_add s hs v
  rw [mem_weightSpace_iff] at hv
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · left
      rw [ha, hb, zero_smul, zero_smul, add_zero]
    · right
      refine ⟨1, b, funext fun _ => ?_, ?_⟩
      · exact hv.2.resolve_left hb
      · rw [ha, zero_smul, zero_add]
  · right
    have hx : x () = 1 := hv.1.resolve_left ha
    have hb : b = 0 := hv.2.resolve_right (by omega)
    refine ⟨0, a, funext fun _ => hx, ?_⟩
    rw [hb, zero_smul, add_zero]

/-- The basis vectors are not zero. -/
theorem e_ne_zero (j : Fin 2) : e s hs j ≠ 0 := by
  rw [← basis_apply]
  exact Module.Basis.ne_zero _ _

/-- The braiding on the tensors of basis vectors is the sum of the terms of the series. -/
theorem braid_series_e (i j : Fin 2) (N : ℕ)
    (hN : Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) () ^ N • e s hs i = 0) :
    braid s hs (e s hs i ⊗ₜ[k] e s hs j) =
      ∑ n ∈ Finset.range N, rMatrixTerm datum s () (wt i) (wt j) (e s hs i) (e s hs j) n := by
  fin_cases i
  · have h1 : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with rfl | h
      · rw [pow_zero, one_smul] at hN
        exact absurd hN (e_ne_zero s hs 0)
      · exact h
    have hE : Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) () ^ 1 • e s hs 0 = 0 := by
      rw [pow_one, E_smul_e_zero]
    rw [show ((⟨0, by omega⟩ : Fin 2)) = 0 from rfl, sum_range_rMatrixTerm () _ _ _ hE h1,
      Finset.sum_range_one, rMatrixTerm_zero, scaledWeightForm_datum]
    fin_cases j
    · rw [show ((⟨0, by omega⟩ : Fin 2)) = 0 from rfl, braid_zero_zero]
      simp [wt]
    · rw [show ((⟨1, by omega⟩ : Fin 2)) = 1 from rfl, braid_zero_one]
      simp [wt]
  · have h2 : 2 ≤ N := by
      rcases N with _ | _ | N
      · rw [pow_zero, one_smul] at hN
        exact absurd hN (e_ne_zero s hs 1)
      · rw [pow_one] at hN
        erw [E_smul_e_one] at hN
        exact absurd hN (e_ne_zero s hs 0)
      · omega
    have hE : Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) () ^ 2 • e s hs 1 = 0 := by
      rw [pow_two, mul_smul, E_smul_e_one, E_smul_e_zero]
    rw [show ((⟨1, by omega⟩ : Fin 2)) = 1 from rfl, sum_range_rMatrixTerm () _ _ _ hE h2,
      Finset.sum_range_succ, Finset.sum_range_one, rMatrixTerm_zero, scaledWeightForm_datum]
    fin_cases j
    · rw [show ((⟨0, by omega⟩ : Fin 2)) = 0 from rfl, braid_one_zero]
      have hd : datum.d () = 1 := rfl
      have hc : datum.cartan () () = 2 := rfl
      simp [rMatrixTerm, wt, scaledWeightForm_datum, E_smul_e_one, F_smul_e_zero, qFactorial,
        qInt, index_datum, hd, hc, smul_smul, mul_comm]
    · rw [show ((⟨1, by omega⟩ : Fin 2)) = 1 from rfl, braid_one_one]
      simp [rMatrixTerm, wt, scaledWeightForm_datum, E_smul_e_one, F_smul_e_one, qFactorial,
        qInt]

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

end Sl2Braiding

end QuantumGroup
