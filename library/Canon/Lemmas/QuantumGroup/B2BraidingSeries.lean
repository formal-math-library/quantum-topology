import Canon.Lemmas.QuantumGroup.B2Braiding
import Canon.Lemmas.QuantumGroup.RMatrixSeries

/-!
# The braiding of the spin module of quantum `so₅` and the series along a simple root

For the braiding `QuantumGroup.B2Braiding.braid` of the spin module of type `B₂` with itself, the
terms of the universal R-matrix along one simple root `α_i` give the value on `v ⊗ w` whenever
`v` is a weight vector such that every `E_j` with `j ≠ i` kills all the `E_i ^ n v`: it is the
sum of the terms `QuantumGroup.rMatrixTerm` of index `n < N`, for any `N` with `E_i ^ N v = 0`.
Among the basis vectors this holds for `e₀` and both simple roots, and for `e₁` and the short
simple root `α₀`, where the term of index `1` occurs.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace B2Braiding

open CartanDatum (typeB2)

variable {k : Type*} [Field k] (s : kˣ) (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1)

/-- The braiding on the tensors of basis vectors is the sum of the terms of the series along the
simple root `α_i`, when every `E_j` with `j ≠ i` kills the vectors `E_i ^ n e_b`. -/
theorem braid_series_e (i : Fin 2) (b l : Fin 4) (N : ℕ)
    (hH : ∀ j, j ≠ i → ∀ n : ℕ, Uq.E k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) j •
      Uq.E k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i ^ n • e s hs b = 0)
    (hN : Uq.E k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i ^ N • e s hs b = 0) :
    braid s hs (e s hs b ⊗ₜ[k] e s hs l) =
      ∑ n ∈ Finset.range N, rMatrixTerm typeB2 s i (wt b) (wt l) (e s hs b) (e s hs l) n := by
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  have hN0 : N ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_smul] at hN
    exact e_ne_zero s hs b hN
  fin_cases b
  · -- `e₀` is killed by `E₀` and `E₁`
    have hE : Uq.E k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i ^ 1 • e s hs 0 = 0 := by
      rw [pow_one, E_smul_e]
      fin_cases i <;> rfl
    rw [show ((⟨0, by omega⟩ : Fin 4)) = 0 from rfl,
      sum_range_rMatrixTerm i _ _ _ hE (Nat.one_le_iff_ne_zero.2 hN0),
      Finset.sum_range_one, rMatrixTerm_zero, scaledWeightForm_typeB2, braid_tmul]
    fin_cases l <;>
      simp only [wt, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
      norm_num
  · fin_cases i
    · -- `e₁` and the short root: `E₀ e₁ = e₀`, and `E₁` kills `e₁` and `e₀`
      have h2 : 2 ≤ N := by
        rcases N with _ | _ | N
        · exact absurd rfl hN0
        · rw [pow_one] at hN
          erw [E_smul_e] at hN
          exact absurd hN (e_ne_zero s hs 0)
        · omega
      have hE1 : Uq.E k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) 0 • e s hs 1 =
          e s hs 0 := by
        rw [E_smul_e]
        rfl
      have hE : Uq.E k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) 0 ^ 2 • e s hs 1 =
          0 := by
        rw [pow_two, mul_smul, hE1, E_smul_e]
        rfl
      rw [show ((⟨0, by omega⟩ : Fin 2)) = 0 from rfl, show ((⟨1, by omega⟩ : Fin 4)) = 1 from rfl,
        sum_range_rMatrixTerm 0 _ _ _ hE h2, Finset.sum_range_succ, Finset.sum_range_one,
        rMatrixTerm_zero, scaledWeightForm_typeB2, braid_tmul]
      have hd : typeB2.d 0 = 1 := rfl
      have hc : typeB2.cartan = !![2, -2; -1, 2] := by decide
      fin_cases l
      · simp [rMatrixTerm, wt, scaledWeightForm_typeB2, hE1, F_smul_e, qFactorial, qInt,
          index_typeB2, hd, hc]
      · simp [rMatrixTerm, wt, scaledWeightForm_typeB2, hE1, F_smul_e, qFactorial, qInt,
          index_typeB2, hd, hc]
      · simp [rMatrixTerm, wt, scaledWeightForm_typeB2, hE1, F_smul_e, qFactorial, qInt,
          index_typeB2, hd, hc, mul_comm]
      · simp [rMatrixTerm, wt, scaledWeightForm_typeB2, hE1, F_smul_e, qFactorial, qInt,
          index_typeB2, hd, hc]
    · have h := hH 0 (by decide) 0
      rw [pow_zero, one_smul, E_smul_e] at h
      exact absurd h (e_ne_zero s hs 0)
  · fin_cases i
    · have h := hH 1 (by decide) 0
      rw [pow_zero, one_smul, E_smul_e] at h
      exact absurd h (e_ne_zero s hs 1)
    · have h := hH 0 (by decide) 1
      rw [pow_one] at h
      erw [E_smul_e, E_smul_e] at h
      exact absurd h (e_ne_zero s hs 0)
  · fin_cases i
    · have h := hH 1 (by decide) 1
      rw [pow_one] at h
      erw [E_smul_e, E_smul_e] at h
      exact absurd h (e_ne_zero s hs 1)
    · have h := hH 0 (by decide) 0
      rw [pow_zero, one_smul, E_smul_e] at h
      exact absurd h (e_ne_zero s hs 2)

/-- The braiding and the series along a simple root: on `v ⊗ w`, for `v` of weight `x` such that
every `E_j` with `j ≠ i` kills the vectors `E_i ^ n v`, and `w` of weight `y`, the braiding is
the sum of the terms of index `n < N` of the series along `α_i`, for any `N` with
`E_i ^ N v = 0`. -/
theorem braid_series (i : Fin 2) (x y : Fin 2 → ℤ) (v w : V s hs) (N : ℕ)
    (hv : v ∈ weightSpace (s ^ typeB2.index) (RootDatum.rootLattice typeB2) (V s hs)
      (typeB2.weight x))
    (hH : ∀ j, j ≠ i → ∀ n : ℕ, Uq.E k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) j •
      Uq.E k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i ^ n • v = 0)
    (hN : Uq.E k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i ^ N • v = 0)
    (hw : w ∈ weightSpace (s ^ typeB2.index) (RootDatum.rootLattice typeB2) (V s hs)
      (typeB2.weight y)) :
    braid s hs (v ⊗ₜ[k] w) = ∑ n ∈ Finset.range N, rMatrixTerm typeB2 s i x y v w n := by
  rcases eq_zero_or_exists_eq_smul_e s hs hv with rfl | ⟨b, rfl, a, rfl⟩
  · simp [rMatrixTerm]
  rcases eq_zero_or_exists_eq_smul_e s hs hw with rfl | ⟨l, rfl, c, rfl⟩
  · simp [rMatrixTerm]
  by_cases ha : a = 0
  · subst ha
    simp [rMatrixTerm]
  have hN' : Uq.E k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i ^ N • e s hs b = 0 := by
    rw [smul_algebra_smul_comm] at hN
    exact (smul_eq_zero.1 hN).resolve_left ha
  have hH' : ∀ j, j ≠ i → ∀ n : ℕ, Uq.E k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) j •
      Uq.E k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i ^ n • e s hs b = 0 := by
    intro j hj n
    have h := hH j hj n
    rw [smul_algebra_smul_comm, smul_algebra_smul_comm] at h
    exact (smul_eq_zero.1 h).resolve_left ha
  simp only [rMatrixTerm_smul_left, rMatrixTerm_smul_right, ← Finset.smul_sum]
  rw [TensorProduct.smul_tmul_smul, map_smul, braid_series_e s hs i b l N hH' hN', smul_smul,
    mul_comm]

end B2Braiding

end QuantumGroup
