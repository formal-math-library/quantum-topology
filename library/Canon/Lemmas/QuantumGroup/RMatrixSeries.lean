import Canon.QuantumGroup.QNumber
import Canon.QuantumGroup.WeightModule
import Canon.QuantumInvariant.WeightForm
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The terms of the universal R-matrix along one simple root

Let `C` be a Cartan datum, `s` a unit of a field `k` and `q = s ^ D`, with `D` the determinant of
the Cartan matrix. The terms of the universal R-matrix `R = R₀ Θ` of the quantum group in which
only the index `i` occurs are
`R₀ ∑ q_i ^ (n (n - 1) / 2) (q_i - q_i⁻¹) ^ n / [n]_{q_i}! E_i ^ n ⊗ F_i ^ n`, `q_i = q ^ (d i)`.
This file gives the value of the term of index `n`, followed by the flip, on `v ⊗ w` for `v` of
weight `x` and `w` of weight `y`, and the first properties of these values: they are linear in
`v` and in `w`, and they vanish from the first `n` with `E_i ^ n v = 0` on.

## Main definitions

* `QuantumGroup.rMatrixTerm C s i x y v w n`: the vector
  `q_i ^ (n (n - 1) / 2) (q_i - q_i⁻¹) ^ n / [n]_{q_i}! q ^ (x + n α_i, y - n α_i)` times
  `F_i ^ n w ⊗ E_i ^ n v`.
-/

open scoped TensorProduct

namespace QuantumGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CartanDatum ι)
variable {k : Type*} [Field k] (s : kˣ)
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]

/-- The term of index `n` of the universal R-matrix along the simple root `α_i`, applied to
`v ⊗ w` for `v` of weight `x` and `w` of weight `y`, and followed by the flip: the vector
`q_i ^ (n (n - 1) / 2) (q_i - q_i⁻¹) ^ n / [n]_{q_i}! q ^ (x + n α_i, y - n α_i)` times
`F_i ^ n w ⊗ E_i ^ n v`, where `q = s ^ D`, `q_i = q ^ (d i)` and `q ^ (x, y)` stands for
`s ^ (D (x, y))`. -/
noncomputable def rMatrixTerm (i : ι) (x y : ι → ℤ) (v : V) (w : W) (n : ℕ) : W ⊗[k] V :=
  ((((s ^ C.index) ^ C.d i : kˣ) : k) ^ (n * (n - 1) / 2) *
      ((((s ^ C.index) ^ C.d i : kˣ) : k) - (((s ^ C.index) ^ C.d i)⁻¹ : kˣ)) ^ n /
      qFactorial ((s ^ C.index) ^ C.d i) n *
    ((s ^ C.scaledWeightForm (x + (n : ℤ) • fun j => C.cartan j i)
      (y - (n : ℤ) • fun j => C.cartan j i) : kˣ) : k)) •
    (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i ^ n • w) ⊗ₜ[k]
      (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i ^ n • v)

variable {C s}

/-- The term of index `0` is `q ^ (x, y) • w ⊗ v`. -/
theorem rMatrixTerm_zero (i : ι) (x y : ι → ℤ) (v : V) (w : W) :
    rMatrixTerm C s i x y v w 0 = ((s ^ C.scaledWeightForm x y : kˣ) : k) • w ⊗ₜ[k] v := by
  simp [rMatrixTerm, qFactorial]

/-- The terms are linear in the first vector. -/
theorem rMatrixTerm_smul_left
    [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
    (i : ι) (x y : ι → ℤ) (a : k) (v : V) (w : W) (n : ℕ) :
    rMatrixTerm C s i x y (a • v) w n = a • rMatrixTerm C s i x y v w n := by
  rw [rMatrixTerm, rMatrixTerm, smul_comm _ a v, TensorProduct.tmul_smul, smul_comm]

/-- The terms are linear in the second vector. -/
theorem rMatrixTerm_smul_right
    [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
    (i : ι) (x y : ι → ℤ) (a : k) (v : V) (w : W) (n : ℕ) :
    rMatrixTerm C s i x y v (a • w) n = a • rMatrixTerm C s i x y v w n := by
  rw [rMatrixTerm, rMatrixTerm, smul_comm _ a w, ← TensorProduct.smul_tmul', smul_comm]

/-- The term of index `n` vanishes when `E_i ^ n` kills the first vector. -/
theorem rMatrixTerm_eq_zero (i : ι) (x y : ι → ℤ) {v : V} (w : W) {n : ℕ}
    (h : Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i ^ n • v = 0) :
    rMatrixTerm C s i x y v w n = 0 := by
  rw [rMatrixTerm, h, TensorProduct.tmul_zero, smul_zero]

/-- The term of index `n` vanishes when `F_i ^ n` kills the second vector. -/
theorem rMatrixTerm_eq_zero_right (i : ι) (x y : ι → ℤ) (v : V) {w : W} {n : ℕ}
    (h : Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i ^ n • w = 0) :
    rMatrixTerm C s i x y v w n = 0 := by
  rw [rMatrixTerm, h, TensorProduct.zero_tmul, smul_zero]

omit [Module k V] in
/-- If `E_i ^ M` kills the first vector, so does every higher power. -/
theorem E_pow_smul_eq_zero_of_le (i : ι) {v : V} {M N : ℕ}
    (h : Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i ^ M • v = 0) (hMN : M ≤ N) :
    Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i ^ N • v = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
  rw [add_comm, pow_add, mul_smul, h, smul_zero]

/-- The sum of the terms does not depend on where it stops, once `E_i ^ M` kills the first
vector. -/
theorem sum_range_rMatrixTerm (i : ι) (x y : ι → ℤ) {v : V} (w : W) {M N : ℕ}
    (h : Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i ^ M • v = 0) (hMN : M ≤ N) :
    ∑ n ∈ Finset.range N, rMatrixTerm C s i x y v w n =
      ∑ n ∈ Finset.range M, rMatrixTerm C s i x y v w n := by
  refine (Finset.sum_subset (Finset.range_subset_range.2 hMN) fun n _ hn => ?_).symm
  exact rMatrixTerm_eq_zero i x y w
    (E_pow_smul_eq_zero_of_le i h (not_lt.1 fun h' => hn (Finset.mem_range.2 h')))

end QuantumGroup
