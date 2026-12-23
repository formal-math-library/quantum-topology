/-
Matrices over a field with a valuation ring, and the trace of their logarithmic derivatives.
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Triangular matrices over a field with a valuation ring

An invertible matrix over a field with a valuation ring is the product of a matrix that is
invertible over the ring and a triangular one.  So for a derivation that keeps the value of every
element or increases it, traces of the logarithmic derivative of the matrix against suitable
matrices over the ring lie in the ring.

## Main results

* `StatementNotions.exists_eq_mul_blockTriangular`: the decomposition.
* `StatementNotions.trace_map_mul_mem`: the traces.
-/

open Matrix

namespace StatementNotions

variable {k K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι] (O : ValuationSubring K)

/-- **Row reduction over a valuation ring**: some matrix that is invertible over the ring carries a
given one to a triangular one. -/
theorem exists_isUnit_mul_blockTriangular (A : Matrix ι ι K) :
    ∃ Q : Matrix ι ι O, IsUnit Q ∧ (O.subtype.mapMatrix Q * A).BlockTriangular id := by
  suffices h : ∀ s : Finset ι, ∃ Q : Matrix ι ι O, IsUnit Q ∧ ∀ c ∈ s, ∀ i, c < i →
      (O.subtype.mapMatrix Q * A) i c = 0 by
    obtain ⟨Q, hQ, h⟩ := h .univ
    exact ⟨Q, hQ, fun i c => h c (Finset.mem_univ c) i⟩
  intro s
  induction s using Finset.induction_on_max with
  | empty => exact ⟨1, isUnit_one, by simp⟩
  | insert a s hs ih =>
    obtain ⟨Q, hQ, h⟩ := ih
    set B := O.subtype.mapMatrix Q * A
    -- move an entry of greatest value to the diagonal
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (a ≤ ·))
      (fun i => O.valuation (B i a)) ⟨a, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hmax
    let σ := Equiv.swap a p
    have hσ : ∀ i, a ≤ i → a ≤ σ i := fun i hi => by
      simp only [σ, Equiv.swap_apply_def]
      split_ifs
      exacts [hp, le_rfl, hi]
    have hσ' : ∀ i, i < a → σ i = i := fun i hi =>
      Equiv.swap_apply_of_ne_of_ne hi.ne (hi.trans_le hp).ne
    let B' := B.submatrix σ id
    have hB' : B' a = B p := funext fun c => by simp [B', σ]
    -- subtract multiples of its row from the rows below
    have hu : ∀ i, a < i → B' i a / B' a a ∈ O := fun i hi => by
      rw [← O.valuation_le_one_iff, map_div₀, hB']
      exact div_le_one_of_le₀ (hmax _ (hσ i hi.le)) zero_le
    let u (i : ι) : O := if hi : a < i then ⟨_, hu i hi⟩ else 0
    refine ⟨(1 - vecMulVec u (Pi.single a 1)) * σ.permMatrix O * Q, ?_, fun c hc i hi => ?_⟩
    · refine (IsUnit.mul ?_ ?_).mul hQ
      · refine IsNilpotent.isUnit_one_sub ⟨2, ?_⟩
        rw [sq, vecMulVec_mul_vecMulVec]
        simp [u]
      · rw [Matrix.isUnit_iff_isUnit_det, det_permutation]
        exact (Equiv.Perm.sign σ).isUnit.map (Int.castRingHom O)
    · have key : (O.subtype.mapMatrix ((1 - vecMulVec u (Pi.single a 1)) * σ.permMatrix O * Q) * A :
          Matrix ι ι K) i c = B' i c - u i * B' a c := by
        rw [mul_assoc, PEquiv.toMatrix_toPEquiv_mul, sub_mul, one_mul, vecMulVec_mul,
          single_one_vecMul, map_sub, sub_mul, Matrix.sub_apply]
        congr 1
        simp [Matrix.mul_apply, vecMulVec_apply, Finset.mul_sum, mul_assoc, B', B]
      rw [key]
      obtain hia | hia := lt_or_ge i a
      · have hc' := (Finset.mem_insert.1 hc).resolve_left (hi.trans hia).ne
        simp [u, hia.not_gt, B', hσ' i hia, h c hc' i hi]
      · obtain rfl | hc' := Finset.mem_insert.1 hc
        · rw [show (u i : K) = B' i c / B' c c by simp [u, hi], div_mul_cancel_of_imp, sub_self]
          intro h₀
          have := hmax _ (hσ i hi.le)
          rw [← hB', h₀, map_zero] at this
          exact (map_eq_zero _).1 (le_zero_iff.1 this)
        · simp [B', h c hc' _ ((hs c hc').trans_le (hσ i hia)),
            h c hc' _ ((hs c hc').trans_le (hσ a le_rfl))]

/-- **Matrices over a field with a valuation ring** are products of a matrix that is invertible over
the ring and a triangular one. -/
theorem exists_eq_mul_blockTriangular {A A' : Matrix ι ι K} (hA : A * A' = 1) :
    ∃ P P' T T' : Matrix ι ι K, P * P' = 1 ∧ T * T' = 1 ∧ A = P * T ∧ (∀ i j, P i j ∈ O) ∧
      (∀ i j, P' i j ∈ O) ∧ T.BlockTriangular id ∧ T'.BlockTriangular id := by
  obtain ⟨_, ⟨Q, rfl⟩, hQ⟩ := exists_isUnit_mul_blockTriangular O A
  let f : Matrix ι ι O →+* Matrix ι ι K := O.subtype.mapMatrix
  have hf : f ↑Q⁻¹ * f Q = 1 := by rw [← map_mul, Q.inv_mul, map_one]
  have hT : (f Q * A) * (A' * f ↑Q⁻¹) = 1 := by
    rw [mul_assoc, ← mul_assoc A, hA, one_mul, ← map_mul, Q.mul_inv, map_one]
  refine ⟨f ↑Q⁻¹, f Q, f Q * A, A' * f ↑Q⁻¹, hf, hT, by rw [← mul_assoc, hf, one_mul],
    fun i j => Subtype.property _, fun i j => Subtype.property _, hQ, ?_⟩
  have := invertibleOfRightInverse _ _ hT
  rw [← inv_eq_right_inv hT]
  exact blockTriangular_inv_of_blockTriangular hQ

/-- The diagonal of a product of triangular matrices. -/
theorem mul_apply_self_of_blockTriangular {M N : Matrix ι ι K} (hM : M.BlockTriangular id)
    (hN : N.BlockTriangular id) (i : ι) : (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
  obtain hj | hj := hj.lt_or_gt
  · rw [hM hj, zero_mul]
  · rw [hN hj, mul_zero]

variable {O} [CommRing k] [Algebra k K] {D : Derivation k K K} (hD : ∀ x, ∃ u ∈ O, D x = u * x)

include hD

/-- **The trace of a logarithmic derivative** of a matrix `A`, times a matrix with entries in a
valuation ring that becomes triangular in the basis `A`, lies in the ring. -/
theorem trace_map_mul_mem {A A' X : Matrix ι ι K} (hA : A * A' = 1) (hX : ∀ i j, X i j ∈ O)
    (hT : (A' * X * A).BlockTriangular id) : (A.map D * A' * X).trace ∈ O := by
  obtain ⟨P, P', T, T', hP, hT', rfl, hPO, hPO', hTt, hTt'⟩ := exists_eq_mul_blockTriangular O hA
  have hmul : ∀ M N : Matrix ι ι K, (∀ i j, M i j ∈ O) → (∀ i j, N i j ∈ O) → ∀ i j,
      (M * N) i j ∈ O := fun M N hM hN i j => by
    rw [Matrix.mul_apply]
    exact sum_mem fun l _ => mul_mem (hM i l) (hN l j)
  have hA' : A' = T' * P' := by
    have : T' * P' * (P * T) = 1 := by
      rw [mul_assoc, ← mul_assoc P', mul_eq_one_comm.1 hP, one_mul, mul_eq_one_comm.1 hT']
    rw [← one_mul A', ← this, mul_assoc, hA, mul_one]
  have hD' : (P * T).map D = P.map D * T + P * T.map D := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_add_distrib, add_comm, mul_comm]
  have hY : T * (A' * X * (P * T)) * T' = P' * X * P := by
    rw [hA']
    simp only [mul_assoc, hT', mul_one]
    rw [← mul_assoc T, hT', one_mul]
  have : (P * T).map D * A' * X = P.map D * (P' * X) + P * (T.map D * T' * (P' * X)) := by
    rw [hD', hA', add_mul, add_mul]
    simp only [mul_assoc]
    rw [← mul_assoc T T', hT', one_mul]
  rw [this, trace_add, trace_mul_comm P, mul_assoc, ← hY]
  refine add_mem (sum_mem fun i _ => hmul _ _ (fun i j => ?_) (hmul _ _ hPO' hX) i i)
    (sum_mem fun i _ => ?_)
  · obtain ⟨u, hu, h⟩ := hD (P i j)
    rw [map_apply, h]
    exact mul_mem hu (hPO i j)
  · have hTD : (T.map D).BlockTriangular id := fun i j h => by rw [map_apply, hTt h, map_zero]
    obtain ⟨u, hu, h⟩ := hD (T i i)
    rw [diag_apply, mul_apply_self_of_blockTriangular (hTD.mul hTt') ((hTt.mul hT).mul hTt'),
      mul_apply_self_of_blockTriangular hTD hTt', map_apply, h, hY, mul_assoc u,
      ← mul_apply_self_of_blockTriangular hTt hTt', hT', one_apply_eq, mul_one]
    exact mul_mem hu (hmul _ _ (hmul _ _ hPO' hX) hPO i i)

end StatementNotions
