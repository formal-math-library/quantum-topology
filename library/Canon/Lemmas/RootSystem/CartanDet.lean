/-
The determinant of the Cartan matrix of a datum of finite type is positive.
-/
import Canon.Lemmas.RootSystem.FiniteType
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Matrix

/-!
# The determinant of the Cartan matrix in finite type

For a Cartan datum of finite type the symmetrised Cartan matrix `d i * a i j` is positive
definite on the root lattice.  It is then positive semidefinite over the real numbers, since
the rational vectors are dense, and it has no kernel, so that its determinant is positive; the
determinant of the Cartan matrix is this determinant divided by the product of the
symmetrizers.

## Main results

* `QuantumGroup.CartanDatum.IsFiniteType.det_cartan_pos`: the determinant of the Cartan matrix
  of a datum of finite type is positive.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

open Matrix

variable (C) in
/-- The square length of an element of the root lattice is the value of the quadratic form of
the symmetrised Cartan matrix. -/
theorem rootNorm_eq_dotProduct (β : I → ℤ) :
    C.rootNorm β = β ⬝ᵥ (Matrix.of C.pairing) *ᵥ β := by
  simp only [rootNorm, form, toWeight_apply, dotProduct, mulVec, of_apply, pairing,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- For a datum of finite type the quadratic form of the symmetrised Cartan matrix is
nonnegative on rational vectors. -/
theorem IsFiniteType.dotProduct_mulVec_rat_nonneg (hC : C.IsFiniteType) (q : I → ℚ) :
    0 ≤ q ⬝ᵥ ((Matrix.of C.pairing).map (Int.cast : ℤ → ℚ)) *ᵥ q := by
  classical
  set N : ℕ := ∏ i, (q i).den with hN
  have hNpos : (0 : ℚ) < N := by
    rw [hN]
    exact_mod_cast Finset.prod_pos fun i _ => (q i).den_pos
  have hp : ∀ i, ∃ p : ℤ, (N : ℚ) * q i = p := by
    intro i
    refine ⟨(q i).num * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ), ?_⟩
    have h1 : (N : ℚ) = (q i).den * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℚ) := by
      rw [hN, Nat.cast_prod]
      exact (Finset.mul_prod_erase Finset.univ (fun j => ((q j).den : ℚ))
        (Finset.mem_univ i)).symm
    rw [h1, Int.cast_mul, Int.cast_prod]
    have h2 : ((q i).den : ℚ) * q i = (q i).num := by
      rw [mul_comm]; exact Rat.mul_den_eq_num (q i)
    simp only [Int.cast_natCast]
    rw [mul_right_comm, h2]
  choose p hp using hp
  have h1 : (N : ℚ) ^ 2 * (q ⬝ᵥ ((Matrix.of C.pairing).map (Int.cast : ℤ → ℚ)) *ᵥ q) =
      ((C.rootNorm p : ℤ) : ℚ) := by
    rw [rootNorm_eq_dotProduct]
    simp only [dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, ← hp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : (0 : ℚ) ≤ ((C.rootNorm p : ℤ) : ℚ) := by exact_mod_cast hC.rootNorm_nonneg p
  rw [← h1] at h2
  exact nonneg_of_mul_nonneg_right h2 (by positivity)

/-- For a datum of finite type the symmetrised Cartan matrix is positive semidefinite over the
real numbers. -/
theorem IsFiniteType.posSemidef_pairing (hC : C.IsFiniteType) :
    ((Matrix.of C.pairing).map (Int.cast : ℤ → ℝ)).PosSemidef := by
  classical
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp only [conjTranspose_apply, map_apply, of_apply, star_trivial]
    exact congrArg Int.cast (C.symm j i)
  · rw [star_trivial]
    have hd : DenseRange (Pi.map fun (_ : I) (r : ℚ) => (r : ℝ)) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    refine hd.induction_on (p := fun x : I → ℝ =>
      0 ≤ x ⬝ᵥ ((Matrix.of C.pairing).map (Int.cast : ℤ → ℝ)) *ᵥ x) x ?_ fun q => ?_
    · exact isClosed_le continuous_const (by
        simp only [dotProduct, mulVec]
        fun_prop)
    · have h := hC.dotProduct_mulVec_rat_nonneg q
      have h' : (0 : ℝ) ≤ ((q ⬝ᵥ ((Matrix.of C.pairing).map (Int.cast : ℤ → ℚ)) *ᵥ q : ℚ) : ℝ) := by
        exact_mod_cast h
      convert h' using 1
      simp only [dotProduct, mulVec, map_apply, Pi.map_apply, Rat.cast_sum, Rat.cast_mul,
        Rat.cast_intCast]

/-- For a datum of finite type the determinant of the symmetrised Cartan matrix is not zero. -/
theorem IsFiniteType.det_pairing_ne_zero (hC : C.IsFiniteType) [DecidableEq I] :
    (Matrix.of C.pairing).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine hv (hC.eq_zero_of_rootNorm_eq_zero ?_)
  rw [rootNorm_eq_dotProduct, hMv, dotProduct_zero]

/-- For a datum of finite type the determinant of the Cartan matrix is positive. -/
theorem IsFiniteType.det_cartan_pos (hC : C.IsFiniteType) [DecidableEq I] : 0 < C.cartan.det := by
  have h1 : (0 : ℝ) ≤ ((Matrix.of C.pairing).map (Int.cast : ℤ → ℝ)).det :=
    hC.posSemidef_pairing.det_nonneg
  have h2 : ((Matrix.of C.pairing).map (Int.cast : ℤ → ℝ)).det =
      (((Matrix.of C.pairing).det : ℤ) : ℝ) := by
    rw [Int.cast_det]
  rw [h2] at h1
  have h3 : 0 < (Matrix.of C.pairing).det :=
    lt_of_le_of_ne (by exact_mod_cast h1) (Ne.symm hC.det_pairing_ne_zero)
  have h4 : Matrix.of C.pairing = Matrix.diagonal (fun i => (C.d i : ℤ)) * C.cartan := by
    ext i j
    rw [diagonal_mul, of_apply, pairing]
  rw [h4, det_mul, det_diagonal] at h3
  have h5 : (0 : ℤ) < ∏ i, (C.d i : ℤ) :=
    Finset.prod_pos fun i _ => by exact_mod_cast C.d_pos i
  exact pos_of_mul_pos_right h3 h5.le

end CartanDatum

end QuantumGroup
