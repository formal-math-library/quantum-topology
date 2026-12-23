import Canon.Lemmas.SmallIndexSubfactors.Obstructions.DepthTwo.Basic
import Canon.Lemmas.SmallIndexSubfactors.ReducedIndex.RowJones

/-!
# The conjugate of an element of `A 0 2` in words of the Jones projections

Let `x` lie in `A 0 2`, `y` in `A 2 4` with `y * f 2 = x * f 2` for the two-step Jones projection
`f 2`, and `u` in `A 1 3` with `u * e 1 = d² • x * e 2 * e 1`. Then also
`y * e 2 * e 3 = d⁻² • u * e 3`, and when `y` is the shift of `z` this gives
`d⁻² • e 1 * u = e 1 * e 2 * z`: the adjoint of the pull-down of `x` is the pull-down of the
conjugate.

## Main results

* `SmallIndexSubfactors.multiJones_two`: `f 2 = d² • e 2 * e 1 * e 3 * e 2`.
* `SmallIndexSubfactors.conj_mul_e_two_mul_e_three`: the identity for `y`.
* `SmallIndexSubfactors.e_one_mul_pullback_eq`: the identity for `z`.
-/

open LambdaLattice

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- Neighbouring Jones projections in a word. -/
theorem e_mul_e_mul_e {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : i + 1 = j ∨ j + 1 = i) :
    L.e i * L.e j * L.e i = ((L.modulus : ℂ)⁻¹ ^ 2) • L.e i := by
  rcases h with rfl | rfl
  · exact L.e_mul_e_succ_mul_e i hi
  · exact L.e_succ_mul_e_mul_e_succ j hj

/-- The two-step Jones projection is `d² • e 2 * e 1 * e 3 * e 2`. -/
theorem multiJones_two :
    L.multiJones 2 = ((L.modulus : ℂ) ^ 2) • (L.e 2 * L.e 1 * L.e 3 * L.e 2) := by
  have he := fun j (hj : 1 ≤ j) => (L.e_isStarProjection j hj)
  have h1 : L.multiJones 1 = L.e 1 := by
    change L.multiJones (0 + 1) = _
    rw [multiJones_succ, pow_zero, one_smul, multiJones_zero, mul_one]
    simp [asc_succ, (he 1 le_rfl).isSelfAdjoint.star_eq, (he 1 le_rfl).isIdempotentElem.eq]
  change L.multiJones (1 + 1) = _
  rw [multiJones_succ, pow_one, h1, L.asc_succ 1 1, L.asc_succ 1 0, asc_zero, one_mul, star_mul,
    (he 2 (by omega)).isSelfAdjoint.star_eq, (he 3 (by omega)).isSelfAdjoint.star_eq]
  congr 1
  change L.e 2 * L.e 3 * L.e 1 * (L.e 3 * L.e 2) = _
  rw [mul_assoc (L.e 2), ← L.e_mul_comm 1 3 le_rfl le_rfl]
  simp only [mul_assoc]
  rw [← mul_assoc (L.e 3) (L.e 3), (he 3 (by omega)).isIdempotentElem.eq]

variable {L}

/-- If `y` in `A 2 4` agrees with `x` on the two-step Jones projection and
`u * e 1 = d² • x * e 2 * e 1` for `u` in `A 1 3`, then `y * e 2 * e 3 = d⁻² • u * e 3`. -/
theorem conj_mul_e_two_mul_e_three {x y u : 𝔄} (hy : y ∈ L.alg 2 4) (hu : u ∈ L.alg 1 3)
    (hyx : y * L.multiJones 2 = x * L.multiJones 2)
    (hue : u * L.e 1 = ((L.modulus : ℂ) ^ 2) • (x * L.e 2 * L.e 1)) :
    y * L.e 2 * L.e 3 = ((L.modulus : ℂ)⁻¹ ^ 2) • (u * L.e 3) := by
  have he := fun j (hj : 1 ≤ j) => (L.e_isStarProjection j hj).isIdempotentElem.eq
  have hd : (L.modulus : ℂ) ^ 2 * (L.modulus : ℂ)⁻¹ ^ 2 = 1 := by
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 L.modulus_pos.ne'))]
  have h13 : L.e 1 * L.e 3 = L.e 3 * L.e 1 := L.e_mul_comm 1 3 le_rfl le_rfl
  have hword : L.e 2 * L.e 1 * L.e 3 * L.e 2 * (L.e 1 * L.e 3) =
      ((L.modulus : ℂ)⁻¹ ^ 2) • (L.e 2 * L.e 1 * L.e 3) := by
    calc L.e 2 * L.e 1 * L.e 3 * L.e 2 * (L.e 1 * L.e 3)
        = L.e 2 * (L.e 1 * L.e 3) * L.e 2 * L.e 1 * L.e 3 := by simp only [mul_assoc]
      _ = L.e 2 * L.e 3 * (L.e 1 * L.e 2 * L.e 1) * L.e 3 := by
          rw [h13]; simp only [mul_assoc]
      _ = ((L.modulus : ℂ)⁻¹ ^ 2) • (L.e 2 * (L.e 3 * L.e 1) * L.e 3) := by
          rw [e_mul_e_mul_e L le_rfl (by omega) (Or.inl rfl)]
          simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = _ := by
          rw [← h13]; simp only [mul_assoc, he 3 (by omega)]
  have h := congrArg (fun z => z * (L.e 1 * L.e 3)) hyx
  simp only [multiJones_two, mul_smul_comm, smul_mul_assoc, mul_assoc y, mul_assoc x] at h
  rw [hword, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, hd, one_smul, one_smul] at h
  have hz : (y * L.e 2 * L.e 3 - ((L.modulus : ℂ)⁻¹ ^ 2) • (u * L.e 3)) * L.e 1 = 0 := by
    rw [sub_mul, sub_eq_zero, smul_mul_assoc, mul_assoc u, ← h13, ← mul_assoc u, hue,
      smul_mul_assoc, smul_smul, mul_comm _ ((L.modulus : ℂ) ^ 2), hd, one_smul, mul_assoc,
      ← h13, ← mul_assoc]
    simpa only [mul_assoc] using h
  exact sub_eq_zero.1 (L.eq_zero_of_mul_e_eq_zero' (i := 1) (j := 4) le_rfl
    (sub_mem (mul_mem (mul_mem (L.alg_mono 2 4 1 4 (by omega) le_rfl hy)
      (L.alg_mono 1 3 1 4 le_rfl (by omega) (L.e_mem 2 (by omega))))
      (L.alg_mono 2 4 1 4 (by omega) le_rfl (L.e_mem 3 (by omega))))
      ((L.alg 1 4).smul_mem (mul_mem (L.alg_mono 1 3 1 4 le_rfl (by omega) hu)
        (L.alg_mono 2 4 1 4 (by omega) le_rfl (L.e_mem 3 (by omega)))) _)) hz)

/-- In the situation of `conj_mul_e_two_mul_e_three`, when `y` is the shift of `z` in `A 0 2`,
`d⁻² • e 1 * u = e 1 * e 2 * z`. -/
theorem e_one_mul_pullback_eq {x z u : 𝔄} (hu : u ∈ L.alg 1 3) (hz : z ∈ L.alg 0 2)
    (hzx : L.shift z * L.multiJones 2 = x * L.multiJones 2)
    (hue : u * L.e 1 = ((L.modulus : ℂ) ^ 2) • (x * L.e 2 * L.e 1)) :
    ((L.modulus : ℂ)⁻¹ ^ 2) • (L.e 1 * u) = L.e 1 * L.e 2 * z := by
  obtain ⟨hy, hsh⟩ := isShift_shift (L := L) hz
  have hy' : L.shift z ∈ L.alg 2 4 := hy
  have hz3 : z ∈ L.alg 0 3 := L.mem_alg_zero_of_le (by omega) hz
  have he1 : L.e 1 ∈ L.alg 0 3 := L.mem_alg_zero_of_le (by omega) (e_one_mem L)
  have he2 : L.e 2 ∈ L.alg 0 3 := L.alg_mono 1 3 0 3 (by omega) le_rfl (L.e_mem 2 (by omega))
  have hasc : L.asc 0 (2 + 1) = L.e 1 * L.e 2 * L.e 3 := by
    simp [asc_succ]
  rw [hasc] at hsh
  refine sub_eq_zero.1 (L.eq_zero_of_mul_e_eq_zero (i := 0) (j := 3) (by omega) (sub_mem
    ((L.alg 0 3).smul_mem (mul_mem he1 (L.alg_mono 1 3 0 3 (by omega) le_rfl hu)) _)
    (mul_mem (mul_mem he1 he2) hz3)) ?_)
  rw [sub_mul, sub_eq_zero]
  calc ((L.modulus : ℂ)⁻¹ ^ 2) • (L.e 1 * u) * L.e 3
      = L.e 1 * (L.shift z * L.e 2 * L.e 3) := by
        rw [conj_mul_e_two_mul_e_three hy' hu hzx hue, mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = L.shift z * L.e 1 * L.e 2 * L.e 3 := by
        rw [← mul_assoc, ← mul_assoc, L.e_mul_comm_of_mem' le_rfl le_rfl hy']
    _ = L.e 1 * L.e 2 * z * L.e 3 := by
        rw [mul_assoc, mul_assoc (L.shift z), ← mul_assoc (L.e 1), hsh, mul_assoc (L.e 1 * L.e 2),
          mul_assoc (L.e 1 * L.e 2), L.e_mul_comm_of_mem le_rfl hz]

end SmallIndexSubfactors
