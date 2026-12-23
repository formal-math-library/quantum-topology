import Canon.Lemmas.FurtherNotions.NilpotentSlice.JacobsonMorozov
import Canon.Lemmas.SymplecticKhovanov.Potential.CriticalPoints

/-!
# The slice of two equal Jordan blocks is a homogeneous slice

The slice is `N + ker (z ↦ z N⁻)`, where the nilpotent matrix `N` with two equal Jordan blocks and
`N⁻` belong to an `sl₂`-triple.  It is a homogeneous slice for the adjoint action.

See more: Seidel–Smith, 3.1.

## Main results

* `SymplecticKhovanov.Slice.isHomogeneousSlice`: both statements.
* `SymplecticKhovanov.Slice.exists_commutator_add`: the slice is transverse to all adjoint orbits.
-/

open Matrix FurtherNotions.NilpotentSlice Symplectic.NilpotentSlice

namespace SymplecticKhovanov.Slice

variable {n : ℕ}

/-- The matrices that vanish on `N⁻` from the left are those with entries in the first block column
only. -/
theorem mul_lowering_eq_zero {v : Blocks n (Fin 2)} :
    v * lowering n (Fin 2) = 0 ↔ ∀ p (j : Fin n) b, (j : ℕ) ≠ 0 → v p (j, b) = 0 := by
  refine ⟨fun h p j b hj => ?_, fun h => Matrix.ext fun p q => ?_⟩
  · obtain ⟨j | j, hj'⟩ := j
    · exact absurd rfl hj
    · have h1 := congrFun₂ h p (⟨j, by omega⟩, b)
      rw [mul_lowering_apply v p ⟨j, by omega⟩ b hj', Matrix.zero_apply] at h1
      exact (mul_eq_zero.1 h1).resolve_right (coefficient_ne_zero hj')
  · refine (Matrix.mul_apply ..).trans (Finset.sum_eq_zero fun r _ => ?_)
    by_cases hr : (r.1 : ℕ) = 0
    · rw [lowering_apply, if_neg (by omega), mul_zero]
    · rw [h p r.1 r.2 hr, zero_mul]

/-- **The slice is transverse to all adjoint orbits**: modulo commutators with a point of the slice
every traceless matrix is a direction of the slice. -/
theorem exists_commutator_add (y : Slice n) {M : Blocks n (Fin 2)} (hM : M.trace = 0) :
    ∃ (v : Slice n) (u : Blocks n (Fin 2)), M = (u * sliceMatrix y - sliceMatrix y * u) +
      (sliceMatrix v - sliceMatrix (0 : Slice n)) := by
  obtain ⟨u, ht, hu⟩ := exists_traceless_sub_commutator_supported (sliceMatrix y)
    (fun i j a b hj => by simp [sliceMatrix, hj]) M hM
  obtain ⟨v, hv⟩ := exists_sliceMatrix_sub_eq hu ht
  exact ⟨v, u, by rw [hv, add_sub_cancel]⟩

/-- **`S_n` is a homogeneous slice at the nilpotent matrix `N`.**  It is `N + ker (z ↦ z N⁻)` in the
matrices of trace zero; every matrix of trace zero is a commutator with `N` and a direction of the
slice, and this direction is unique; and the slice is invariant under the action of `ℂˣ` that fixes
`N` and multiplies the block `(i, j)` by `r ^ (2 (i - j + 1))`. -/
theorem isHomogeneousSlice (n : ℕ) :
    (∀ M : Blocks n (Fin 2), (∃ y : Slice n, sliceMatrix y = M) ↔
      M.trace = 0 ∧ (M - sliceMatrix (0 : Slice n)) * lowering n (Fin 2) = 0) ∧
    (∀ M : Blocks n (Fin 2), M.trace = 0 → ∃! v : Slice n, ∃ u : Blocks n (Fin 2),
      M = (u * sliceMatrix (0 : Slice n) - sliceMatrix (0 : Slice n) * u) +
        (sliceMatrix v - sliceMatrix (0 : Slice n))) ∧
    ∀ (y : Slice n) (r : ℂˣ), ∃ y' : Slice n, ∀ p q, sliceMatrix y' p q =
      ((r ^ (2 * ((p.1 : ℤ) - q.1 + 1)) : ℂˣ) : ℂ) * sliceMatrix y p q := by
  have h0 (y : Slice n) : (sliceMatrix y).trace = 0 := sliceMatrix_mem_sl y
  refine ⟨fun M => ⟨?_, fun ⟨h, h'⟩ => ?_⟩, fun M hM => ?_, fun y r => ?_⟩
  · rintro ⟨y, rfl⟩
    exact ⟨h0 y, mul_lowering_eq_zero.2 fun p j b hj => by simp [sliceMatrix, hj]⟩
  · obtain ⟨y, hy⟩ := exists_sliceMatrix_sub_eq (mul_lowering_eq_zero.1 h')
      (by rw [Matrix.trace_sub, h, h0, sub_zero])
    exact ⟨y, sub_left_inj.1 hy⟩
  · obtain ⟨v, u, h⟩ := exists_commutator_add (0 : Slice n) hM
    refine ⟨v, ⟨u, h⟩, fun w ⟨u', h'⟩ => ?_⟩
    have h1 : (u - u') * sliceMatrix (0 : Slice n) - sliceMatrix (0 : Slice n) * (u - u') =
        sliceMatrix w - sliceMatrix v := by
      have h2 := sub_eq_zero.2 (h.symm.trans h')
      rw [Matrix.sub_mul, Matrix.mul_sub, ← sub_eq_zero, ← h2]
      abel
    have h2 := commutator_eq_zero_of_supported (sliceMatrix (0 : Slice n))
      (fun i j a b => by simp [sliceMatrix]) (u - u') fun p j b hj => by
        rw [h1]; simp [sliceMatrix, hj]
    rw [h1, sub_eq_zero] at h2
    refine Subtype.ext (PiLp.ext fun ⟨i, a, b⟩ => ?_)
    have h3 := congrFun₂ h2 (i, a) (⟨0, i.pos⟩, b)
    simpa [sliceMatrix] using h3
  · refine ⟨weightScale ((r : ℂ) ^ 2) y, fun p q => ?_⟩
    rw [sliceMatrix_weightScale (pow_ne_zero 2 r.ne_zero), scale_apply, mul_right_comm]
    refine congrArg (· * sliceMatrix y p q) ?_
    have he : 2 * ((p.1 : ℤ) - q.1 + 1) = (2 * (p.1.val + 1) : ℕ) - (2 * q.1.val : ℕ) := by
      push_cast
      ring
    rw [he, _root_.zpow_sub, zpow_natCast, zpow_natCast, pow_mul, pow_mul]
    push_cast
    rfl

end SymplecticKhovanov.Slice
