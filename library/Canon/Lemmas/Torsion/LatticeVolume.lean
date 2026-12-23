/-
The covolume does not depend on the basis of the lattice.
-/
import Canon.Lemmas.Torsion.ExactSequenceTorsion
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RingTheory.Int.Basic

/-!
# The covolume of a lattice is independent of the basis

Two bases of `X / tors X` differ by an integer matrix of determinant `±1`, so the squared
covolume `Module.latticeVolume` has the same value for lifts of both
(`Module.latticeVolume_eq`).
-/

noncomputable section

open Submodule Matrix

namespace Module

variable {X ι : Type*} [AddCommGroup X] [Fintype ι] [DecidableEq ι]

/-- **The covolume is independent of the basis of the lattice.** -/
theorem latticeVolume_eq (u : X →ₗ[ℤ] ι → ℝ) {b b' : Basis ι ℤ (X ⧸ torsion ℤ X)}
    {c c' : ι → X} (hc : ∀ j, mkQ (torsion ℤ X) (c j) = b j)
    (hc' : ∀ j, mkQ (torsion ℤ X) (c' j) = b' j) :
    latticeVolume u c = latticeVolume u c' := by
  have hM : (Matrix.of fun i j => u (c' j) i) =
      (Matrix.of fun i j => u (c j) i) * (b.toMatrix b').map (Int.cast : ℤ → ℝ) := by
    ext i j
    rw [of_apply, real_coordinates_eq_sum u b hc (c' j) i, mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [of_apply, map_apply, Basis.toMatrix_apply, hc', mul_comm]
  have hsq : (((b.toMatrix b').det : ℤ) : ℝ) ^ 2 = 1 := by
    have hu : IsUnit (b.toMatrix b').det :=
      IsUnit.of_mul_eq_one ((b'.toMatrix b).det) (by
        rw [← det_mul, b.toMatrix_mul_toMatrix_flip, det_one])
    rcases Int.isUnit_iff.1 hu with h | h <;> simp [h]
  rw [latticeVolume, latticeVolume, hM, det_mul, ← Int.cast_det, div_pow, div_pow, mul_pow, hsq,
    mul_one]

end Module
