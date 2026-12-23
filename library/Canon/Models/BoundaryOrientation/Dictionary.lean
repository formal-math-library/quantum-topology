import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Data.Real.Basic

namespace Manifold.BoundaryConvention

/-- Normal first against normal last: `f (ν, w) = (-1)^m f (w, ν)` for an alternating form `f`
of degree `m + 1`. -/
theorem apply_cons_eq_neg_one_pow_mul_apply_snoc {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m : ℕ} (f : V [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) (ν : V) (w : Fin m → V) :
    f (Fin.cons ν w) = (-1) ^ m * f (Fin.snoc w ν) := by
  have h := Fin.insertNth_comp_cycleRange_symm (Fin.last m) ν w
  rw [Fin.insertNth_last', Fin.cycleRange_last] at h
  rw [← h, f.map_perm, Equiv.Perm.sign_symm, sign_finRotate, Nat.add_sub_cancel]
  simp [Units.smul_def]

/-- On signs: `(ν, w)` is positive for `f` iff `(w, ν)` is positive for `(-1)^m f`. -/
theorem pos_cons_iff_pos_snoc {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m : ℕ} (f : V [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) (ν : V) (w : Fin m → V) :
    0 < f (Fin.cons ν w) ↔ 0 < (-1) ^ m * f (Fin.snoc w ν) := by
  rw [apply_cons_eq_neg_one_pow_mul_apply_snoc]

end Manifold.BoundaryConvention
