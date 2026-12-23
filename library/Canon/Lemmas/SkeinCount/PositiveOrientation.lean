/-
A symplectic basis of ℂ³ has determinant one in the standard coordinates.
-/
import Canon.Lemmas.SkeinCount.FlatModel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Symplectic bases of ℂ³

The determinant of six vectors of `ℂ³` is the Pfaffian of their pairings, so a symplectic basis has
determinant one.
-/

noncomputable section

open Module

namespace SkeinsOnBranes.Flat

/-- The pairing of the `i`-th and `j`-th columns. -/
def pairing (A : Matrix (Fin 6) (Fin 6) ℝ) (i j : Fin 6) : ℝ :=
  (A 0 i * A 1 j - A 0 j * A 1 i) + (A 2 i * A 3 j - A 2 j * A 3 i) +
    (A 4 i * A 5 j - A 4 j * A 5 i)

set_option maxHeartbeats 4000000 in
theorem det_eq_one_of_pairing (A : Matrix (Fin 6) (Fin 6) ℝ)
    (h01 : pairing A 0 1 = 1) (h23 : pairing A 2 3 = 1) (h45 : pairing A 4 5 = 1)
    (h02 : pairing A 0 2 = 0) (h03 : pairing A 0 3 = 0) (h04 : pairing A 0 4 = 0)
    (h05 : pairing A 0 5 = 0)
    (h24 : pairing A 2 4 = 0) (h25 : pairing A 2 5 = 0) : A.det = 1 := by
  have key : A.det =
      pairing A 0 1 * (pairing A 2 3 * pairing A 4 5 - pairing A 2 4 * pairing A 3 5 +
        pairing A 2 5 * pairing A 3 4) -
      pairing A 0 2 * (pairing A 1 3 * pairing A 4 5 - pairing A 1 4 * pairing A 3 5 +
        pairing A 1 5 * pairing A 3 4) +
      pairing A 0 3 * (pairing A 1 2 * pairing A 4 5 - pairing A 1 4 * pairing A 2 5 +
        pairing A 1 5 * pairing A 2 4) -
      pairing A 0 4 * (pairing A 1 2 * pairing A 3 5 - pairing A 1 3 * pairing A 2 5 +
        pairing A 1 5 * pairing A 2 3) +
      pairing A 0 5 * (pairing A 1 2 * pairing A 3 4 - pairing A 1 3 * pairing A 2 4 +
        pairing A 1 4 * pairing A 2 3) := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, pairing]
    ring
  rw [key, h01, h23, h45, h02, h03, h04, h05, h24, h25]
  ring

/-- A basis of `ℂ³` in which the standard form has the standard matrix has the standard
orientation. -/
theorem orientation_eq_ambient (x : Fin 3 → ℂ) (b : Basis (Fin (finrank ℝ (Fin 3 → ℂ))) ℝ (Fin 3 → ℂ))
    (hb : ∀ i j : Fin (finrank ℝ (Fin 3 → ℂ)), (i : ℕ) < (j : ℕ) →
      form ![b i, b j] = if Even (i : ℕ) ∧ (j : ℕ) = i + 1 then 1 else 0) :
    b.orientation = ambient.toFun x := by
  have hrepr : ∀ (v : Fin 3 → ℂ) (a : Fin 6), frame.repr v (a.cast finrank_complex_three.symm) =
      if (a : ℕ) % 2 = 0 then (v ⟨(a : ℕ) / 2, by omega⟩).re
      else (v ⟨(a : ℕ) / 2, by omega⟩).im := by
    intro v a
    rw [frame, Basis.repr_reindex_apply, Basis.smulTower_repr]
    rcases Nat.mod_two_eq_zero_or_one (a : ℕ) with h2 | h2 <;>
      simp [Complex.coe_basisOneI_repr, finProdFinEquiv, Fin.divNat, Fin.modNat, h2]
  let A : Matrix (Fin 6) (Fin 6) ℝ := fun a i =>
    frame.repr (b (i.cast finrank_complex_three.symm)) (a.cast finrank_complex_three.symm)
  have hp : ∀ i j : Fin 6, (i : ℕ) < (j : ℕ) →
      pairing A i j = if Even (i : ℕ) ∧ (j : ℕ) = i + 1 then 1 else 0 := by
    intro i j hij
    have h := hb (i.cast finrank_complex_three.symm) (j.cast finrank_complex_three.symm) hij
    simp only [Fin.val_cast, form_apply] at h
    rw [← h]
    simp [pairing, A, hrepr, Fin.sum_univ_three]
    ring
  have hA : A.det = 1 := by
    refine det_eq_one_of_pairing A ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (rw [hp _ _ (by decide)]; simp [Nat.even_iff])
  show b.orientation = frame.orientation
  refine ((frame.orientation_eq_iff_det_pos b).2 ?_).symm
  rw [Basis.det_apply, ← Matrix.det_reindex_self (finCongr finrank_complex_three),
    show Matrix.reindex (finCongr finrank_complex_three) (finCongr finrank_complex_three)
      (frame.toMatrix b) = A from by ext a i; rfl, hA]
  exact one_pos

end SkeinsOnBranes.Flat
