/-
Determinants of frames with three vectors in a Lagrangian.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Criterion
import Canon.Lemmas.SkeinCount.PositiveOrientation

/-!
# Frames with three vectors in a Lagrangian subspace

In a symplectic vector space of dimension six let the first three of six vectors be orthogonal to
each other.  The determinant of the six vectors in a standard basis is that of the pairings of the
first three with the last three, up to a sign.

## Main result

* `SkeinsOnBranes.det_eq_neg_det_pairing`: the determinant.
-/

open Module Set

noncomputable section

namespace SkeinsOnBranes

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ω : V [⋀^Fin 2]→L[ℝ] ℝ}
  {v : Basis (Fin 6) ℝ V}

/-- The form in the coordinates of a standard basis. -/
theorem form_eq_pairing (hv : ∀ i j : Fin 6, (i : ℕ) < (j : ℕ) →
      ω ![v i, v j] = if Even (i : ℕ) ∧ (j : ℕ) = i + 1 then 1 else 0) (x : Fin 6 → V)
    (i j : Fin 6) :
    ω ![x i, x j] = Flat.pairing (v.toMatrix x) i j := by
  have hself (a : V) : ω.toBilin a a = 0 := ω.isAlt_toBilin a
  have hB (k l : Fin 6) : ω.toBilin (v k) (v l) = if Even (k : ℕ) ∧ (l : ℕ) = k + 1 then 1 else
      if Even (l : ℕ) ∧ (k : ℕ) = l + 1 then -1 else 0 := by
    rcases lt_trichotomy k l with h | rfl | h
    · have h' : (k : ℕ) < l := h
      rw [if_neg (show ¬(Even (l : ℕ) ∧ (k : ℕ) = l + 1) from fun h2 => by omega)]
      exact hv k l h
    · rw [hself, if_neg (fun h2 => by omega), if_neg (fun h2 => by omega)]
    · have h' : (l : ℕ) < k := h
      rw [if_neg (show ¬(Even (k : ℕ) ∧ (l : ℕ) = k + 1) from fun h2 => by omega),
        ← ω.isAlt_toBilin.neg, ω.toBilin_apply, hv l k h]
      split_ifs <;> simp
  have hx (k : Fin 6) : x k = ∑ a, v.toMatrix x a k • v a := (v.sum_repr (x k)).symm
  rw [← ω.toBilin_apply, hx i, hx j]
  generalize ω.toBilin = b at hB
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hB]
  simp [Fin.sum_univ_six, Nat.even_iff, Flat.pairing]
  ring

set_option maxHeartbeats 4000000 in
/-- **The determinant of a frame** whose first three vectors are orthogonal to each other. -/
theorem det_eq_neg_det_pairing (hv : ∀ i j : Fin 6, (i : ℕ) < (j : ℕ) →
      ω ![v i, v j] = if Even (i : ℕ) ∧ (j : ℕ) = i + 1 then 1 else 0) (a c : Fin 3 → V)
    (ha : ∀ i j, ω ![a i, a j] = 0) :
    v.det ![a 0, a 1, a 2, c 0, c 1, c 2] = -(Matrix.of fun i j => ω ![a i, c j]).det := by
  set x := ![a 0, a 1, a 2, c 0, c 1, c 2]
  have h := form_eq_pairing hv x
  have h01 := (h 0 1).symm.trans (ha 0 1)
  have h02 := (h 0 2).symm.trans (ha 0 2)
  have h12 := (h 1 2).symm.trans (ha 1 2)
  rw [Basis.det_apply]
  generalize v.toMatrix x = A at *
  have key : A.det =
      Flat.pairing A 0 1 * (Flat.pairing A 2 3 * Flat.pairing A 4 5 -
        Flat.pairing A 2 4 * Flat.pairing A 3 5 + Flat.pairing A 2 5 * Flat.pairing A 3 4) -
      Flat.pairing A 0 2 * (Flat.pairing A 1 3 * Flat.pairing A 4 5 -
        Flat.pairing A 1 4 * Flat.pairing A 3 5 + Flat.pairing A 1 5 * Flat.pairing A 3 4) +
      Flat.pairing A 0 3 * (Flat.pairing A 1 2 * Flat.pairing A 4 5 -
        Flat.pairing A 1 4 * Flat.pairing A 2 5 + Flat.pairing A 1 5 * Flat.pairing A 2 4) -
      Flat.pairing A 0 4 * (Flat.pairing A 1 2 * Flat.pairing A 3 5 -
        Flat.pairing A 1 3 * Flat.pairing A 2 5 + Flat.pairing A 1 5 * Flat.pairing A 2 3) +
      Flat.pairing A 0 5 * (Flat.pairing A 1 2 * Flat.pairing A 3 4 -
        Flat.pairing A 1 3 * Flat.pairing A 2 4 + Flat.pairing A 1 4 * Flat.pairing A 2 3) := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Flat.pairing]
    ring
  rw [key, h01, h02, h12, Matrix.det_fin_three, ← h 0 3, ← h 0 4, ← h 0 5, ← h 1 3, ← h 1 4,
    ← h 1 5, ← h 2 3, ← h 2 4, ← h 2 5]
  simp only [x, Matrix.of_apply, Matrix.cons_val]
  ring

end SkeinsOnBranes
