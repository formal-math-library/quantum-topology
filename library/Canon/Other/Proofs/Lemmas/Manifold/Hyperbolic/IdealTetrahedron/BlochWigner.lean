import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.BlochWigner
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.Obtuse

/-!
# The volume of an ideal tetrahedron by the Bloch–Wigner function

For a cross ratio in the upper half-plane the Bloch–Wigner function is the sum of the Lobachevsky
functions of the dihedral angles, so it is the hyperbolic measure of the tetrahedron.

## Main results

* `Canon.IdealTetrahedron.hyperbolicMeasure_cell_eq_blochWigner`
-/

noncomputable section

open Real Canon.UpperHalfSpace3

namespace Canon.IdealTetrahedron

/-- In the upper half-plane the Bloch–Wigner function is the sum over the angles. -/
theorem blochWigner_eq_sum_lobachevsky {z : ℂ} (him : 0 < z.im) :
    blochWigner z = lobachevsky z.arg + lobachevsky (1 / (1 - z)).arg +
      lobachevsky (1 - 1 / z).arg := by
  obtain ⟨-, -, -, hB, hsum⟩ := arg_triangle him
  rw [blochWigner, triangleValue,
    show (1 - z).arg - z.arg = (1 - 1 / z).arg - π by linarith,
    show (1 - z).arg = -(1 / (1 - z)).arg by linarith, lobachevsky_neg]
  have h := lobachevsky_add_pi ((1 - 1 / z).arg - π)
  rw [sub_add_cancel] at h
  linarith

/-- An ideal tetrahedron over an acute triangle, or over one with an obtuse angle at the apex, has
the value of the Bloch–Wigner function at its cross ratio as measure. -/
theorem hyperbolicMeasure_cell_eq_blochWigner {v : Fin 4 → Fin 2 → ℂ} (hv : IsIndependent v)
    {z : ℂ} (hz : crossRatio (v 0) (v 1) (v 2) (v 3) = z) (him : 0 < z.im)
    (h : 0 < z.re ∧ z.re < 1 ∧ z.re < Complex.normSq z ∨ Complex.normSq z < z.re) :
    0 ≤ blochWigner z ∧ hyperbolicMeasure (cell v) = ENNReal.ofReal (blochWigner z) := by
  rw [blochWigner_eq_sum_lobachevsky him]
  rcases h with ⟨h0, h1, hacute⟩ | hobtuse
  · refine ⟨?_, hyperbolicMeasure_cell_of_crossRatio hv hz him h0 h1 hacute⟩
    obtain ⟨hA, hB, hC, -, -⟩ := arg_triangle him
    have small : ∀ {w : ℂ}, 0 < w.re → w.arg < π / 2 := fun h =>
      (le_abs_self _).trans_lt (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h))
    have hz0 : z ≠ 0 := fun e => by simp [e] at him
    have hn : 0 < Complex.normSq z := Complex.normSq_pos.2 hz0
    have hn1 : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.2 fun e =>
      him.ne' (by simpa using congrArg Complex.im e)
    have rB : 0 < (1 / (1 - z)).re := by
      rw [one_div, Complex.inv_re]
      exact div_pos (by simpa using h1) hn1
    have rC : 0 < (1 - 1 / z).re := by simp [Complex.inv_re, div_lt_one hn, hacute]
    linarith [lobachevsky_pos hA (small h0), lobachevsky_pos hB (small rB),
      lobachevsky_pos hC (small rC)]
  · exact hyperbolicMeasure_cell_of_crossRatio_of_obtuse hv hz him hobtuse

end Canon.IdealTetrahedron

end
