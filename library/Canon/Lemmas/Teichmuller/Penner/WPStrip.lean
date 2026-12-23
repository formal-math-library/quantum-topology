/-
Twist against length along a periodic strip of ideal triangles.
-/
import Canon.Lemmas.Teichmuller.Penner.WPTriangle
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Twist against length along a closed geodesic

A closed geodesic crosses a periodic strip of decorated ideal triangles, whose sides have the
vectors `(l i, r i)`, and its deck element `M` carries the side `0` to the side `N` up to the
signs of the vectors. If `A` is the generator of the translations along the axis, then the
two-form summed over one period, evaluated on the twist and on a variation `δ`, is the trace of
`M⁻¹ A δM`, which is half the variation of the length.
-/

namespace Teichmuller.Penner

open Matrix

variable {K : Type*} [Field K]

/-- A matrix multiplies the determinant of two plane vectors by its determinant. -/
theorem det_mulVec_pair (M : Matrix (Fin 2) (Fin 2) K) (u v : Fin 2 → K) :
    det (of ![M *ᵥ u, M *ᵥ v]) = M.det * det (of ![u, v]) := by
  simp only [det_pair]
  simp only [mulVec_pair, Matrix.det_fin_two]
  ring

/-- Moving either vector by a matrix and adding gives its trace times the determinant. -/
theorem det_mulVec_add_det_mulVec_eq_trace (B : Matrix (Fin 2) (Fin 2) K) (u v : Fin 2 → K) :
    det (of ![B *ᵥ u, v]) + det (of ![u, B *ᵥ v]) = Matrix.trace B * det (of ![u, v]) := by
  simp only [det_pair, mulVec_pair, Matrix.trace_fin_two]
  ring

/-- The determinant of two plane vectors is additive in the first one. -/
theorem det_pair_add_left (u u' v : Fin 2 → K) :
    det (of ![u + u', v]) = det (of ![u, v]) + det (of ![u', v]) := by
  simp only [det_pair, Pi.add_apply]
  ring

/-- The determinant of two plane vectors is additive in the second one. -/
theorem det_pair_add_right (u v v' : Fin 2 → K) :
    det (of ![u, v + v']) = det (of ![u, v]) + det (of ![u, v']) := by
  simp only [det_pair, Pi.add_apply]
  ring

/-- The frame pairing does not see the signs of the two vectors. -/
theorem framePairing_smul (A : Matrix (Fin 2) (Fin 2) K) (l r δl δr : Fin 2 → K) {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    framePairing A (a • l) (b • r) (a • δl) (b • δr) = framePairing A l r δl δr := by
  simp only [framePairing, det_pair, mulVec_pair, Pi.smul_apply, smul_eq_mul]
  rw [show a * l 0 * (b * r 1) - a * l 1 * (b * r 0) = a * b * (l 0 * r 1 - l 1 * r 0) by ring]
  rw [show (A 0 0 * (a * δl 0) + A 0 1 * (a * δl 1)) * (b * r 1) -
          (A 1 0 * (a * δl 0) + A 1 1 * (a * δl 1)) * (b * r 0) +
        (a * l 0 * (A 1 0 * (b * δr 0) + A 1 1 * (b * δr 1)) -
          a * l 1 * (A 0 0 * (b * δr 0) + A 0 1 * (b * δr 1))) =
      a * b * ((A 0 0 * δl 0 + A 0 1 * δl 1) * r 1 - (A 1 0 * δl 0 + A 1 1 * δl 1) * r 0 +
        (l 0 * (A 1 0 * δr 0 + A 1 1 * δr 1) - l 1 * (A 0 0 * δr 0 + A 0 1 * δr 1))) by ring]
  exact mul_div_mul_left _ _ (mul_ne_zero ha hb)

/-- Moving a varying frame by a varying unimodular matrix commuting with `A` adds the trace of
`M⁻¹ A δM` to its pairing with `A`. -/
theorem framePairing_mulVec {A M : Matrix (Fin 2) (Fin 2) K} (hM : M.det = 1)
    (hAM : A * M = M * A) (δM : Matrix (Fin 2) (Fin 2) K) (l r δl δr : Fin 2 → K)
    (h : det (of ![l, r]) ≠ 0) :
    framePairing A (M *ᵥ l) (M *ᵥ r) (δM *ᵥ l + M *ᵥ δl) (δM *ᵥ r + M *ᵥ δr) =
      framePairing A l r δl δr + Matrix.trace (M.adjugate * A * δM) := by
  have hmul : ∀ u v : Fin 2 → K, det (of ![M *ᵥ u, M *ᵥ v]) = det (of ![u, v]) := fun u v => by
    rw [det_mulVec_pair, hM, one_mul]
  have hcom : ∀ u, A *ᵥ (M *ᵥ u) = M *ᵥ (A *ᵥ u) := fun u => by
    rw [mulVec_mulVec, mulVec_mulVec, hAM]
  have hfac : ∀ u, A *ᵥ (δM *ᵥ u) = M *ᵥ ((M.adjugate * A * δM) *ᵥ u) := fun u => by
    rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_adjugate, hM, one_smul, Matrix.one_mul]
  unfold framePairing
  rw [hmul, div_add' _ _ _ h, div_left_inj' h, mulVec_add, mulVec_add, det_pair_add_left,
    det_pair_add_right, hcom, hcom, hfac, hfac, hmul, hmul, hmul, hmul,
    ← det_mulVec_add_det_mulVec_eq_trace (M.adjugate * A * δM) l r]
  ring

/-- Over a period of the strip the differences of the frame pairings add up to the trace of
`M⁻¹ A δM`. -/
theorem sum_twist_pairing_eq {A M : Matrix (Fin 2) (Fin 2) K} (hM : M.det = 1)
    (hAM : A * M = M * A) (δM : Matrix (Fin 2) (Fin 2) K) (N : ℕ)
    (l r δl δr : ℕ → Fin 2 → K) (C : ℕ → K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : det (of ![l 0, r 0]) ≠ 0) (hl : l N = a • (M *ᵥ l 0)) (hr : r N = b • (M *ᵥ r 0))
    (hδl : δl N = a • (δM *ᵥ l 0 + M *ᵥ δl 0)) (hδr : δr N = b • (δM *ᵥ r 0 + M *ᵥ δr 0))
    (hC : ∀ i < N, C i = framePairing A (l (i + 1)) (r (i + 1)) (δl (i + 1)) (δr (i + 1)) -
      framePairing A (l i) (r i) (δl i) (δr i)) :
    ∑ i ∈ Finset.range N, C i = Matrix.trace (M.adjugate * A * δM) := by
  rw [Finset.sum_congr rfl fun i hi => hC i (Finset.mem_range.1 hi),
    Finset.sum_range_sub fun i => framePairing A (l i) (r i) (δl i) (δr i), hl, hr, hδl, hδr,
    framePairing_smul A _ _ _ _ ha hb, framePairing_mulVec hM hAM δM _ _ _ _ h0,
    add_sub_cancel_left]

/-- For `M = c + 2 s A`, with `A` the unit generator of its axis, the trace of `M⁻¹ A δM` is
`(δ (tr M)) / (2 s)` whenever the variation keeps the determinant. -/
theorem two_mul_trace_adjugate_mul {A : Matrix (Fin 2) (Fin 2) K} (hA : A 0 0 + A 1 1 = 0)
    (hA2 : 4 * A.det = -1) {c s : K} (hcs : c ^ 2 - s ^ 2 = 1)
    (δM : Matrix (Fin 2) (Fin 2) K)
    (hdet : Matrix.trace ((c • 1 + (2 * s) • A).adjugate * δM) = 0) :
    2 * s * Matrix.trace ((c • 1 + (2 * s) • A).adjugate * A * δM) = Matrix.trace δM := by
  have hA' : A 1 1 = -A 0 0 := by linear_combination hA
  rw [Matrix.det_fin_two, hA'] at hA2
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_fin_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one, empty_val', smul_eq_mul, hA'] at hdet ⊢
  linear_combination
    -c * hdet + (δM 0 0 + δM 1 1) * hcs + s ^ 2 * (δM 0 0 + δM 1 1) * hA2

end Teichmuller.Penner
