/-
Riemannian metrics that agree on an open set are close.
-/
import Canon.Lemmas.Published5.MetricDifference
import Canon.Lemmas.Riemannian.Coordinate.CompNaturality
import Canon.Published5.RicciSurgery.Close

/-!
# Metrics that agree are close

* `Published5.isCloseOn_of_eqOn`: metrics that agree on an open set are within every positive
  number of each other.
-/

namespace Published5

open Riemannian.Coord

/-- Metrics that agree on an open set are within every positive number of each other. -/
theorem isCloseOn_of_eqOn {n : ℕ} {ε : ℝ} (hε : 0 < ε) {U : Set (Space n)} (hU : IsOpen U)
    {g h : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} (hgh : Set.EqOn g h U) :
    RicciSurgery.IsCloseOn ε g h U := by
  have h0 (k : ℕ) : ∀ a, ∀ y ∈ U, covIter g k
      (fun a z => gram h z (a 0) (a 1) - gram g z (a 0) (a 1) : Comp n 2) a y = 0 := by
    induction k with
    | zero => exact fun a y hy => by simp [covIter, gram, hgh hy]
    | succ k ih => exact fun a y hy => cov_eq_zero hU ih a hy
  refine ⟨hε, 0, pow_pos hε 2, fun y hy => (Finset.sum_eq_zero fun k _ => ?_).le⟩
  simp [compSq, compInner, h0 k _ y hy]

/-- If the metric `h` is within `ε` of the metric `g`, then its values differ from those of `g` by
at most `ε`, relative to the lengths of the vectors for `g`. -/
theorem sq_sub_le_of_isCloseOn {n : ℕ} {ε : ℝ} {U : Set (Space n)}
    {g h : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} (hg : Riemannian.IsMetricOn g U)
    (hgh : RicciSurgery.IsCloseOn ε g h U) {y : Space n} (hy : y ∈ U) (u v : Space n) :
    (h y u v - g y u v) ^ 2 ≤ ε ^ 2 * (g y u u * g y v v) := by
  obtain ⟨-, c, hc, hgh⟩ := hgh
  have h1 := (Finset.single_le_sum (fun k _ => compSq_nonneg hg hy _)
    (Finset.mem_range.2 (Nat.succ_pos ⌊ε⁻¹⌋₊))).trans ((hgh y hy).trans hc.le)
  have h2 := sq_sum_le hg hy
    (fun a z => gram h z (a 0) (a 1) - gram g z (a 0) (a 1) : Comp n 2) ![u, v]
  have h3 : ∑ a : Fin 2 → Fin n, (∏ s, (![u, v] s : Space n) (a s)) *
      (gram h y (a 0) (a 1) - gram g y (a 0) (a 1)) = h y u v - g y u v := by
    have h4 (m : Space n →L[ℝ] Space n →L[ℝ] ℝ) :
        m u v = ∑ i, ∑ j, u i * v j * m (vec i) (vec j) := by
      conv_lhs => rw [← sum_smul_vec u, ← sum_smul_vec v]
      rw [Finset.sum_comm]
      simp [Finset.mul_sum, mul_assoc, mul_left_comm]
    rw [sum_pair, h4 (h y), h4 (g y)]
    simp [gram, mul_sub]
  have h0 (u : Space n) : 0 ≤ g y u u := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · exact (hg.pos y hy u hu).le
  rw [h3, Fin.prod_univ_two] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right h1 (mul_nonneg (h0 u) (h0 v)))

end Published5
