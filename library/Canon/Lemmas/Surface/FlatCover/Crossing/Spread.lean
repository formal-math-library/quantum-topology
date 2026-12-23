/-
Two elementary facts about distance preserving relations and about coverings of intervals.
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
# Relations preserving distances, and coverings by small sets

* `Surface.sub_eq_sub_of_isometric`: a relation on `ℝ` preserving distances which has a chain
  `u, v, w` of three steps with `w ≠ u` is a translation.
* `Surface.sub_le_card_mul_of_subset`: an interval covered, up to a countable set, by finitely
  many sets of diameter at most `d` is short.
-/

open MeasureTheory Set

namespace Surface

/-- A relation which preserves distances and contains the steps `u → v → w`, `w ≠ u`, is the
translation by `v - u`. -/
theorem sub_eq_sub_of_isometric {R : Set (ℝ × ℝ)}
    (hR : ∀ p ∈ R, ∀ q ∈ R, |p.2 - q.2| = |p.1 - q.1|) {u v w : ℝ} (huv : (u, v) ∈ R)
    (hvw : (v, w) ∈ R) (hwu : w ≠ u) {x y : ℝ} (hxy : (x, y) ∈ R) : y - x = v - u := by
  have h1 : |w - v| = |v - u| := hR _ hvw _ huv
  have hne : v ≠ u := fun h => hwu (by subst h; simpa [sub_eq_zero] using h1)
  have hw : w = 2 * v - u := by
    rcases abs_eq_abs.1 h1 with h | h
    · linarith
    · exact absurd (by linarith) hwu
  subst hw
  rcases abs_eq_abs.1 (hR _ hxy _ huv : |y - v| = |x - u|) with h | h <;>
    rcases abs_eq_abs.1 (hR _ hxy _ hvw : |y - (2 * v - u)| = |x - v|) with h' | h' <;>
    first
      | linarith
      | exact absurd (by linarith) hne

/-- An interval covered, up to a countable set, by `n` sets of diameter at most `d` has length
at most `n * d`. -/
theorem sub_le_card_mul_of_subset {ι : Type*} [Fintype ι] {a b d : ℝ} (hd : 0 ≤ d)
    {A : ι → Set ℝ} (hA : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, |x - y| ≤ d) {E : Set ℝ} (hE : E.Countable)
    (h : Ioo a b ⊆ E ∪ ⋃ i, A i) : b - a ≤ Fintype.card ι * d := by
  have h1 : volume (Ioo a b) ≤ ∑ _i : ι, ENNReal.ofReal d := by
    refine (measure_mono h).trans ((measure_union_le _ _).trans ?_)
    rw [hE.measure_zero, zero_add]
    refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Real.volume_le_diam _).trans (Metric.ediam_le fun x hx y hy => ?_)
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (hA i x hx y hy)
  rw [Real.volume_Ioo, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) hd)).1 h1

end Surface
