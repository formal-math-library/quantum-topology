/-
First lemmas: the standard smoothings away from the inner box.
-/
import Canon.Diagram.Basic
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Skein.Kauffman.StandardCrossingBasic.Basic

/-!
# The standard smoothings away from the inner box: first lemmas

## Main results

* `Skein.KauffmanSphere.zeroArcs_inter_iff`, `Skein.KauffmanSphere.inftyArcs_inter_iff`: away
  from the inner box the smoothings are the cross.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

namespace KauffmanSphere

open Diagram

variable {n n' : ℕ} {K : Knot.Link 𝓘(ℝ, E3) E3 n} {K' : Knot.Link 𝓘(ℝ, E3) E3 n'}
  {D : PlaneDiagram n} {P : PD} {o : P.Orientation} {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
  {q₀ : E3} {ε η : ℝ}

/-- The hill vanishes outside the interval `(-1, 1)`. -/
theorem hill_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : hill x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  nlinarith [abs_mul_abs_self x]

/-- The smooth absolute value is the absolute value outside the interval `(-√2, √2)`. -/
theorem smoothAbs_eq_abs_of_two_le_sq {u : ℝ} (hu : 2 ≤ u * u) : smoothAbs u = |u| := by
  rw [smoothAbs, Real.smoothTransition.zero_of_nonpos (by linarith), add_zero,
    Real.sqrt_mul_self_eq_abs]

/-- If `|v| = smoothAbs u` then `v² - u²` is the value of the transition function at `2 - u²`. -/
theorem sq_sub_sq_of_abs_eq_smoothAbs {u v : ℝ} (h : |v| = smoothAbs u) :
    v * v - u * u = Real.smoothTransition (2 - u * u) := by
  have h0 : 0 ≤ u * u + Real.smoothTransition (2 - u * u) :=
    add_nonneg (mul_self_nonneg u) (Real.smoothTransition.nonneg _)
  have h1 : |v| * |v| = u * u + Real.smoothTransition (2 - u * u) := by
    rw [h, smoothAbs, Real.mul_self_sqrt h0]
  rw [abs_mul_abs_self] at h1
  linarith

/-- If `2 < |a|` and `-4 a c` is the value of the transition function at `2 - (a + c)²`, then
`c = 0`. -/
theorem eq_zero_of_neg_mul_eq_smoothTransition {a c : ℝ} (ha : 2 < |a|)
    (h : -(4 * (a * c)) = Real.smoothTransition (2 - (a + c) * (a + c))) : c = 0 := by
  by_contra hc
  have ha0 : a ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at ha
    linarith
  have hac : a * c ≠ 0 := mul_ne_zero ha0 hc
  have hpos : 0 < Real.smoothTransition (2 - (a + c) * (a + c)) := by
    refine lt_of_le_of_ne (Real.smoothTransition.nonneg _) ?_
    rw [← h]
    intro h0
    exact hac (by linarith)
  have hlt : 0 < 2 - (a + c) * (a + c) := by
    by_contra hn
    rw [Real.smoothTransition.zero_of_nonpos (not_lt.1 hn)] at hpos
    exact lt_irrefl _ hpos
  have h4 : 4 * (|a| * |c|) ≤ 1 := by
    have h5 : |-(4 * (a * c))| ≤ 1 := by
      rw [h, abs_of_nonneg hpos.le]
      exact Real.smoothTransition.le_one _
    rwa [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h5
  have hc8 : |c| < 1 / 8 := by
    by_contra hn
    have : 1 / 8 ≤ |c| := not_lt.1 hn
    nlinarith [abs_nonneg a, abs_nonneg c]
  have hsum : 15 / 8 < |a + c| := by
    have h6 := abs_sub_abs_le_abs_sub a (-c)
    rw [abs_neg, sub_neg_eq_add] at h6
    linarith
  nlinarith [abs_mul_abs_self (a + c), abs_nonneg (a + c)]

/-- (GEO) away from the inner box the smoothings are the cross. -/
theorem zeroArcs_inter_iff {p : E3} (h2 : 2 < |p 0| ∨ 2 < |p 1|) :
    p ∈ zeroArcs ↔ p ∈ crossArcs := by
  constructor
  · rintro ⟨hz, h⟩
    have hk := sq_sub_sq_of_abs_eq_smoothAbs h
    rcases h2 with h2 | h2
    · have h1 : p 1 = 0 := eq_zero_of_neg_mul_eq_smoothTransition h2 (by rw [← hk]; ring)
      refine Or.inl ⟨h1, ?_⟩
      rw [hz, hill_eq_zero_of_one_le_abs (by linarith)]
    · have h0 : p 0 = 0 := eq_zero_of_neg_mul_eq_smoothTransition h2 (by
        rw [add_comm (p 1) (p 0), ← hk]; ring)
      refine Or.inr ⟨h0, ?_⟩
      rw [hz, hill_eq_zero_of_one_le_abs (by linarith), neg_zero]
  · rintro (⟨h1, hz⟩ | ⟨h0, hz⟩)
    · have h3 : 2 < |p 0| := by
        rcases h2 with h2 | h2
        · exact h2
        · rw [h1, abs_zero] at h2
          linarith
      refine ⟨by rw [hz, hill_eq_zero_of_one_le_abs (by linarith)], ?_⟩
      rw [h1, zero_sub, abs_neg, add_zero, smoothAbs_eq_abs_of_two_le_sq]
      nlinarith [abs_mul_abs_self (p 0), abs_nonneg (p 0)]
    · have h3 : 2 < |p 1| := by
        rcases h2 with h2 | h2
        · rw [h0, abs_zero] at h2
          linarith
        · exact h2
      refine ⟨by rw [hz, hill_eq_zero_of_one_le_abs (by linarith), neg_zero], ?_⟩
      rw [h0, sub_zero, zero_add, smoothAbs_eq_abs_of_two_le_sq]
      nlinarith [abs_mul_abs_self (p 1), abs_nonneg (p 1)]

/-- (GEO) away from the inner box the `∞`-smoothing is the cross. -/
theorem inftyArcs_inter_iff {p : E3} (h2 : 2 < |p 0| ∨ 2 < |p 1|) :
    p ∈ inftyArcs ↔ p ∈ crossArcs := by
  constructor
  · rintro ⟨hz, h⟩
    have hk := sq_sub_sq_of_abs_eq_smoothAbs h
    rcases h2 with h2 | h2
    · have h1 : -p 1 = 0 := eq_zero_of_neg_mul_eq_smoothTransition h2 (by
        have e : (p 0 + -p 1) * (p 0 + -p 1) = (p 1 - p 0) * (p 1 - p 0) := by ring
        rw [e, ← hk]; ring)
      refine Or.inl ⟨neg_eq_zero.1 h1, ?_⟩
      rw [hz, hill_eq_zero_of_one_le_abs (by linarith)]
    · have h0 : -p 0 = 0 := eq_zero_of_neg_mul_eq_smoothTransition h2 (by
        rw [← sub_eq_add_neg, ← hk]; ring)
      refine Or.inr ⟨neg_eq_zero.1 h0, ?_⟩
      rw [hz, hill_eq_zero_of_one_le_abs (by linarith), neg_zero]
  · rintro (⟨h1, hz⟩ | ⟨h0, hz⟩)
    · have h3 : 2 < |p 0| := by
        rcases h2 with h2 | h2
        · exact h2
        · rw [h1, abs_zero] at h2
          linarith
      refine ⟨by rw [hz, hill_eq_zero_of_one_le_abs (by linarith)], ?_⟩
      rw [h1, add_zero, zero_sub, smoothAbs_eq_abs_of_two_le_sq, abs_neg]
      nlinarith [abs_mul_abs_self (p 0), abs_nonneg (p 0)]
    · have h3 : 2 < |p 1| := by
        rcases h2 with h2 | h2
        · rw [h0, abs_zero] at h2
          linarith
        · exact h2
      refine ⟨by rw [hz, hill_eq_zero_of_one_le_abs (by linarith), neg_zero], ?_⟩
      rw [h0, zero_add, sub_zero, smoothAbs_eq_abs_of_two_le_sq]
      nlinarith [abs_mul_abs_self (p 1), abs_nonneg (p 1)]

/-- Away from the inner box each of the two standard smoothings is the cross. -/
theorem mem_smoothing_iff_mem_crossArcs {S : Set E3} (hS : S = zeroArcs ∨ S = inftyArcs) {p : E3}
    (h2 : 2 < |p 0| ∨ 2 < |p 1|) : p ∈ S ↔ p ∈ crossArcs := by
  rcases hS with rfl | rfl
  · exact zeroArcs_inter_iff h2
  · exact inftyArcs_inter_iff h2

end KauffmanSphere

end Skein
