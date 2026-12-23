/-
The arcs at a slide and the chain of their charts.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.BandMap
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.ReturnCurve
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.SideArc

/-!
# The arcs at a slide

Below a saddle a cap of the left edge lies in one column and two spanning arcs bound the column
which is across the seam from the cap. The segment of the left edge between the starts of these two
arcs is slid along the first arc, the cap and the second arc run backwards. In coordinates along the
three arcs this chain is one map of a position and a height, constant in the position at the two
corners.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsSlideArcs`
* `Manifold3.SeifertIsotopy.Thin.IsSlideCharts`
* `Manifold3.SeifertIsotopy.Thin.chainStep`, `Manifold3.SeifertIsotopy.Thin.slideChain`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A cap `wl` of the left edge at the level `t₀` and two spanning arcs `wA`, `wB` whose right ends
are, across the seam, the ends of the cap, with the segment between their left ends below the
level and beginning at another point of the knot than the cap. -/
structure IsSlideArcs (h : M → ℝ) (a : ℝ × ℝ → M) (lam t₀ δ : ℝ) (pA pB p₀ q₀ : ℝ)
    (wA wl wB : ℝ → ℝ × ℝ) : Prop where
  cap : IsSideArc (h ∘ a) t₀ (-1) p₀ q₀ wl
  cap_short : q₀ < p₀ + lam
  first : IsBandArc (h ∘ a) t₀ wA
  first_left : wA (-1) = (-1, pA)
  first_right : wA 1 = (1, p₀ - δ)
  second : IsBandArc (h ∘ a) t₀ wB
  second_left : wB (-1) = (-1, pB)
  second_right : wB 1 = (1, q₀ - δ)
  seam : ∀ θ : ℝ, a (1, θ) = a (-1, θ + δ)
  gap_lt : pA < pB
  gap_short : pB < pA + lam
  below : ∀ θ ∈ Ioo pA pB, h (a (-1, θ)) < t₀
  apart : ∀ k : ℤ, pA + lam * k ≠ p₀

/-- Charts along the three arcs of a slide which fit at the corners and are separate otherwise. -/
structure IsSlideCharts (h : M → ℝ) (a : ℝ × ℝ → M) (t₀ : ℝ) (wA wl wB : ℝ → ℝ × ℝ)
    (CA CL CB : ℝ × ℝ → ℝ × ℝ) (ε : ℝ) : Prop where
  first : IsArcChart (h ∘ a) t₀ CA ε
  cap : IsArcChart (h ∘ a) t₀ CL ε
  second : IsArcChart (h ∘ a) t₀ CB ε
  first_arc : ∀ y, CA (y, 0) = wA y
  cap_arc : ∀ y, CL (y, 0) = wl y
  second_arc : ∀ y, CB (y, 0) = wB y
  first_corner : ∀ τ, |τ| ≤ ε → a (CA (1, τ)) = a (CL (-1, τ))
  second_corner : ∀ τ, |τ| ≤ ε → a (CB (1, τ)) = a (CL (1, τ))
  separate : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ r ∈ Icc (-1 : ℝ) 1, ∀ τ, |τ| ≤ ε → ∀ k : ℤ,
    CA (y, τ) ≠ CB (r, τ) + (0, (k : ℝ)) ∧ CA (y, τ) ≠ CL (r, τ) + (0, (k : ℝ)) ∧
      CB (y, τ) ≠ CL (r, τ) + (0, (k : ℝ))

/-- The position along the first arc of the chain: it rises from `-1` at `z = -1` and rests at `1`
from `z = -1 / 2` on. -/
def chainStep (z : ℝ) : ℝ :=
  1 - 2 * (1 - edgeStep (-2) (-1 / 2) z) / (1 - edgeStep (-2) (-1 / 2) (-1))

/-- The chain of three charts: along the first, resting at the first corner, along the middle one,
resting at the second corner, and back along the last. -/
def slideChain (a : ℝ × ℝ → M) (CA CL CB : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : M :=
  if x.1 < -1 / 3 then a (CA (chainStep x.1, x.2))
  else if x.1 < 1 / 3 then a (CL (edgeStep (-1 / 4) (1 / 4) x.1, x.2))
  else a (CB (chainStep (-x.1), x.2))

/-- The first step is smooth. -/
theorem contDiff_chainStep : ContDiff ℝ ∞ chainStep :=
  contDiff_const.sub ((contDiff_const.mul (contDiff_const.sub (contDiff_edgeStep _ _))).div_const _)

/-- The first step starts at `-1`. -/
theorem chainStep_neg_one : chainStep (-1) = -1 := by
  have h := strictMonoOn_edgeStep (-2) (-1 / 2) (show (-1 : ℝ) ∈ Icc (-2 : ℝ) (-1 / 2) by norm_num)
    (right_mem_Icc.2 (by norm_num)) (by norm_num)
  rw [edgeStep_of_ge (by norm_num) le_rfl] at h
  rw [chainStep, mul_div_assoc, div_self (by linarith)]
  norm_num

/-- The first step rests from `-1 / 2` on. -/
theorem chainStep_of_ge {z : ℝ} (hz : -1 / 2 ≤ z) : chainStep z = 1 := by
  rw [chainStep, edgeStep_of_ge (by norm_num) hz]
  simp

/-- The first step rises until `-1 / 2`. -/
theorem deriv_chainStep_pos {z : ℝ} (hz : z ∈ Ico (-1 : ℝ) (-1 / 2)) : 0 < deriv chainStep z := by
  have h := strictMonoOn_edgeStep (-2) (-1 / 2) (show (-1 : ℝ) ∈ Icc (-2 : ℝ) (-1 / 2) by norm_num)
    (right_mem_Icc.2 (by norm_num)) (by norm_num)
  rw [edgeStep_of_ge (by norm_num) le_rfl] at h
  have hd := ((((contDiff_edgeStep (-2) (-1 / 2)).differentiable (by simp) z).hasDerivAt.const_sub
    1).const_mul 2 |>.div_const (1 - edgeStep (-2) (-1 / 2) (-1))).const_sub 1
  rw [show deriv chainStep z = _ from hd.deriv, ← neg_div, mul_neg, neg_neg]
  exact div_pos (mul_pos two_pos (deriv_edgeStep_pos ⟨by linarith [hz.1], hz.2⟩)) (by linarith)

/-- The first step rises strictly until `-1 / 2`. -/
theorem strictMonoOn_chainStep : StrictMonoOn chainStep (Icc (-1) (-1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_chainStep.continuous.continuousOn
    fun z hz => deriv_chainStep_pos (Ioo_subset_Ico_self (by rwa [interior_Icc] at hz))

/-- The first step stays between `-1` and `1` after `-1`. -/
theorem chainStep_mem {z : ℝ} (hz : -1 ≤ z) : chainStep z ∈ Icc (-1 : ℝ) 1 := by
  rcases le_or_gt (-1 / 2) z with h | h
  · rw [chainStep_of_ge h]
    norm_num
  · have h1 := strictMonoOn_chainStep.monotoneOn (left_mem_Icc.2 (by norm_num)) ⟨hz, h.le⟩ hz
    have h2 := strictMonoOn_chainStep.monotoneOn ⟨hz, h.le⟩ (right_mem_Icc.2 (by norm_num)) h.le
    rw [chainStep_neg_one] at h1
    rw [chainStep_of_ge le_rfl] at h2
    exact ⟨h1, h2⟩

end Manifold3.SeifertIsotopy.Thin
