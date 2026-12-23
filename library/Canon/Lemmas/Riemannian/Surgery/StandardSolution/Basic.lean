/-
Standard solutions: the flows on Euclidean space that start at the standard cap.
-/
import Canon.Lemmas.Riemannian.PositiveRicci.ScalarContractions
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapMetric

/-!
# Standard solutions

A standard solution is a Ricci flow on `ℝⁿ × [0, T)` in the coordinates of `ℝⁿ` that starts at the
standard cap, has non-negative sectional curvature and has every `|∇ᵏRm|` bounded on each
`[0, τ]`, `τ < T`. Every limit of rescaled surgery caps is one; none of the results about them uses
that there is only one.

* `Riemannian.IsStandardSolution`: the predicate.
* `Riemannian.IsStandardSolution.isFlowOn_Icc`, `exists_bound_ricComp`: its first consequences.
-/

open scoped ContDiff Topology
open Set

namespace Riemannian

variable {n : ℕ}

/-- A flow on `ℝⁿ × [0, T)` from the standard cap with non-negative sectional curvature and all
derivatives of the curvature bounded on compact intervals of time. -/
structure IsStandardSolution (G : ℝ → Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ)
    (T : ℝ) : Prop where
  /-- The time of existence is positive. -/
  pos : 0 < T
  /-- It is a Ricci flow. -/
  isFlowOn : Coord.IsFlowOn G (Ico 0 T) univ
  /-- It starts at the cap. -/
  initial : G 0 = StandardCap.capCoord
  /-- The sectional curvature is non-negative. -/
  nonneg : ∀ t ∈ Ico 0 T, ∀ y u v, 0 ≤ G t y (curvature (G t) y u v v) u
  /-- All derivatives of the curvature are bounded on compact intervals of time. -/
  bounded : ∀ τ < T, ∀ k, ∃ C, ∀ t ∈ Icc 0 τ, ∀ y, Coord.derivSq (G t) k y ≤ C

namespace IsStandardSolution

variable {G : ℝ → Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ} {T τ : ℝ}

/-- A standard solution on a closed interval of time. -/
theorem isFlowOn_Icc (h : IsStandardSolution G T) (hτ : τ < T) :
    Coord.IsFlowOn G (Icc 0 τ) univ where
  isMetricOn := h.isFlowOn.isMetricOn
  contDiffOn := h.isFlowOn.contDiffOn.mono
    (prod_mono (Icc_subset_Ico_right hτ) subset_rfl)
  hasDerivWithinAt t ht y hy i j :=
    (h.isFlowOn.hasDerivWithinAt t (Icc_subset_Ico_right hτ ht) y hy i j).mono
      (Icc_subset_Ico_right hτ)

/-- On compact intervals of time the derivatives of the Ricci tensor are bounded. -/
theorem exists_bound_ricComp (h : IsStandardSolution G T) (hτ : τ < T) (k : ℕ) :
    ∃ C, ∀ t ∈ Icc 0 τ, ∀ y,
      Coord.compSq (G t) (Coord.covIter (G t) k (Coord.ricComp (G t))) y ≤ C := by
  obtain ⟨C, hC⟩ := h.bounded τ hτ k
  exact ⟨(n : ℝ) ^ 2 * C, fun t ht y =>
    (Coord.compSq_covIter_ricComp_le (h.isFlowOn.isMetricOn t) (mem_univ y) k).trans
      (mul_le_mul_of_nonneg_left (hC t ht y) (by positivity))⟩

end IsStandardSolution

end Riemannian
