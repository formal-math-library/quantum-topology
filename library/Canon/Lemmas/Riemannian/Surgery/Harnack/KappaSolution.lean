/-
The Harnack inequalities of kappa solutions and of nonnegatively curved flows of dimension three.
-/
import Canon.Lemmas.Riemannian.Surgery.Harnack.Ancient
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.OfFlow

/-!
# The Harnack inequalities of kappa solutions

Up to dimension three a kappa solution has a nonnegative curvature operator, so on a connected
manifold Hamilton's inequalities hold.

* `Riemannian.KappaSolutions.IsKappaSolution.trace_harnack`: the trace Harnack inequality.
* `Riemannian.KappaSolutions.IsKappaSolution.gradInner_scal_le`: `|dR|² ≤ R ∂R`.
* `Riemannian.KappaSolutions.rate_add_div_nonneg`: `∂R + R / (t - a) ≥ 0` during an interval
  `[a, b]` for a complete flow of dimension three of nonnegative, bounded curvature.
-/

open Bundle Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace KappaSolutions

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {κ : ℝ}
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

omit [T2Space M] [PreconnectedSpace M] in
/-- Up to dimension three the curvature operator of a kappa solution is nonnegative. -/
theorem IsKappaSolution.isNonnegOperator_curvatureOperator (h : IsKappaSolution κ g) (hn : n ≤ 3)
    {t : ℝ} (ht : t ≤ 0) (x : M) :
    TensorCalc.IsNonnegOperator (Global.curvatureOperator (g t) x) :=
  Global.isNonnegOperator_curvatureOperator_of_le_three hn (h.nonneg t ht x)

/-- **The trace Harnack inequality of a kappa solution.** -/
theorem IsKappaSolution.trace_harnack (h : IsKappaSolution κ g) (hn : n ≤ 3) {t : ℝ} (ht : t ≤ 0)
    (x : M) (v : Fin n → ℝ) :
    0 ≤ Global.lap (g t) (Global.scal (g t)) x + 2 * Global.ricNormSq (g t) x +
      2 * ∑ i, v i * Coord.pd i (Coord.scal (Global.chartG (g t) x)) (Global.chartPt x) +
      2 * ∑ i, ∑ j, v i * v j * Coord.ric (Global.chartG (g t) x) i j (Global.chartPt x) :=
  let ⟨_, hK⟩ := h.bounded
  Global.trace_harnack_of_ancient h.flow h.isComplete hK
    (fun _ hs y => h.isNonnegOperator_curvatureOperator hn hs y) ht x v

/-- **The gradient Harnack inequality `|dR|² ≤ R ∂R` of a kappa solution.** -/
theorem IsKappaSolution.gradInner_scal_le (h : IsKappaSolution κ g) (hn : n ≤ 3) {t : ℝ}
    (ht : t ≤ 0) (x : M) :
    Global.gradInner (g t) (Global.scal (g t)) (Global.scal (g t)) x ≤
      Global.scal (g t) x *
        (Global.lap (g t) (Global.scal (g t)) x + 2 * Global.ricNormSq (g t) x) :=
  let ⟨_, hK⟩ := h.bounded
  Global.gradInner_scal_le_of_ancient h.flow h.isComplete hK
    (fun _ hs y => h.isNonnegOperator_curvatureOperator hn hs y) ht x

/-- **The Harnack inequality of a limit of blow-ups**: along a complete flow of dimension three
during `[a, b]` of nonnegative curvature with `R` bounded, `∂R + R / (t - a) ≥ 0`. -/
theorem rate_add_div_nonneg {N : Type*} [TopologicalSpace N] [T2Space N] [PreconnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {h : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : N => TangentSpace (𝓡 3) x)} {a b B : ℝ} (hg : IsRicciFlowOn h (Icc a b))
    (hc : ∀ t ∈ Icc a b, IsComplete (h t))
    (hnn : ∀ t ∈ Icc a b, HasNonnegSectionalCurvature (h t))
    (hB : ∀ t ∈ Icc a b, ∀ x, Global.scal (h t) x ≤ B) {t : ℝ} (ht : t ∈ Ioc a b) (x : N) :
    0 ≤ Global.lap (h t) (Global.scal (h t)) x + 2 * Global.ricNormSq (h t) x +
      Global.scal (h t) x / (t - a) := by
  simpa using Global.trace_harnack_of_nonneg hg hc (K := √3 * B)
    (fun s hs y => ((hnn s hs).curvatureNorm_le y).trans
      (mul_le_mul_of_nonneg_left (hB s hs y) (Real.sqrt_nonneg _)))
    (fun s hs y => Global.isNonnegOperator_curvatureOperator_of_le_three le_rfl (hnn s hs y))
    ht x 0

end KappaSolutions

end Riemannian
