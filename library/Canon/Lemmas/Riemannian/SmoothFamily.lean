/-
Families of metrics that are smooth in time and space together.
-/
import Canon.Lemmas.Riemannian.LocalModels
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth families of metrics

* `Riemannian.uniqueDiffWithinAt_of_ordConnected`: derivatives within an interval of times.
* `Riemannian.differentiableWithinAt_inner`: a family whose coefficients in charts are smooth in
  time and space together gives, at each point, a metric that is differentiable in time.
-/

open scoped Manifold ContDiff
open Bundle Set

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ} {t : ℝ}

/-- An interval with more than one point has unique derivatives at each of its points. -/
theorem uniqueDiffWithinAt_of_ordConnected (hI : I.OrdConnected) (hn : I.Nontrivial)
    (ht : t ∈ I) : UniqueDiffWithinAt ℝ I t := by
  obtain ⟨a, ha, b, hb, hab⟩ := hn.exists_lt
  exact uniqueDiffOn_convex hI.convex ((nonempty_Ioo.2 hab).mono
    (interior_maximal (Ioo_subset_Icc_self.trans (hI.out ha hb)) isOpen_Ioo)) t ht

/-- The coefficients of a smooth family of metrics at a point are differentiable in time. -/
theorem differentiableWithinAt_inner
    (h : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => chartMetric (g p.1).inner e p.2) (I ×ˢ e.target))
    (ht : t ∈ I) (x : M) (v w : TangentSpace (𝓡 n) x) :
    DifferentiableWithinAt ℝ (fun s => (g s).inner x v w) I t := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hy : e x ∈ e.target := e.map_source (mem_chart_source _ x)
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x
  have hf : ContDiffOn ℝ ∞ (fun s : ℝ => (s, e x)) I := contDiffOn_id.prodMk contDiffOn_const
  have hm : MapsTo (fun s : ℝ => (s, e x)) I (I ×ˢ e.target) := fun s hs => ⟨hs, hy⟩
  have h1 : ContDiffOn ℝ ∞ (fun s => chartMetric (g s).inner e (e x)) I :=
    ContDiffOn.comp (g := fun p : ℝ × EuclideanSpace ℝ (Fin n) => chartMetric (g p.1).inner e p.2)
      (f := fun s : ℝ => (s, e x)) (h e he) hf hm
  have h2 := (((h1.differentiableOn (by simp)) t ht).clm_apply
    (differentiableWithinAt_const (show EuclideanSpace ℝ (Fin n) from v))).clm_apply
      (differentiableWithinAt_const (show EuclideanSpace ℝ (Fin n) from w))
  have key : ∀ s, (g s).inner x v w = chartMetric (g s).inner e (e x) v w := fun s =>
    (congrArg (fun B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
      B v w) (LocalModels.chartMetric_chartAt (g s).inner x)).symm
  exact h2.congr (fun s _ => key s) (key t)

end Riemannian
