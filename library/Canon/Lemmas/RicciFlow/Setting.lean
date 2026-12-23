/-
Bounded families of metrics, restriction and translation of Ricci flows.
-/
import Canon.Lemmas.RicciFlow.Derivative
import Canon.Riemannian.RicciFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The interface of the short-time theory of Ricci flow

* `Riemannian.IsBoundedFamily G`: a set of metrics that is bounded in every `C^k` on compact
  parts of charts and uniformly positive there. This is what the time of existence depends on.
* `Riemannian.IsRicciFlowOn.mono`, `Riemannian.IsRicciFlowOn.comp_sub`: a Ricci flow on a smaller
  interval, and with the time moved.
-/

open scoped Manifold ContDiff Topology

open Bundle Set

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- A set of metrics is bounded: on each compact subset of each chart the derivatives of the
coefficients of each order are bounded uniformly, and so is the metric from below. -/
structure IsBoundedFamily
    (G : Set (ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))) : Prop where
  /-- Bounds of all derivatives. -/
  deriv_le : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ K, IsCompact K → K ⊆ e.target → ∀ k : ℕ,
    ∃ B, ∀ g ∈ G, ∀ y ∈ K, ‖iteratedFDeriv ℝ k (chartMetric g.inner e) y‖ ≤ B
  /-- Uniform positivity. -/
  pos : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ K, IsCompact K → K ⊆ e.target →
    ∃ ε > 0, ∀ g ∈ G, ∀ y ∈ K, ∀ v, ε * ‖v‖ ^ 2 ≤ chartMetric g.inner e y v v

variable {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
  (fun x : M => TangentSpace (𝓡 n) x)} {I J : Set ℝ}

/-- A Ricci flow is one on every smaller interval with more than one point. -/
theorem IsRicciFlowOn.mono (hg : IsRicciFlowOn g I) (hJI : J ⊆ I) (hJ : J.OrdConnected)
    (hJn : J.Nontrivial) : IsRicciFlowOn g J where
  ordConnected := hJ
  nontrivial := hJn
  contDiffOn_chartMetric e he := (hg.contDiffOn_chartMetric e he).mono (prod_mono hJI subset_rfl)
  derivWithin_inner t ht x v w := ((hg.hasDerivWithinAt_inner t (hJI ht) x v w).mono hJI).derivWithin
    (uniqueDiffWithinAt_of_ordConnected hJ hJn ht)

/-- A Ricci flow with the time moved by `c`. -/
theorem IsRicciFlowOn.comp_sub (hg : IsRicciFlowOn g I) (c : ℝ) :
    IsRicciFlowOn (fun t => g (t - c)) ((fun t => t - c) ⁻¹' I) where
  ordConnected := hg.ordConnected.preimage_mono fun a b h => sub_le_sub_right h c
  nontrivial := hg.nontrivial.preimage (fun y => ⟨y + c, by simp⟩)
  contDiffOn_chartMetric e he :=
    (hg.contDiffOn_chartMetric e he).comp
      (f := fun p : ℝ × EuclideanSpace ℝ (Fin n) => (p.1 - c, p.2))
      ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn
      fun p hp => ⟨hp.1, hp.2⟩
  derivWithin_inner t ht x v w := by
    refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffWithinAt_of_ordConnected (hg.ordConnected.preimage_mono fun a b h => sub_le_sub_right h c) (hg.nontrivial.preimage (fun y => ⟨y + c, by simp⟩)) ht)
    have h1 : HasDerivWithinAt (fun s => s - c) 1 ((fun s => s - c) ⁻¹' I) t :=
      ((hasDerivAt_id t).sub_const c).hasDerivWithinAt
    have h2 := (hg.hasDerivWithinAt_inner (t - c) ht x v w).scomp t h1 (mapsTo_preimage _ _)
    simpa [Function.comp_def] using h2

end Riemannian
