/-
A Riemannian metric from compatible local pullbacks.
-/
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap

/-!
# A metric glued from local pullbacks

* `Riemannian.exists_metric_of_cover`: fields of forms on the members of an open cover, smooth,
  symmetric and positive there and equal on the overlaps, are one smooth metric.
* `Riemannian.contDiffAt_chartMetric_of_comap`: the pullback of a smooth field of forms by a smooth
  map is smooth in charts.
-/

open Bundle Filter Function Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **A metric from compatible pieces.** -/
theorem exists_metric_of_cover {ι : Type*} {V : ι → Set N} (hV : ∀ i, IsOpen (V i))
    (hcov : ∀ x, ∃ i, x ∈ V i)
    (G : ι → (x : N) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (hsymm : ∀ i, ∀ x ∈ V i, ∀ v w, G i x v w = G i x w v)
    (hpos : ∀ i, ∀ x ∈ V i, ∀ v, v ≠ 0 → 0 < G i x v v)
    (hagree : ∀ i k, ∀ x ∈ V i, x ∈ V k → ∀ v w, G i x v w = G k x v w)
    (hsmooth : ∀ i, ∀ e ∈ atlas E N, ∀ y ∈ e.target, e.symm y ∈ V i →
      ContDiffAt ℝ ∞ (chartMetric (G i) e) y) :
    ∃ h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : N => TangentSpace 𝓘(ℝ, E) x),
      ∀ i, ∀ x ∈ V i, ∀ v w, h.inner x v w = G i x v w := by
  choose c hc using hcov
  suffices hs : ∀ e ∈ atlas E N, ∀ y ∈ e.target,
      ContDiffAt ℝ ∞ (chartMetric (fun x => G (c x) x) e) y by
    obtain ⟨h, hh⟩ := exists_metric_of_form (fun x => G (c x) x)
      (fun x v w => hsymm _ x (hc x) v w) (fun x v hv => hpos _ x (hc x) v hv) hs
    exact ⟨h, fun i x hx v w => (hh x v w).trans (hagree _ _ x (hc x) hx v w)⟩
  intro e he y hy
  refine (hsmooth _ e he y hy (hc (e.symm y))).congr_of_eventuallyEq ?_
  filter_upwards [e.open_target.mem_nhds hy,
    (e.symm.continuousAt (by simpa using hy)).preimage_mem_nhds
      ((hV _).mem_nhds (hc (e.symm y)))] with z _ hz
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  exact hagree _ _ (e.symm z) (hc _) hz _ _

/-- **Pullbacks are smooth in charts.** Let `G` be the pullback by `f` of the field `G'` on an open
set. In every chart `G` is smooth where `f` is and where `G'` is smooth in a chart of the atlas at
the image. -/
theorem contDiffAt_chartMetric_of_comap
    (G : (x : N) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (G' : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    {f : N → M} {e : OpenPartialHomeomorph N E} (he : e ∈ atlas E N) {y : E} (hy : y ∈ e.target)
    {e' : OpenPartialHomeomorph M E} (he' : e' ∈ atlas E M) (hy' : f (e.symm y) ∈ e'.source)
    {V : Set N} (hV : IsOpen V) (hyV : e.symm y ∈ V) (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f V)
    (hG : ∀ x ∈ V, ∀ v w, G x v w =
      G' (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x w))
    (hG' : ContDiffAt ℝ ∞ (chartMetric G' e') (e' (f (e.symm y)))) :
    ContDiffAt ℝ ∞ (chartMetric G e) y := by
  obtain ⟨hτ, hp⟩ := pullsBackNear_chartMetric_comap G G' he he' hy hy' hV hyV hf hG
  exact contDiffAt_of_pullsBackNear hτ hG' hp

end Riemannian

end
