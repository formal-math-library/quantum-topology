/-
Pointed limits in coordinates.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Pullback
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedEmbeddings
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry

/-!
# Pointed limits in coordinates

* `Riemannian.IsPointedLimit.of_coordinates`: parametrisations of exhausting balls of `ℝⁿ` in
  which the metrics tend to a complete metric give a pointed limit, centred at the origin.

Route: closed balls of the limit are compact by completeness and eventually lie in the
parametrised part, where the forms pulled back are at least a quarter of the limit, so their images
cover the balls of half the radius.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open SmoothConvergence (TendstoNear)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open Coord (Space)

/-- The balls of a complete metric lie in compact sets. -/
theorem IsComplete.exists_isCompact_ball_subset {n : ℕ} {H : Type*} [TopologicalSpace H]
    [T2Space H] [PreconnectedSpace H] [ChartedSpace (Space n) H] [IsManifold (𝓡 n) ∞ H]
    {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : H => TangentSpace (𝓡 n) x)}
    (hc : IsComplete h) (p : H) (R : ℝ) : ∃ K : Set H, IsCompact K ∧ ball h p R ⊆ K := by
  obtain ⟨d, hd', hd⟩ := exists_metricSpace h
  let _ : MetricSpace H := d.replaceTopology hd'.symm
  have : ProperSpace H := properSpace_of_isComplete h hc hd
  exact ⟨Metric.closedBall p R, isCompact_closedBall p R,
    (ball_eq_metricBall (g := h) hd p R).subset.trans Metric.ball_subset_closedBall⟩

variable {n : ℕ} {ι : Type*} {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {l : Filter ι}
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M i => TangentSpace (𝓡 n) x)}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : Space n => TangentSpace (𝓡 n) x)}
  {F : ∀ i, Space n → M i} {m : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}

/-- **Pointed limits in coordinates.** Immersions of exhausting balls, injective on them, in
which the metrics tend to a complete metric with all derivatives, make it a pointed limit. -/
theorem IsPointedLimit.of_coordinates
    (hF : ∀ r : ℝ, ∀ᶠ i in l, ContMDiffOn (𝓡 n) (𝓡 n) ∞ (F i) (Metric.ball 0 r) ∧
      InjOn (F i) (Metric.ball 0 r) ∧
      ∀ y ∈ Metric.ball (0 : Space n) r, Function.Injective (mfderiv (𝓡 n) (𝓡 n) (F i) y))
    (hlim : ∀ y, TendstoNear l (fun i => Surgery.pullback (g i) (F i)) m y)
    (hh : ∀ x, h.inner x = m x) (hc : IsComplete h) :
    IsPointedLimit l g (fun i => F i 0) h 0 F := by
  have hchart : ∀ (A : (y : Space n) → TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y →L[ℝ] ℝ)
      (y : Space n), chartMetric A (chartAt (Space n) y) = A := fun A y => by
    rw [chartAt_self_eq]
    exact Surgery.chartMetric_refl A
  have hbdd : ∀ K : Set (Space n), IsCompact K → ∀ᶠ i in l, ∀ y ∈ K,
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ (F i) y := fun K hK => by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_ball 0
    filter_upwards [hF r] with i hi y hy
    exact hi.1.contMDiffAt (Metric.isOpen_ball.mem_nhds (hr hy))
  have hnear : ∀ y, TendstoNear l
      (fun i => chartMetric (comapForm (F i) (g i)) (chartAt (Space n) y))
      (chartMetric h.inner (chartAt (Space n) y)) (chartAt (Space n) y y) := fun y => by
    have e1 : ∀ i, chartMetric (comapForm (F i) (g i)) (chartAt (Space n) y) =
        Surgery.pullback (g i) (F i) := fun i => hchart _ y
    have e2 : chartMetric h.inner (chartAt (Space n) y) = m := (hchart _ y).trans (funext hh)
    rw [funext e1, e2, chartAt_self_eq]
    exact hlim y
  refine ⟨Eventually.of_forall fun _ => rfl, hbdd, fun K hK => ?_, hnear, fun R => ?_⟩
  · obtain ⟨r, hr⟩ := hK.isBounded.subset_ball 0
    exact (hF r).mono fun i hi => hi.2.1.mono hr
  obtain ⟨K, hK, hRK⟩ := hc.exists_isCompact_ball_subset 0 (2 * R)
  refine ⟨K, hK, ?_⟩
  obtain ⟨r, hr0, hr⟩ := hK.isBounded.subset_ball_lt 0 0
  filter_upwards [hF r, eventually_abs_form_sub_le h (fun i => comapForm (F i) (g i))
    (isCompact_closedBall (0 : Space n) r) (fun y _ => hnear y)
    (show (0 : ℝ) < 3 / 4 by norm_num)] with i ⟨hsm, hinj, himm⟩ hcl z hz
  obtain ⟨Φ, hΦs, hΦF, hΦ⟩ := exists_openPartialHomeomorph_interior hinj
    (fun y hy => hsm.contMDiffAt (Metric.isOpen_ball.mem_nhds hy))
    (fun y hy => by
      let L : Space n →L[ℝ] Space n := mfderiv (𝓡 n) (𝓡 n) (F i) y
      exact ⟨himm y hy, LinearMap.surjective_of_injective (f := L.toLinearMap) (himm y hy)⟩)
  rw [Metric.isOpen_ball.interior_eq] at hΦs
  obtain ⟨q, hq, rfl⟩ := exists_preimage_of_riemannianEDist_lt (g := h) (h := g i) (Φ := Φ)
    (p := (0 : Space n)) (R := ENNReal.ofReal (2 * R)) (z := z) hΦ
    (show (0 : ℝ) < 1 / 2 by norm_num)
    (fun x hx v => by
      rw [hΦF]
      have h1 := (abs_le.1 (hcl x (Metric.ball_subset_closedBall (hΦs ▸ hx)) v)).1
      show (1 / 2 : ℝ) ^ 2 * h.inner x v v ≤ comapForm (F i) (g i) x v v
      linarith)
    hK (hΦs ▸ hr) (fun y hy => hRK hy)
    (by
      rw [← ENNReal.ofReal_mul (by norm_num), hΦF, show (1 / 2 : ℝ) * (2 * R) = R by ring]
      exact hz)
  exact ⟨q, hRK hq, by rw [hΦF]⟩

end Riemannian

end
