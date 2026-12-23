/-
Compactness of non-collapsed pointed Ricci flows, through embeddings.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.LimitEmbeddings
import Canon.Lemmas.Riemannian.Surgery.Compactness.Noncollapsed

/-!
# Compactness of pointed Ricci flows

Ricci flows on an interval without a first time, with bounded curvature at bounded distance and
non-collapsed at one time, have a subsequence converging through embeddings to a Ricci flow on a
connected manifold that is complete at that time.

* `Riemannian.exists_limitFlow_of_uniformCharts`: the limit and its embeddings from uniform charts.
* `Riemannian.exists_limitFlow_of_noncollapsed`: from curvature bounds and non-collapsing.
* `Riemannian.IsRicciFlowOn.isComplete_of_bounded`: with bounded curvature the limit is complete at
  every time.
-/

open Filter Set Bundle Topology
open scoped ContDiff Manifold ENNReal
open SmoothConvergence (TendstoNear)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

open Coord (Space)

variable {n : ℕ} {I : Set ℝ} {t₀ : ℝ} {M : ℕ → Type*} [∀ i, MetricSpace (M i)]
  [∀ i, ChartedSpace (Space n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {g : ∀ i, ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
    (fun y : M i => TangentSpace (𝓡 n) y)}
  {x : ∀ i, M i}

/-- In a chart of the atlas the coefficients of a flow are continuous in time with all space
derivatives. -/
theorem IsRicciFlowOn.tendstoNear_chartMetric {H : Type*} [TopologicalSpace H]
    [ChartedSpace (Space n) H] [IsManifold (𝓡 n) ∞ H]
    {gH : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun y : H => TangentSpace (𝓡 n) y)}
    (hg : IsRicciFlowOn gH I) {c : OpenPartialHomeomorph H (Space n)}
    (hc : c ∈ atlas (Space n) H) {t : ℝ} (ht : t ∈ I) {z : Space n} (hz : z ∈ c.target) :
    TendstoNear (𝓝[I] t) (fun s => chartMetric (gH s).inner c) (chartMetric (gH t).inner c) z := by
  refine (tendstoNear_chartMetric_slices (M := fun _ : ℕ => H) (gM := fun _ => gH)
    (e := fun _ : Unit => c) (ψ := fun _ _ => c.symm) (a := ())
    hg.ordConnected hg.nontrivial hg hc (G := fun _ s => chartMetric (gH s).inner c)
    (fun b T hbT hsub => Eventually.of_forall fun _ =>
      Coord.IsFlowOn.mono (hg.isFlowOn_chart hc) hsub)
    (fun b T _ _ => Eventually.of_forall fun _ _ _ => by
      simp only [OpenPartialHomeomorph.symm_symm]
      exact eqOn_refl _ _)
    (fun b T _ _ K _ _ l => Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
      Eventually.of_forall fun _ _ _ => by rw [dist_self]; exact hε) ht hz).2

/-- **Compactness of pointed Ricci flows, through embeddings**, from uniform charts. -/
theorem exists_limitFlow_of_uniformCharts (hI : I.OrdConnected) (hI' : I.Nontrivial)
    (ht₀ : t₀ ∈ I)
    (hflow : ∀ b T, b < T → Icc b T ⊆ I → ∀ᶠ i in atTop, IsRicciFlowOn (g i) (Icc b T))
    (hdist : ∀ i (y z : M i),
      letI : RiemannianBundle (fun y : M i => TangentSpace (𝓡 n) y) :=
        ⟨(g i t₀).toRiemannianMetric⟩
      ENNReal.ofReal (dist y z) = Manifold.riemannianEDist (𝓡 n) y z)
    {ρ : ℕ → ℝ} {χ : ∀ i, M i → OpenPartialHomeomorph (Space n) (M i)}
    (hρ : ∀ m, 0 < ρ m) (hχ : ∀ i p, (χ i p).symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (M i))
    (hcentre : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m,
      Metric.ball 0 (ρ m) ⊆ (χ i p).source ∧ χ i p 0 = p)
    (hlow : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m,
      ∀ y ∈ Metric.ball (0 : Space n) (ρ m), ∀ v,
        4⁻¹ * ‖v‖ ^ 2 ≤ chartMetric (g i t₀).inner (χ i p).symm y v v)
    (hgb : ∀ m k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m,
      ∀ y ∈ Metric.ball (0 : Space n) (ρ m),
        ‖iteratedFDeriv ℝ k (chartMetric (g i t₀).inner (χ i p).symm) y‖ ≤ C)
    (hcurv : ∀ (m : ℕ) b T, Icc b T ⊆ I → ∀ k, ∃ C, ∀ᶠ i in atTop,
      ∀ y ∈ Metric.ball (x i) m, ∀ t ∈ Icc b T, Global.derivSq (g i t) k y ≤ C) :
    ∃ (φ : ℕ → ℕ) (H : Type) (_ : MetricSpace H) (_ : ChartedSpace (Space n) H)
      (_ : IsManifold (𝓡 n) ∞ H)
      (gH : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
        (fun y : H => TangentSpace (𝓡 n) y))
      (p : H) (F : ∀ i, H → M (φ i)),
      StrictMono φ ∧ ProperSpace H ∧ ConnectedSpace H ∧ IsRicciFlowOn gH I ∧
      IsComplete (gH t₀) ∧
      (∀ t ∈ I, IsComplete (gH t) →
        IsPointedLimit atTop (fun i => g (φ i) t) (fun i => x (φ i)) (gH t) p F) ∧
      (∀ y : H, ∀ t ∈ I, ∀ c ∈ IsManifold.maximalAtlas (𝓡 n) ∞ H, y ∈ c.source →
        TendstoNear (atTop ×ˢ 𝓝[I] t)
          (fun q : ℕ × ℝ => chartMetric (comapForm (F q.1) (g (φ q.1) q.2)) c)
          (chartMetric (gH t).inner c) (c y)) ∧
      ∀ K, IsCompact K → ∀ b T, Icc b T ⊆ I → ∀ ε > 0, ∀ᶠ i in atTop, ∀ t ∈ Icc b T, ∀ y ∈ K,
        ∀ v : TangentSpace (𝓡 n) y,
          |Global.comapForm (g (φ i) t) (F i) y v v - (gH t).inner y v v| ≤
            ε * (gH t).inner y v v := by
  obtain ⟨κ, _, o, L, c, φ, H, _, _, _, gH, P, ho, hc, hφ, hproper, hconn, hgH, hcomplete, hP,
      hcov, hu, -, htrans, -, hne⟩ := exists_pointedFlowLimit_of_ricciFlows hI hI' ht₀ hflow
    hdist hρ hχ hcentre hlow hgb hcurv
  have hev : ∀ a, ∀ᶠ i in atTop, Metric.ball 0 (ρ (L a)) ⊆ (χ (φ i) (c (φ i) a)).source ∧
      χ (φ i) (c (φ i) a) 0 = c (φ i) a := fun a =>
    (hφ.tendsto_atTop.eventually (hcentre (L a))).mono fun i hi => hi _ (hc _ a)
  have he : ∀ a, (P a).symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ H := fun a =>
    IsManifold.subset_maximalAtlas (hP a).2
  have h0 : (0 : Space n) ∈ (P o).source := (hP o).1.ge (Metric.mem_ball_self (hρ _))
  obtain ⟨F, hF, hjoint, hclose⟩ := exists_limitEmbeddings (g := gH) (I := I)
    (gM := fun i => g (φ i)) (e := fun a => (P a).symm)
    (ψ := fun i a => χ (φ i) (c (φ i) a)) (x := fun i => x (φ i)) he hcov
    (fun i a => hχ _ _)
    (fun b z hz => by
      filter_upwards [prod_mem_prod (hev b) (Metric.isOpen_ball.mem_nhds ((hP b).1.le hz))]
        with q hq
      exact hq.1.1 hq.2)
    (fun a b y hya hyb => htrans b a _ ((hP b).1.le ((P b).map_target hyb))
      (by rwa [(P b).right_inv hyb]))
    (fun a b z hz z' hz' h => hne a b z ((hP a).1.le hz) z' ((hP b).1.le hz') h)
    (fun a t ht z hz => (tendstoNear_chartMetric_slices (gM := fun i => g (φ i))
      (ψ := fun i a => χ (φ i) (c (φ i) a)) (e := fun a => (P a).symm) hI hI' hgH (hP a).2
      (G := fun i s => chartMetric (g (φ i) s).inner (χ (φ i) (c (φ i) a)).symm)
      (fun b T hbT hsub =>
        ((hφ.tendsto_atTop.eventually (hflow b T hbT hsub)).and (hev a)).mono fun i hi =>
          (hi.1.isFlowOn_of_mem_maximalAtlas (hχ _ _)).restrict (P a).open_source
            ((hP a).1.le.trans hi.2.1))
      (fun b T _ _ => Eventually.of_forall fun i s _ => eqOn_refl _ _)
      (fun b T hbT hsub K hK hKc l => hu a b T hbT hsub K (hK.trans (hP a).1.le) hKc l)
      ht hz).1)
    (fun y t ht => hgH.tendstoNear_chartMetric (chart_mem_atlas _ y) ht
      ((chartAt (Space n) y).map_source (mem_chart_source _ y)))
    (o := o) (p := P o 0) ((P o).map_source h0)
    (by
      filter_upwards [hev o] with i hi
      rw [show (P o).symm (P o 0) = 0 from (P o).left_inv h0]
      exact hi.2.trans (ho _))
  exact ⟨φ, H, inferInstance, inferInstance, inferInstance, gH, P o 0, F, hφ, hproper, hconn,
    hgH, hcomplete, hF, hjoint, hclose⟩

variable [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]

/-- **Compactness of non-collapsed pointed Ricci flows.**  On an interval without a first time,
bounded curvature at bounded distance on compact sets and a lower bound on the volumes of small
balls at the time `t₀` give a subsequence converging to a Ricci flow on a connected manifold,
complete at the time `t₀`, and converging to it as pointed manifolds at each time at which it is
complete. -/
theorem exists_limitFlow_of_noncollapsed (hI : I.OrdConnected)
    (hleft : ∀ t ∈ I, ∃ s ∈ I, s < t) (ht₀ : t₀ ∈ I)
    (hflow : ∀ b T, b < T → Icc b T ⊆ I → ∀ᶠ i in atTop, IsRicciFlowOn (g i) (Icc b T))
    (hdist : ∀ i (y z : M i),
      letI : RiemannianBundle (fun y : M i => TangentSpace (𝓡 n) y) :=
        ⟨(g i t₀).toRiemannianMetric⟩
      ENNReal.ofReal (dist y z) = Manifold.riemannianEDist (𝓡 n) y z)
    (hcurv : ∀ (m : ℕ) b T, b < T → Icc b T ⊆ I → ∃ B, ∀ᶠ i in atTop, ∃ K, IsCompact K ∧
      ball (g i t₀) (x i) m ⊆ K ∧
      ∀ t ∈ Icc b T, ∀ y ∈ K, Global.derivSq (g i t) 0 y ≤ B)
    (hvol : ∀ m : ℕ, ∃ s₀ > 0, ∀ s ∈ Ioc 0 s₀, ∃ v > 0, ∀ᶠ i in atTop,
      ∀ p ∈ ball (g i t₀) (x i) m,
        ENNReal.ofReal v ≤ Riemannian.volumeMeasure (g i t₀) (ball (g i t₀) p s)) :
    ∃ (φ : ℕ → ℕ) (H : Type) (_ : MetricSpace H) (_ : ChartedSpace (Space n) H)
      (_ : IsManifold (𝓡 n) ∞ H)
      (gH : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
        (fun y : H => TangentSpace (𝓡 n) y))
      (p : H) (F : ∀ i, H → M (φ i)),
      StrictMono φ ∧ ProperSpace H ∧ ConnectedSpace H ∧ IsRicciFlowOn gH I ∧
      IsComplete (gH t₀) ∧
      (∀ t ∈ I, IsComplete (gH t) →
        IsPointedLimit atTop (fun i => g (φ i) t) (fun i => x (φ i)) (gH t) p F) ∧
      (∀ y : H, ∀ t ∈ I, ∀ c ∈ IsManifold.maximalAtlas (𝓡 n) ∞ H, y ∈ c.source →
        TendstoNear (atTop ×ˢ 𝓝[I] t)
          (fun q : ℕ × ℝ => chartMetric (comapForm (F q.1) (g (φ q.1) q.2)) c)
          (chartMetric (gH t).inner c) (c y)) ∧
      ∀ K, IsCompact K → ∀ b T, Icc b T ⊆ I → ∀ ε > 0, ∀ᶠ i in atTop, ∀ t ∈ Icc b T, ∀ y ∈ K,
        ∀ v : TangentSpace (𝓡 n) y,
          |Global.comapForm (g (φ i) t) (F i) y v v - (gH t).inner y v v| ≤
            ε * (gH t).inner y v v := by
  obtain ⟨s, hs, hst⟩ := hleft t₀ ht₀
  obtain ⟨ρ, χ, hρ, hχ, hcentre, hlow, hgb, hder⟩ :=
    exists_flowLimitData_of_noncollapsed hI hleft ht₀ hflow hdist hcurv hvol
  exact exists_limitFlow_of_uniformCharts hI (nontrivial_of_mem_mem_ne hs ht₀ hst.ne) ht₀ hflow
    hdist hρ hχ hcentre hlow hgb hder

/-- **Completeness at every time.** A flow with bounded curvature on a closed interval that is
complete at one time is complete at all of them. -/
theorem IsRicciFlowOn.isComplete_of_bounded {H : Type*} [TopologicalSpace H]
    [ChartedSpace (Space n) H] [IsManifold (𝓡 n) ∞ H]
    {gH : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun y : H => TangentSpace (𝓡 n) y)}
    {a b B : ℝ} (hg : IsRicciFlowOn gH (Icc a b))
    (hB : ∀ r ∈ Icc a b, ∀ y, Global.derivSq (gH r) 0 y ≤ B) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hc : IsComplete (gH s)) : IsComplete (gH t) := by
  have key : ∀ p ∈ Icc a b, ∀ q ∈ Icc a b, |q - p| = |t - s| → ∀ (y : H)
      (v : TangentSpace (𝓡 n) y), (gH q).inner y v v ≤
        Real.exp (2 * (n * √B) * |t - s|) * (gH p).inner y v v := fun p hp q hq hpq y v =>
    (Shi.inner_le_exp_mul hg (fun r hr => hB r hr y) hp hq v).trans_eq (by rw [hpq])
  refine hc.of_inner_le (Real.sqrt_pos.2 (Real.exp_pos (2 * (n * √B) * |t - s|)))
    (fun y v => ?_) fun y v => ?_
  · rw [Real.sq_sqrt (Real.exp_pos _).le]
    exact key s hs t ht rfl y v
  · rw [Real.sq_sqrt (Real.exp_pos _).le]
    exact key t ht s hs (abs_sub_comm _ _) y v

end Riemannian
