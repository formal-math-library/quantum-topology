/-
Short-time existence for the Ricci–DeTurck flow and the Ricci flow.
-/
import Canon.Lemmas.RicciFlow.Ambient.Bounds
import Canon.Lemmas.RicciFlow.Ambient.Equation
import Canon.Lemmas.RicciFlow.DeTurck.Flow
import Canon.Lemmas.RicciFlow.Pullback.RicciFlow
import Canon.Lemmas.Parabolic.Torus.Quasilinear.Existence

/-!
# Short-time existence from a bounded family of initial metrics

* `Riemannian.Ambient.isFlowOn_of_isSolutionOn`: a solution of the system on the torus whose
  values on the manifold stay where the weight is one gives a Ricci–DeTurck flow.
* `Riemannian.DeTurck.exists_isFlowOn`: on a closed manifold the metrics of a bounded family
  start Ricci–DeTurck flows on a common interval of time.
* `Riemannian.exists_uniform_time_isRicciFlowOn`: they start Ricci flows on a common interval of
  time.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

namespace Ambient

variable {d : ℕ} (A : Ambient n d M)

/-- The values on the manifold of a tuple of functions on the torus, as matrices. -/
def restrict (W : Fin (d * d) → (Fin d → ℝ) → ℝ) (x : M) : Fin d → Fin d → ℝ :=
  toMat fun i => W i (A.emb x)

omit [IsManifold (𝓡 n) ∞ M] in
/-- The restriction of smooth functions is smooth. -/
theorem contMDiff_restrict {W : Fin (d * d) → (Fin d → ℝ) → ℝ} (hW : ∀ i, ContDiff ℝ ∞ (W i)) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin d → Fin d → ℝ) ∞ (A.restrict W) := by
  have h : ContDiff ℝ ∞ fun z => toMat fun i => W i z :=
    contDiff_toMat.comp (contDiff_pi.2 hW)
  exact h.comp_contMDiff A.contMDiff_emb

/-- A solution of the system on the torus gives a Ricci–DeTurck flow. -/
theorem isFlowOn_of_isSolutionOn {θ : (Fin d → Fin d → ℝ) → ℝ} (hθ : IsWeight θ) {T : ℝ}
    {U : ℝ → Fin (d * d) → (Fin d → ℝ) → ℝ} (hU : (A.deTurckSystem θ).IsSolutionOn 0 T U)
    (h1 : ∀ t ∈ Icc 0 T, ∀ x, θ (A.restrict (U t) x) = 1)
    {b : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)}
    (hb : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ y ∈ e.target,
      chartMetric b.inner e y = A.form e (fun _ => unitMat) y)
    {h : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)}
    (hh : ∀ t ∈ Icc 0 T, ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ y ∈ e.target,
      chartMetric (h t).inner e y = A.form e (A.restrict (U t) ∘ e.symm) y) :
    DeTurck.IsFlowOn b h T where
  contDiffOn_chartMetric e he := by
    have hu : ∀ i, ContDiffOn ℝ ∞
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) => U p.1 i (A.coord e p.2)) (Icc 0 T ×ˢ e.target) :=
      fun i => (hU.contDiffOn i).comp
        (contDiff_fst.contDiffOn.prodMk ((A.contDiffOn_coord he).comp contDiff_snd.contDiffOn
          fun p hp => hp.2)) fun p hp => ⟨hp.1, mem_univ _⟩
    have hD : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => fderiv ℝ (A.coord e) p.2)
        (Icc 0 T ×ˢ e.target) :=
      ((A.contDiffOn_coord he).fderiv_of_isOpen e.open_target (m := ∞) (by simp)).comp
        contDiff_snd.contDiffOn fun p hp => hp.2
    exact ((contDiff_formAt (n := n) (d := d)).comp_contDiffOn
      (f := fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        ((toMat fun i => U p.1 i (A.coord e p.2)), fderiv ℝ (A.coord e) p.2))
      ((contDiff_toMat.comp_contDiffOn (contDiffOn_pi.2 hu)).prodMk hD)).congr
        fun p hp => hh p.1 hp.1 e he p.2 hp.2
  equation e he t ht y hy v w := by
    have hUs : ∀ i, ContDiff ℝ ∞ (U t i) := fun i => contDiffOn_univ.1
      ((hU.contDiffOn i).comp (contDiffOn_const.prodMk contDiffOn_id) fun z _ => ⟨ht, mem_univ _⟩)
    set u : EuclideanSpace ℝ (Fin n) → Fin d → Fin d → ℝ := A.restrict (U t) ∘ e.symm with hu
    have hG : IsMetricOn (A.form e u) e.target :=
      A.isMetricOn_form he e.open_target subset_rfl
        (contMDiffOn_iff_contDiffOn.1 ((A.contMDiff_restrict hUs).comp_contMDiffOn
          (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he))))
        fun z _ => hθ.isPosForm _ (subset_tsupport θ ((h1 t ht (e.symm z)).trans_ne one_ne_zero))
    have hB : IsMetricOn (A.form e fun _ => unitMat) e.target :=
      A.isMetricOn_form he e.open_target subset_rfl contDiffOn_const fun _ _ => isPosForm_unitMat
    have hop : DeTurck.operator (chartMetric (h t).inner e) (chartMetric b.inner e) y v w =
        DeTurck.operator (A.form e u) (A.form e fun _ => unitMat) y v w := by
      have hev₁ : ∀ᶠ z in 𝓝 (id y), A.form e u z = chartMetric (h t).inner e z :=
        (e.open_target.eventually_mem hy).mono fun z hz => (hh t ht e he z hz).symm
      have hev₂ : ∀ᶠ z in 𝓝 (id y), A.form e (fun _ => unitMat) z = chartMetric b.inner e z :=
        (e.open_target.eventually_mem hy).mono fun z hz => (hb e he z hz).symm
      have key := DeTurck.operator_pullback (τ := id) (isMetricOn_chartMetric (h t) he) hG
        (isMetricOn_chartMetric b he) hB hy hy contDiffAt_id
        ((pullsBackNear_id _ y).congr_right continuousAt_id hev₁)
        ((pullsBackNear_id _ y).congr_right continuousAt_id hev₂) v w
      rw [fderiv_id] at key
      exact key.symm
    rw [hop, hu]
    have hrhs := A.formAt_rhs_eq_operator hθ he hy hUs t (h1 t ht (e.symm y)) v w
    show HasDerivWithinAt (fun s => chartMetric (h s).inner e y v w)
      (DeTurck.operator (A.form e fun z => toMat fun i => U t i (A.coord e z))
        (A.form e fun _ => unitMat) y v w) (Icc 0 T) t
    rw [← hrhs]
    refine HasDerivWithinAt.congr (f := fun s => formAt (toMat fun i => U s i (A.coord e y))
      (fderiv ℝ (A.coord e) y) v w) ?_
      (fun s hs => by rw [hh s hs e he y hy]; rfl) (by rw [hh t ht e he y hy]; rfl)
    simp only [formAt_apply, toMat]
    exact HasDerivWithinAt.fun_sum fun a _ => HasDerivWithinAt.fun_sum fun b' _ =>
      ((((hU.equation t ht (finProdFinEquiv (a, b')) _).add
        (hU.equation t ht (finProdFinEquiv (b', a)) _)).div_const 2).mul_const _)

/-- The metrics of a bounded family start solutions of the system on a common interval of time,
which stay on the manifold where the weight is one. -/
theorem exists_isSolutionOn_near [CompactSpace M]
    {G : Set (ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))} (hG : IsBoundedFamily G) :
    ∃ θ : (Fin d → Fin d → ℝ) → ℝ, IsWeight θ ∧ ∃ T > 0, ∀ g₀ ∈ G,
      ∃ U, (A.deTurckSystem θ).IsSolutionOn 0 T U ∧
        (∀ t ∈ Icc 0 T, ∀ x, θ (A.restrict (U t) x) = 1) ∧
        A.restrict (U 0) = A.encode g₀ := by
  obtain ⟨R, K, hK, hKp, hbd⟩ := A.exists_bounds_encode hG (2 * d + 10)
  obtain ⟨θ, hθ, hθ1⟩ := exists_isWeight hK hKp
  obtain ⟨O, hO, hKO, hO1⟩ := mem_nhdsSet_iff_exists.1 hθ1
  obtain ⟨δ, hδ, hδO⟩ := hK.exists_thickening_subset_open hO hKO
  obtain ⟨T₀, hT₀, -, C, hsol⟩ := Parabolic.QuasilinearSystem.exists_solution
    (A.isAdmissible_deTurckSystem hθ) R 0
  set T : ℝ := min T₀ (δ / 2 / (|C| + 1))
  refine ⟨θ, hθ, T, lt_min hT₀ (div_pos (half_pos hδ) (by positivity)), fun g₀ hg₀ => ?_⟩
  obtain ⟨hgK, hgR⟩ := hbd g₀ hg₀
  set U₀ : Fin (d * d) → (Fin d → ℝ) → ℝ := fun i => A.ext fun x =>
    A.encode g₀ x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 with hU₀def
  have hU₀ : ∀ i, Parabolic.IsPeriodic (U₀ i) ∧ ContDiff ℝ ∞ (U₀ i) := fun i => by
    have hc : ContDiff ℝ ∞ fun V : Fin d → Fin d → ℝ =>
        V (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 := by fun_prop
    exact ⟨A.isPeriodic_ext _, A.contDiff_ext (hc.comp_contMDiff (A.contMDiff_encode g₀))⟩
  obtain ⟨U, hU, hU0, hspeed⟩ := hsol 0 (left_mem_Icc.2 le_rfl) U₀ hU₀ hgR
  rw [zero_add] at hU hspeed
  have hsub : Icc 0 T ⊆ Icc 0 T₀ := Icc_subset_Icc_right (min_le_left _ _)
  have hres : ∀ x a b, A.encode g₀ x a b = U₀ (finProdFinEquiv (a, b)) (A.emb x) := fun x a b => by
    simp only [hU₀def, ext_emb, Equiv.symm_apply_apply]
  refine ⟨U, ⟨fun i => (hU.contDiffOn i).mono (prod_mono hsub subset_rfl),
      fun t ht => hU.periodic t (hsub ht),
      fun t ht i x => (hU.equation t (hsub ht) i x).mono hsub⟩, fun t ht x => hO1 ?_,
    funext fun x => funext fun a => funext fun b => by
      rw [hres x a b, restrict, toMat, hU0]⟩
  refine hδO (Metric.mem_thickening_iff.2 ⟨A.encode g₀ x, hgK x, ?_⟩)
  have hb : ∀ i, |U t i (A.emb x) - U₀ i (A.emb x)| ≤ δ / 2 := fun i => by
    refine (hspeed t (hsub ht) i (A.emb x)).trans ?_
    rw [sub_zero]
    calc C * t ≤ (|C| + 1) * (δ / 2 / (|C| + 1)) :=
          mul_le_mul (by linarith [le_abs_self C]) (ht.2.trans (min_le_right _ _)) ht.1
            (by positivity)
      _ = δ / 2 := by field_simp
  refine lt_of_le_of_lt ?_ (half_lt_self hδ)
  refine (dist_pi_le_iff (half_pos hδ).le).2 fun a => (dist_pi_le_iff (half_pos hδ).le).2
    fun b => ?_
  rw [Real.dist_eq, hres x a b]
  exact hb (finProdFinEquiv (a, b))

/-- A solution of the system that starts at the matrices of a metric gives a Ricci–DeTurck flow
that starts at the metric. -/
theorem exists_isFlowOn_of_isSolutionOn {θ : (Fin d → Fin d → ℝ) → ℝ} (hθ : IsWeight θ) {T : ℝ}
    (hT : 0 ≤ T) {U : ℝ → Fin (d * d) → (Fin d → ℝ) → ℝ}
    (hU : (A.deTurckSystem θ).IsSolutionOn 0 T U)
    (h1 : ∀ t ∈ Icc 0 T, ∀ x, θ (A.restrict (U t) x) = 1)
    (g₀ : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (h0 : A.restrict (U 0) = A.encode g₀) :
    ∃ b h, DeTurck.IsFlowOn b h T ∧ h 0 = g₀ := by
  classical
  have hUs : ∀ t ∈ Icc 0 T, ∀ i, ContDiff ℝ ∞ (U t i) := fun t ht i => contDiffOn_univ.1
    ((hU.contDiffOn i).comp (contDiffOn_const.prodMk contDiffOn_id) fun z _ => ⟨ht, mem_univ _⟩)
  have hp : ∀ t ∈ Icc 0 T, ∀ x, IsPosForm (A.restrict (U t) x) := fun t ht x =>
    hθ.isPosForm _ (subset_tsupport θ ((h1 t ht x).trans_ne one_ne_zero))
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x), ∀ t ∈ Icc 0 T, ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
      ∀ y ∈ e.target, chartMetric (h t).inner e y = A.form e (A.restrict (U t) ∘ e.symm) y := by
    refine ⟨fun t => if ht : t ∈ Icc 0 T then
      A.metricOfField (A.contMDiff_restrict (hUs t ht)) (hp t ht) else g₀, fun t ht e he y hy => ?_⟩
    simp only [dif_pos ht]
    exact A.chartMetric_metricOfField (A.contMDiff_restrict (hUs t ht)) (hp t ht) he hy
  obtain ⟨b, hb⟩ : ∃ b : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x), ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
      ∀ y ∈ e.target, chartMetric b.inner e y = A.form e (fun _ => unitMat) y :=
    ⟨A.metricOfField (u := fun _ => unitMat) contMDiff_const (fun _ => isPosForm_unitMat),
      fun e he y hy => A.chartMetric_metricOfField (u := fun _ => unitMat) contMDiff_const
        (fun _ => isPosForm_unitMat) he hy⟩
  refine ⟨b, h, A.isFlowOn_of_isSolutionOn hθ hU h1 hb hh, ?_⟩
  have h00 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
  have heq : (h 0).inner = g₀.inner := by
    funext x
    have hx := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
    refine (LocalModels.chartMetric_chartAt (h 0).inner x).symm.trans ?_
    rw [hh 0 h00 _ (chart_mem_atlas _ x) _ hx, h0]
    exact (A.form_encode g₀ (chart_mem_atlas _ x) hx).trans
      (LocalModels.chartMetric_chartAt g₀.inner x)
  revert heq
  cases h 0
  cases g₀
  rintro rfl
  rfl

end Ambient

namespace DeTurck

/-- **Short-time existence for the Ricci–DeTurck flow, uniform on bounded families.** -/
theorem exists_isFlowOn [CompactSpace M] [T2Space M]
    {G : Set (ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))} (hG : IsBoundedFamily G) :
    ∃ T > 0, ∀ g₀ ∈ G, ∃ b h, IsFlowOn b h T ∧ h 0 = g₀ := by
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨1, one_pos, fun g₀ _ => ⟨g₀, fun _ => g₀, ⟨fun e _ p hp => ?_,
      fun e _ t _ y hy => (hM.false (e.symm y)).elim⟩, rfl⟩⟩
    exact (hM.false (e.symm p.2)).elim
  obtain ⟨d, ⟨A⟩⟩ := Ambient.exists_ambient (n := n) (M := M)
  obtain ⟨θ, hθ, T, hT, hsol⟩ := A.exists_isSolutionOn_near hG
  refine ⟨T, hT, fun g₀ hg₀ => ?_⟩
  obtain ⟨U, hU, h1, h0⟩ := hsol g₀ hg₀
  exact A.exists_isFlowOn_of_isSolutionOn hθ hT.le hU h1 g₀ h0

end DeTurck

/-- **Short-time existence for the Ricci flow, uniform on bounded families.** -/
theorem exists_uniform_time_isRicciFlowOn [CompactSpace M] [T2Space M]
    {G : Set (ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))} (hG : IsBoundedFamily G) :
    ∃ T > 0, ∀ g₀ ∈ G, ∃ g, IsRicciFlowOn g (Ico 0 T) ∧ g 0 = g₀ := by
  obtain ⟨T, hT, hflow⟩ := DeTurck.exists_isFlowOn hG
  refine ⟨T / 2, half_pos hT, fun g₀ hg₀ => ?_⟩
  obtain ⟨b, h, hh, h0⟩ := hflow g₀ hg₀
  obtain ⟨g, hg, hg0⟩ := hh.exists_isRicciFlowOn hT
  exact ⟨g, hg, hg0.trans h0⟩

end Riemannian
