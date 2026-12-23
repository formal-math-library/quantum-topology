/-
Two Ricci flows on a closed manifold with the same initial metric.
-/
import Canon.Lemmas.RicciFlow.Uniqueness.DifferenceSystem
import Canon.Lemmas.RicciFlow.Uniqueness.Localisation
import Canon.Lemmas.Riemannian.PositiveRicci.Setting
import Canon.Lemmas.Riemannian.Warped
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.LinearAlgebra.Determinant

/-!
# Uniqueness of Ricci flow on a closed manifold from the energy inequality

The sum over finitely many charts of the localised energies of two Ricci flows satisfies
`E' ≤ C E`, and vanishes at time `0` when the flows start from the same metric; so the flows agree.

* `Riemannian.RicciFlowUniqueness.isInvertible_transition`: transition maps have invertible
  derivatives.
* `Riemannian.RicciFlowUniqueness.eq_of_hasDivergenceEvolution`: uniqueness, given the evolution
  equation of the curvature in divergence form.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Riemannian

namespace RicciFlowUniqueness

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Coord

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The derivative of a transition map of the atlas is invertible, and so has non-zero
determinant. -/
theorem isInvertible_transition {e e' : OpenPartialHomeomorph M (Space n)}
    (he : e ∈ atlas (Space n) M) (he' : e' ∈ atlas (Space n) M)
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
    {y : Space n} (hy : y ∈ e.target) (hy' : e.symm y ∈ e'.source) :
    (fderiv ℝ (e' ∘ e.symm) y).IsInvertible ∧ (fderiv ℝ (e' ∘ e.symm) y).det ≠ 0 := by
  have hm := isMetricOn_chartMetric g he
  have hp := pullsBackNear_chartMetric g he he' hy hy'
  set l := LinearEquiv.ofBijective (fderiv ℝ (e' ∘ e.symm) y).toLinearMap
    ⟨injective_fderiv_of_pullsBack hm hy hp, surjective_fderiv_of_pullsBack hm hy hp⟩
  have hl : (l.toContinuousLinearEquiv : Space n →L[ℝ] Space n) = fderiv ℝ (e' ∘ e.symm) y :=
    ContinuousLinearMap.ext fun z => rfl
  refine ⟨⟨l.toContinuousLinearEquiv, hl⟩, ?_⟩
  have h := LinearEquiv.isUnit_det' l
  rw [ContinuousLinearMap.det]
  exact h.ne_zero

/-- A metric is determined by the components of its expression in charts around each point. -/
theorem eq_of_forall_gram_eq
    {g g' : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
    (h : ∀ x : M, ∃ e ∈ atlas (Space n) M, x ∈ e.source ∧
      ∀ i j, gram (chartMetric g.inner e) (e x) i j = gram (chartMetric g'.inner e) (e x) i j) :
    g = g' := by
  refine ContMDiffRiemannianMetric.ext_inner fun x v w => ?_
  obtain ⟨e, he, hx, hg⟩ := h x
  rw [← chartMetric_apply_mfderiv g he hx v w, ← chartMetric_apply_mfderiv g' he hx v w]
  refine congrArg (fun B : Space n →L[ℝ] Space n →L[ℝ] ℝ =>
    B (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w)) ?_
  refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
  rw [← sum_smul_vec a, ← sum_smul_vec b]
  simp only [map_sum, map_smul, sum_apply, smul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (hg i j)

/-- The squared difference of two metrics in one chart, integrated over a compact set `P` of the
overlap that the transition map takes to where the cut-off `ψ` is one, is at most a constant
times the localised integral in the other chart. -/
theorem exists_setIntegral_sqDiff_le {e e' : OpenPartialHomeomorph M (Space n)}
    (he : e ∈ atlas (Space n) M) (he' : e' ∈ atlas (Space n) M)
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
    {P : Set (Space n)} (hP : IsCompact P) (hPt : P ⊆ e.target)
    (hPs : ∀ y ∈ P, e.symm y ∈ e'.source) {ψ : Space n → ℝ}
    (hone : ∀ y ∈ P, ψ (e' (e.symm y)) = 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g₁ g₂ : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x),
        ContinuousOn (sqDiff (chartMetric g₁.inner e) (chartMetric g₂.inner e)) P →
        Integrable (fun y =>
          ψ y ^ 2 * sqDiff (chartMetric g₁.inner e') (chartMetric g₂.inner e') y) →
        ∫ y in P, sqDiff (chartMetric g₁.inner e) (chartMetric g₂.inner e) y ≤
          C * ∫ y, ψ y ^ 2 * sqDiff (chartMetric g₁.inner e') (chartMetric g₂.inner e') y := by
  set V : Set (Space n) := e.target ∩ e.symm ⁻¹' e'.source with hV
  have hVo : IsOpen V := e.symm.isOpen_inter_preimage e'.open_source
  have hPV : P ⊆ V := fun y hy => ⟨hPt hy, hPs y hy⟩
  set τ : Space n → Space n := e' ∘ e.symm with hτ
  have hτs : ContDiffOn ℝ ∞ τ V := fun y hy =>
    (contDiffAt_transition he he' hy.1 hy.2).contDiffWithinAt
  have hinv : ∀ y ∈ P, (fderiv ℝ τ y).IsInvertible ∧ (fderiv ℝ τ y).det ≠ 0 := fun y hy =>
    isInvertible_transition he he' g (hPt hy) (hPs y hy)
  obtain ⟨C, hC0, hC⟩ := exists_sqDiff_le hP hVo hPV hτs fun y hy => (hinv y hy).1
  obtain ⟨D, hD0, hD⟩ := exists_setIntegral_le_integral (τ := τ) (τ' := fderiv ℝ τ) hP
    (fun y hy => ((hτs.contDiffAt (hVo.mem_nhds (hPV hy))).differentiableAt (by simp)).hasFDerivAt)
    ((hτs.continuousOn_fderiv_of_isOpen hVo (by simp)).mono hPV)
    (fun y hy => (hinv y hy).2) (e'.injOn.comp (e.symm.injOn.mono hPt) hPs)
  refine ⟨D * C, mul_nonneg hD0 hC0, fun g₁ g₂ hc hi => ?_⟩
  refine (hD _ (fun y =>
    C * (ψ y ^ 2 * sqDiff (chartMetric g₁.inner e') (chartMetric g₂.inner e') y)) hc
    (hi.const_mul C) (fun y => mul_nonneg hC0 (mul_nonneg (sq_nonneg _) (sqDiff_nonneg _ _ _)))
    fun y hy => ?_).trans (le_of_eq (by rw [integral_const_mul]; ring))
  have h1 : ψ (τ y) = 1 := hone y hy
  rw [h1, one_pow, one_mul]
  exact hC _ _ _ _ e.target e'.target (isMetricOn_chartMetric g₁ he) (isMetricOn_chartMetric g₂ he)
    (isMetricOn_chartMetric g₁ he') (isMetricOn_chartMetric g₂ he') y hy (hPt hy)
    (e'.map_source (hPs y hy)) (pullsBackNear_chartMetric g₁ he he' (hPt hy) (hPs y hy))
    (pullsBackNear_chartMetric g₂ he he' (hPt hy) (hPs y hy))

omit [IsManifold (𝓡 n) ∞ M] in
/-- Finitely many cut-offs, each living in a preferred chart, one of which is one near any given
point. -/
theorem exists_chart_cutoffs [CompactSpace M] :
    ∃ (f : ∀ x : M, ContDiffBump (chartAt (Space n) x x)) (S : Finset M),
      (∀ x, Metric.closedBall (chartAt (Space n) x x) (f x).rOut ⊆
        (chartAt (Space n) x).target) ∧
      ∀ p : M, ∃ x ∈ S, p ∈ (chartAt (Space n) x).source ∧
        chartAt (Space n) x p ∈ Metric.ball (chartAt (Space n) x x) (f x).rIn := by
  have hbump : ∀ x : M, ∃ f : ContDiffBump (chartAt (Space n) x x),
      Metric.closedBall (chartAt (Space n) x x) f.rOut ⊆ (chartAt (Space n) x).target := fun x => by
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((chartAt (Space n) x).open_target.mem_nhds
        ((chartAt (Space n) x).map_source (mem_chart_source _ x)))
    exact ⟨⟨r / 2, r, by linarith, by linarith⟩, hsub⟩
  choose f hf using hbump
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (chartAt (Space n) x).source ∩
      chartAt (Space n) x ⁻¹' Metric.ball (chartAt (Space n) x x) (f x).rIn)
    (fun x => (chartAt (Space n) x).isOpen_inter_preimage Metric.isOpen_ball)
    fun x _ => mem_iUnion.2 ⟨x, mem_chart_source _ x, Metric.mem_ball_self (f x).rIn_pos⟩
  refine ⟨f, S, hf, fun p => ?_⟩
  obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 (hS (mem_univ p))
  exact ⟨x, hx, hp⟩

/-- The squared difference of two metrics in a chart is continuous. -/
theorem continuousOn_sqDiff {e : OpenPartialHomeomorph M (Space n)} (he : e ∈ atlas (Space n) M)
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)) :
    ContinuousOn (sqDiff (chartMetric g₁.inner e) (chartMetric g₂.inner e)) e.target := by
  have hj : ∀ {m : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}, IsMetricOn m e.target →
      ∀ i, ContinuousOn (metricJet m i) e.target := fun hm i => by
    rcases i with ⟨i, j⟩ | ⟨a, i, j⟩
    · exact (contDiffOn_gram hm i j).continuousOn
    · exact (contDiffOn_pd hm.isOpen (contDiffOn_gram hm i j) a).continuousOn
  have h₁ := isMetricOn_chartMetric g₁ he
  have h₂ := isMetricOn_chartMetric g₂ he
  exact (continuousOn_finsetSum _ fun i _ => ((hj h₁ i).sub (hj h₂ i)).pow 2).add
    (continuousOn_finsetSum _ fun j _ =>
      ((contDiffOn_riem h₁ _ _ _ _).continuousOn.sub (contDiffOn_riem h₂ _ _ _ _).continuousOn).pow 2)

/-- The localised squared difference of two metrics is integrable. -/
theorem integrable_cutoff_sqDiff {e : OpenPartialHomeomorph M (Space n)}
    (he : e ∈ atlas (Space n) M) {ψ : Space n → ℝ} (hψ : Continuous ψ) {K : Set (Space n)}
    (hK : IsCompact K) (hKt : K ⊆ e.target) (hsupp : Function.support ψ ⊆ K)
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)) :
    Integrable fun y => ψ y ^ 2 * sqDiff (chartMetric g₁.inner e) (chartMetric g₂.inner e) y :=
  ((integrableOn_iff_integrable_of_support_subset fun y hy => hsupp fun h0 => hy (by simp [h0])).1
    (((hψ.continuousOn.pow 2).mul
      ((continuousOn_sqDiff he g₁ g₂).mono hKt)).integrableOn_compact hK))

/-- Over a compact set of one chart the squared difference of two metrics is controlled by the
localised integrals of all the cut-offs. -/
theorem exists_setIntegral_le_sum_cutoff {f : ∀ x : M, ContDiffBump (chartAt (Space n) x x)}
    {S : Finset M}
    (hf : ∀ x, Metric.closedBall (chartAt (Space n) x x) (f x).rOut ⊆
      (chartAt (Space n) x).target)
    (hS : ∀ p : M, ∃ x ∈ S, p ∈ (chartAt (Space n) x).source ∧
      chartAt (Space n) x p ∈ Metric.ball (chartAt (Space n) x x) (f x).rIn)
    {e : OpenPartialHomeomorph M (Space n)} (he : e ∈ atlas (Space n) M)
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
    {K : Set (Space n)} (hK : IsCompact K) (hKt : K ⊆ e.target) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g₁ g₂ : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x),
        ∫ y in K, sqDiff (chartMetric g₁.inner e) (chartMetric g₂.inner e) y ≤
          C * ∑ z ∈ S, ∫ y, f z y ^ 2 * sqDiff (chartMetric g₁.inner (chartAt (Space n) z))
            (chartMetric g₂.inner (chartAt (Space n) z)) y := by
  set W : M → Set (Space n) := fun z => e.target ∩ e.symm ⁻¹' ((chartAt (Space n) z).source ∩
    chartAt (Space n) z ⁻¹' Metric.ball (chartAt (Space n) z z) (f z).rIn) with hW
  obtain ⟨P, hPc, hPW, hPK⟩ := hK.finite_compact_cover S W
    (fun z _ => e.symm.isOpen_inter_preimage
      ((chartAt (Space n) z).isOpen_inter_preimage Metric.isOpen_ball)) fun y hy => by
      obtain ⟨z, hz, h1, h2⟩ := hS (e.symm y)
      exact mem_iUnion₂.2 ⟨z, hz, hKt hy, h1, h2⟩
  choose C hC0 hC using fun z => exists_setIntegral_sqDiff_le he (chart_mem_atlas (Space n) z) g
    (hPc z) (fun y hy => (hPW z hy).1) (fun y hy => (hPW z hy).2.1) (ψ := f z)
    fun y hy => (f z).one_of_mem_closedBall (Metric.ball_subset_closedBall (hPW z hy).2.2)
  refine ⟨∑ z ∈ S, C z, Finset.sum_nonneg fun z _ => hC0 z, fun g₁ g₂ => ?_⟩
  have hc := continuousOn_sqDiff he g₁ g₂
  refine (setIntegral_le_sum S P hPc hPK (hc.mono hKt) fun y => sqDiff_nonneg _ _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun z hz => le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun z => ∫ y, f z y ^ 2 * sqDiff
      (chartMetric g₁.inner (chartAt (Space n) z)) (chartMetric g₂.inner (chartAt (Space n) z)) y)
      (fun z _ => integral_nonneg fun y => mul_nonneg (sq_nonneg _) (sqDiff_nonneg _ _ _)) hz)
    (hC0 z))
  exact hC z g₁ g₂ (hc.mono fun y hy => (hPW z hy).1)
    (integrable_cutoff_sqDiff (chart_mem_atlas _ z) (f z).continuous (isCompact_closedBall _ _)
      (hf z) ((f z).support_eq.subset.trans Metric.ball_subset_closedBall) g₁ g₂)

/-- The localised energy of two flows in a chart: continuous in time, with the energy
inequality, and zero only if the metrics agree where the cut-off does not vanish. -/
theorem exists_chart_energy_bound {Φ : CurvIndex n → Fin n → JetState n → ℝ}
    {Ψ : CurvIndex n → GradState n → ℝ} (hev : HasDivergenceEvolution Φ Ψ)
    (hΦ : ∀ x p, ContDiffOn ℝ 1 (Φ x p) (stateDomain n))
    (hΨ : ∀ x, ContDiffOn ℝ 1 (Ψ x) (stateDomain n ×ˢ univ)) {T b : ℝ} (hb : 0 < b) (hbT : b < T)
    {g₁ g₂ : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
    (h₁ : IsRicciFlowOn g₁ (Ico 0 T)) (h₂ : IsRicciFlowOn g₂ (Ico 0 T))
    {e : OpenPartialHomeomorph M (Space n)} (he : e ∈ atlas (Space n) M) {ψ : Space n → ℝ}
    {K : Set (Space n)} (hψ : ContDiff ℝ 1 ψ) (hK : IsCompact K) (hKt : K ⊆ e.target)
    (hsupp : tsupport ψ ⊆ K) :
    let En := fun t => ∫ y, ψ y ^ 2 * sqDiff (chartMetric (g₁ t).inner e)
      (chartMetric (g₂ t).inner e) y
    ContinuousOn En (Icc 0 b) ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Ioo 0 b, ∃ e' : ℝ, HasDerivAt En e' t ∧ e' ≤
        L * ∫ y in K, sqDiff (chartMetric (g₁ t).inner e) (chartMetric (g₂ t).inner e) y) ∧
      ∀ t ∈ Icc 0 b, En t = 0 → ∀ y, ψ y ≠ 0 → ∀ i j,
        gram (chartMetric (g₁ t).inner e) y i j = gram (chartMetric (g₂ t).inner e) y i j := by
  intro En
  have hI : (Ico (0 : ℝ) T).OrdConnected := ordConnected_Ico
  have hI' : (Ico (0 : ℝ) T).Nontrivial :=
    ⟨0, ⟨le_rfl, hb.trans hbT⟩, b, ⟨hb.le, hbT⟩, hb.ne⟩
  have hF₁ := h₁.isFlowOn_chart he
  have hF₂ := h₂.isFlowOn_chart he
  have hM₁ := hF₁.isMetricFamilyOn hI hI'
  have hM₂ := hF₂.isMetricFamilyOn hI hI'
  have hsub : Icc 0 b ×ˢ e.target ⊆ Ico 0 T ×ˢ e.target :=
    prod_mono (fun t ht => ⟨ht.1, ht.2.trans_lt hbT⟩) subset_rfl
  have hu := fun i =>
    (((contDiffOn_metricJet hM₁ i).sub (contDiffOn_metricJet hM₂ i)).continuousOn).mono hsub
  have hs := fun x =>
    (((contDiffOn_curvComp hM₁ x).sub (contDiffOn_curvComp hM₂ x)).continuousOn).mono hsub
  refine ⟨?_, ?_, ?_⟩
  · exact continuousOn_energy
      (u := jetDiff (fun t => chartMetric (g₁ t).inner e) fun t => chartMetric (g₂ t).inner e)
      (s := curvDiff (fun t => chartMetric (g₁ t).inner e) fun t => chartMetric (g₂ t).inner e)
      e.open_target hψ.continuous hK hsupp hKt hu hs
  · obtain ⟨L, hL0, hL⟩ := exists_energy_diff_deriv_le hev hΦ hΨ hF₁ hF₂ hb hbT hK hKt hψ hsupp
    exact ⟨L, hL0, fun t ht => hL t ht⟩
  · intro t ht h0 y hy i j
    exact sub_eq_zero.1 ((eq_zero_of_energy_eq_zero
      (u := jetDiff (fun t => chartMetric (g₁ t).inner e) fun t => chartMetric (g₂ t).inner e)
      (s := curvDiff (fun t => chartMetric (g₁ t).inner e) fun t => chartMetric (g₂ t).inner e)
      e.open_target hψ.continuous hK hsupp hKt hu hs ht h0 hy).1 (.inl (i, j)))

/-- **Two Ricci flows on a closed manifold that start from the same metric agree**, given the
evolution equation of the curvature in divergence form. -/
theorem eq_of_hasDivergenceEvolution [CompactSpace M] {Φ : CurvIndex n → Fin n → JetState n → ℝ}
    {Ψ : CurvIndex n → GradState n → ℝ} (hev : HasDivergenceEvolution Φ Ψ)
    (hΦ : ∀ x p, ContDiffOn ℝ 1 (Φ x p) (stateDomain n))
    (hΨ : ∀ x, ContDiffOn ℝ 1 (Ψ x) (stateDomain n ×ˢ univ)) {T : ℝ}
    {g₁ g₂ : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
    (h₁ : IsRicciFlowOn g₁ (Ico 0 T)) (h₂ : IsRicciFlowOn g₂ (Ico 0 T)) (h0 : g₁ 0 = g₂ 0) :
    ∀ t ∈ Ico 0 T, g₁ t = g₂ t := by
  intro t₀ ht₀
  rcases eq_or_lt_of_le ht₀.1 with rfl | hpos
  · exact h0
  obtain ⟨b, htb, hbT⟩ := exists_between ht₀.2
  have hb : 0 < b := hpos.trans htb
  obtain ⟨f, S, hf, hS⟩ := exists_chart_cutoffs (M := M) (n := n)
  have hb' := fun x : M => exists_chart_energy_bound hev hΦ hΨ hb hbT h₁ h₂
    (chart_mem_atlas (Space n) x) (f x).contDiff (isCompact_closedBall _ _) (hf x)
    (f x).tsupport_eq.subset
  choose hc hL hv using hb'
  choose L hL0 hL using hL
  choose C hC0 hC using fun x : M => exists_setIntegral_le_sum_cutoff hf hS
    (chart_mem_atlas (Space n) x) (g₁ 0) (isCompact_closedBall _ _) (hf x)
  set En : M → ℝ → ℝ := fun x t => ∫ y, f x y ^ 2 * sqDiff
    (chartMetric (g₁ t).inner (chartAt (Space n) x))
    (chartMetric (g₂ t).inner (chartAt (Space n) x)) y with hEn
  have hEn0 : ∀ x t, 0 ≤ En x t := fun x t =>
    integral_nonneg fun y => mul_nonneg (sq_nonneg _) (sqDiff_nonneg _ _ _)
  have hstart : ∑ x ∈ S, En x 0 = 0 :=
    Finset.sum_eq_zero fun x _ => by simp [hEn, h0, sqDiff]
  have hzero := eq_zero_of_deriv_le_mul (f := fun t => ∑ x ∈ S, En x t)
    (L := ∑ x ∈ S, L x * C x) (continuousOn_finsetSum _ fun x _ => hc x)
    (fun t _ => Finset.sum_nonneg fun x _ => hEn0 x t) hstart fun t ht => by
      choose e' he' hle using fun x => hL x t ht
      refine ⟨∑ x ∈ S, e' x, HasDerivAt.fun_sum fun x _ => he' x, ?_⟩
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => (hle x).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC x (g₁ t) (g₂ t)) (hL0 x)
  refine eq_of_forall_gram_eq fun p => ?_
  obtain ⟨x, hx, hp, hball⟩ := hS p
  have ht : t₀ ∈ Icc 0 b := ⟨hpos.le, htb.le⟩
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hEn0 x t₀).1 (hzero t₀ ht) x hx
  refine ⟨_, chart_mem_atlas _ x, hp, hv x t₀ ht hz _ ?_⟩
  rw [(f x).one_of_mem_closedBall (Metric.ball_subset_closedBall hball)]
  exact one_ne_zero

end RicciFlowUniqueness

end Riemannian
