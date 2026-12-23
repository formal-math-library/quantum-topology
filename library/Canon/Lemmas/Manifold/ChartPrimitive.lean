/-
The inequalities of Poincaré in a ball of a chart, in a frame.
-/
import Canon.Lemmas.Analysis.AveragedPoincare
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.Manifold.SobolevEmbedding.ChartDeriv
import Canon.Lemmas.Manifold.SobolevEmbedding.ChartNorm
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The inequalities of Poincaré in a ball of a chart

On a framed three-manifold a one-form is, on a ball of a chart, within a multiple of the `L²` norm
of its curl on the double ball of an exact form, and a function is within a multiple of the `L²`
norm of its differential of a constant.  The constants depend on the ball and the frame only, so
no gauge condition and no elliptic estimate is needed to bound the potentials of a sequence of
curvatures locally.

## Main definitions

* `Manifold.chartPatch`: the ball of a chart.

## Main results

* `Manifold.exists_chartMaps`: smooth maps of the whole spaces inverse to each other on the ball.
* `Manifold.exists_chartPatch_primitive`: one-forms.
* `Manifold.exists_chartPatch_constant`: functions.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Filter MeasureTheory Module

noncomputable section

set_option maxSynthPendingDepth 3

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- The ball of radius `r` about `p` in the preferred chart at `x₀`. -/
def chartPatch (x₀ : M) (p : E) (r : ℝ) : Set M :=
  (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' Metric.ball p r

omit [FiniteDimensional ℝ E] in
/-- A ball of a chart is open. -/
theorem isOpen_chartPatch (x₀ : M) (p : E) (r : ℝ) : IsOpen (chartPatch I x₀ p r) :=
  (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
    Metric.isOpen_ball

omit [FiniteDimensional ℝ E] in
/-- Balls of a chart grow with the radius. -/
theorem chartPatch_mono (x₀ : M) (p : E) {r r' : ℝ} (h : r ≤ r') :
    chartPatch I x₀ p r ⊆ chartPatch I x₀ p r' :=
  fun _ hx => ⟨hx.1, Metric.ball_subset_ball h hx.2⟩

omit [FiniteDimensional ℝ E] in
/-- A ball of a chart lies in the image of the closed ball. -/
theorem chartPatch_subset_image (x₀ : M) (p : E) (r : ℝ) :
    chartPatch I x₀ p r ⊆ (extChartAt I x₀).symm '' Metric.closedBall p r :=
  fun x hx => ⟨extChartAt I x₀ x, Metric.ball_subset_closedBall hx.2,
    (extChartAt I x₀).left_inv hx.1⟩

/-- A closed ball in the image of a chart goes to a compact set. -/
theorem isCompact_image_closedBall (x₀ : M) {p : E} {r : ℝ}
    (h : Metric.closedBall p r ⊆ (extChartAt I x₀).target) :
    IsCompact ((extChartAt I x₀).symm '' Metric.closedBall p r) :=
  (isCompact_closedBall p r).image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono h)

omit [FiniteDimensional ℝ E] in
/-- The norm of a bilinear map bounded on a basis. -/
private theorem norm_bilin_le_of_basis {ι : Type*} [Fintype ι] {L : (ι → ℝ) ≃L[ℝ] E}
    (B : E →L[ℝ] E →L[ℝ] ℝ) {b : ι → E} (hb : ∀ a, L a = ∑ i, a i • b i) {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ i j, |B (b i) (b j)| ≤ m) :
    ‖B‖ ≤ (Fintype.card ι) ^ 2 * ‖(L.symm : E →L[ℝ] ι → ℝ)‖ ^ 2 * m := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w => ?_
  set c := ‖(L.symm : E →L[ℝ] ι → ℝ)‖
  have hc : ∀ (z : E) i, |L.symm z i| ≤ c * ‖z‖ := fun z i =>
    (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm _ i).trans
      ((L.symm : E →L[ℝ] ι → ℝ).le_opNorm z))
  have e : B v w = ∑ i, ∑ j, L.symm v i * (L.symm w j * B (b i) (b j)) := by
    conv_lhs => rw [← L.apply_symm_apply v, ← L.apply_symm_apply w, hb, hb]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [Real.norm_eq_abs, e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ =>
    (Fintype.card ι) * (c * ‖v‖ * (c * ‖w‖ * m))) fun i _ => ?_).trans_eq ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ =>
      c * ‖v‖ * (c * ‖w‖ * m)) fun j _ => ?_).trans_eq (by simp))
    rw [abs_mul, abs_mul]
    exact mul_le_mul (hc v i) (mul_le_mul (hc w j) (h i j) (abs_nonneg _) (by positivity))
      (by positivity) (by positivity)
  · simp
    ring

variable [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- **Smooth maps of the whole spaces** which are inverse to each other on a ball of a chart and
stay in a larger one. -/
theorem exists_chartMaps [T2Space M] (x₀ : M) {p : E} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hR : Metric.closedBall p R ⊆ (extChartAt I x₀).target) :
    ∃ (κ : M → E) (ψ : E → M), ContMDiff I 𝓘(ℝ, E) ∞ κ ∧ ContMDiff 𝓘(ℝ, E) I ∞ ψ ∧
      (∀ x, κ x ∈ Metric.closedBall p R) ∧
      (∀ x ∈ chartPatch I x₀ p r, κ x = extChartAt I x₀ x) ∧
      (∀ y, ψ y ∈ (extChartAt I x₀).symm '' Metric.closedBall p R) ∧
      (∀ y ∈ Metric.closedBall p r, ψ y = (extChartAt I x₀).symm y) ∧
      ∀ x ∈ chartPatch I x₀ p r, ψ (κ x) = x := by
  classical
  let b : ContDiffBump p := ⟨r, R, hr, hrR⟩
  set ret : E → E := fun y => p + b y • (y - p)
  have hret : ContDiff ℝ ∞ ret :=
    contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const))
  have hretR : ∀ y, ret y ∈ Metric.closedBall p R := fun y => by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg b.nonneg]
    by_cases hy : ‖y - p‖ ≤ R
    · exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans hy
    · rw [b.zero_of_le_dist (by rw [dist_eq_norm]; exact (not_le.1 hy).le), zero_mul]
      linarith
  have hretr : ∀ y ∈ Metric.closedBall p r, ret y = y := fun y hy => by
    simp only [ret, b.one_of_mem_closedBall hy, one_smul, add_sub_cancel]
  have hbs : tsupport b ⊆ (extChartAt I x₀).target := by rw [b.tsupport_eq]; exact hR
  obtain ⟨w, hw, -, hws, hwv⟩ := SobolevEmbedding.exists_test_function (I := I) x₀ b.contDiff
    b.hasCompactSupport hbs
  set κ : M → E := fun x =>
    if x ∈ (extChartAt I x₀).source then p + w x • (extChartAt I x₀ x - p) else p with hκd
  have hκe : ∀ x ∈ (extChartAt I x₀).source, κ x = ret (extChartAt I x₀ x) := fun x hx => by
    have h := hwv _ ((extChartAt I x₀).map_source hx)
    rw [(extChartAt I x₀).left_inv hx] at h
    simp only [hκd, if_pos hx, h, ret]
  have hκr : ∀ x ∈ chartPatch I x₀ p r, κ x = extChartAt I x₀ x := fun x hx => by
    rw [hκe x hx.1, hretr _ (Metric.ball_subset_closedBall hx.2)]
  refine ⟨κ, (extChartAt I x₀).symm ∘ ret, fun x => ?_, fun y => ?_, fun x => ?_, hκr,
    fun y => ⟨ret y, hretR y, rfl⟩,
    fun y hy => by rw [Function.comp_apply, hretr y hy],
    fun x hx => by
      rw [Function.comp_apply, hκr x hx, hretr _ (Metric.ball_subset_closedBall hx.2),
        (extChartAt I x₀).left_inv hx.1]⟩
  · by_cases hx : x ∈ (extChartAt I x₀).source
    · have h1 : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun z => p + w z • (extChartAt I x₀ z - p)) x :=
        contMDiffAt_const.add ((hw x).smul ((contMDiffAt_extChartAt' (n := ∞)
          (by rwa [← extChartAt_source I])).sub contMDiffAt_const))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx] with z hz
      exact if_pos hz
    · refine (contMDiffAt_const (c := p)).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hws h)] with z hz
      by_cases hzs : z ∈ (extChartAt I x₀).source
      · simp only [hκd, if_pos hzs, show w z = 0 from hz, zero_smul, add_zero]
      · exact if_neg hzs
  · exact ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds (hR (hretR y)))).comp y
      hret.contMDiff.contMDiffAt
  · by_cases hx : x ∈ (extChartAt I x₀).source
    · rw [hκe x hx]
      exact hretR _
    · simp only [hκd, if_neg hx]
      exact Metric.mem_closedBall_self (hr.trans hrR).le

variable {e : Fin 3 → (x : M) → TangentSpace I x}

/-- A one-form in a frame, read in a chart as a form. -/
theorem exists_chartForm (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {K : Set E}
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x₀).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : M → Fin 3 → ℝ, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ β →
      ∃ P : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ P (extChartAt I x₀).target ∧
        (∀ y ∈ (extChartAt I x₀).target, ∀ i,
          P y (chartVectorField (e i) x₀ y) = β ((extChartAt I x₀).symm y) i) ∧
        (∀ y ∈ K, ∀ i, ‖chartVectorField (E := E) (e i) x₀ y‖ ≤ C) ∧
        ∀ y ∈ K, ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) {m : ℝ}, 0 ≤ m →
          (∀ i j, |B (chartVectorField (e i) x₀ y) (chartVectorField (e j) x₀ y)| ≤ m) →
            ‖B‖ ≤ C * m := by
  classical
  set L : E → (Fin 3 → ℝ) →L[ℝ] E := fun y => ∑ i,
    (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight (chartVectorField (e i) x₀ y)
  have hLs : ContDiffOn ℝ ∞ L (extChartAt I x₀).target :=
    ContDiffOn.sum fun i _ => (ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) E
      (ContinuousLinearMap.proj i)).contDiff.comp_contDiffOn
        (contDiffOn_chartVectorField (contMDiff_totalSpace_of_isLocalFrameOn he i) x₀)
  have hLapp : ∀ y a, L y a = ∑ i, a i • chartVectorField (e i) x₀ y := fun y a => by simp [L]
  have hinv : ∀ y ∈ (extChartAt I x₀).target,
      ∃ Φ : (Fin 3 → ℝ) ≃L[ℝ] E, (Φ : (Fin 3 → ℝ) →L[ℝ] E) = L y := by
    intro y hy
    obtain ⟨B, hB, -⟩ := exists_basis_chartVectorField he x₀ hy
    refine ⟨B.equivFun.symm.toContinuousLinearEquiv, ?_⟩
    ext a
    simp [hLapp, hB, B.equivFun_symm_apply]
  have hIs : ContDiffOn ℝ ∞ (fun y => (L y).inverse) (extChartAt I x₀).target := fun y hy => by
    obtain ⟨Φ, hΦ⟩ := hinv y hy
    exact (hΦ ▸ contDiffAt_map_inverse Φ).comp_contDiffWithinAt y (hLs y hy)
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (hIs.continuousOn.mono hKT)
  obtain ⟨A', hA'⟩ := hK.exists_bound_of_continuousOn (hLs.continuousOn.mono hKT)
  refine ⟨max (max A' 0) (9 * max A 0 ^ 2), (le_max_right A' 0).trans (le_max_left _ _),
    fun β hβ => ⟨fun y => (∑ i, β ((extChartAt I x₀).symm y) i •
      (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)) ∘L (L y).inverse, ?_, fun y hy i => ?_,
    fun y hy i => ?_, fun y hy B m hm h => ?_⟩⟩
  · have hb : ∀ i, ContDiffOn ℝ ∞ (fun y => β ((extChartAt I x₀).symm y) i)
        (extChartAt I x₀).target := fun i =>
      ((contMDiff_pi_space.1 hβ i).comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn
    exact (ContDiffOn.sum fun i _ => (hb i).smul contDiffOn_const).clm_comp hIs
  · obtain ⟨Φ, hΦ⟩ := hinv y hy
    have h1 : L y (Pi.single i 1) = chartVectorField (e i) x₀ y := by
      rw [hLapp, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
    rw [ContinuousLinearMap.comp_apply, ← h1,
      ContinuousLinearMap.IsInvertible.inverse_apply_self ⟨Φ, hΦ⟩]
    simp [Pi.single_apply]
  · have h1 : L y (Pi.single i 1) = chartVectorField (e i) x₀ y := by
      rw [hLapp, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
    rw [← h1]
    refine ((L y).le_opNorm _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one]
    exact ((hA' y hy).trans (le_max_left _ _)).trans (le_max_left _ _)
  · obtain ⟨Φ, hΦ⟩ := hinv y (hKT hy)
    have hb : ∀ a, Φ a = ∑ i, a i • chartVectorField (E := E) (e i) x₀ y := fun a => by
      rw [← hLapp, ← hΦ]
      rfl
    refine (norm_bilin_le_of_basis B hb hm h).trans (mul_le_mul_of_nonneg_right ?_ hm)
    have h2 : ‖(Φ.symm : E →L[ℝ] Fin 3 → ℝ)‖ ≤ max A 0 := by
      rw [← ContinuousLinearMap.inverse_equiv, hΦ]
      exact (hA y hy).trans (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    rw [Fintype.card_fin]
    push_cast
    nlinarith [norm_nonneg (Φ.symm : E →L[ℝ] Fin 3 → ℝ), le_max_right A 0]

/-- The curl of a one-form read in a chart. -/
theorem curl_chartForm [T2Space M] (he : IsLocalFrameOn I E ∞ e univ) {x₀ : M} {p : E}
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR : Metric.closedBall p R ⊆ (extChartAt I x₀).target)
    {β : M → Fin 3 → ℝ} (hβ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ β) {P : E → E →L[ℝ] ℝ}
    (hP : ContDiffOn ℝ ∞ P (extChartAt I x₀).target)
    (hPX : ∀ y ∈ (extChartAt I x₀).target, ∀ i,
      P y (chartVectorField (e i) x₀ y) = β ((extChartAt I x₀).symm y) i) {y : E}
    (hy : y ∈ Metric.ball p r) (i j : Fin 3) :
    AveragedPoincare.curl P y (chartVectorField (e i) x₀ y) (chartVectorField (e j) x₀ y) =
      frameDeriv e i (fun x => β x j) ((extChartAt I x₀).symm y) -
        frameDeriv e j (fun x => β x i) ((extChartAt I x₀).symm y) -
          ∑ k, structureFunction he i j k ((extChartAt I x₀).symm y) *
            β ((extChartAt I x₀).symm y) k := by
  obtain ⟨κ, -, hκ, -, -, hκr, -, -, -⟩ := exists_chartMaps (I := I) x₀ hr hrR hR
  set S := (extChartAt I x₀).symm
  have hyT : y ∈ (extChartAt I x₀).target :=
    hR ((Metric.ball_subset_closedBall hy).trans hrR.le)
  have hT : (extChartAt I x₀).target ∈ 𝓝 y :=
    (isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds hyT
  have hX : ∀ k, DifferentiableAt ℝ (chartVectorField (E := E) (e k) x₀) y := fun k =>
    ((contDiffOn_chartVectorField (contMDiff_totalSpace_of_isLocalFrameOn he k)
      x₀).contDiffAt hT).differentiableAt (by simp)
  have hPd : DifferentiableAt ℝ P y := (hP.contDiffAt hT).differentiableAt (by simp)
  have hball : ∀ z ∈ Metric.ball p r, S z ∈ chartPatch I x₀ p r ∧ κ (S z) = z := fun z hz => by
    have hzT : z ∈ (extChartAt I x₀).target :=
      hR ((Metric.ball_subset_closedBall hz).trans hrR.le)
    have hzr : extChartAt I x₀ (S z) = z := (extChartAt I x₀).right_inv hzT
    have hm : S z ∈ chartPatch I x₀ p r :=
      ⟨(extChartAt I x₀).map_target hzT, by rw [mem_preimage, hzr]; exact hz⟩
    exact ⟨hm, (hκr _ hm).trans hzr⟩
  -- the derivatives of the coordinates along the frame
  have hdk : ∀ k, frameDeriv e k κ ∘ S =ᶠ[𝓝 y] chartVectorField (E := E) (e k) x₀ := fun k => by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    have h := fderiv_comp_extChartAt_symm_chartVectorField (e k) x₀
      (hR ((Metric.ball_subset_closedBall hz).trans hrR.le))
      (h := κ) ((hκ _).mdifferentiableAt (by simp))
    have hid : (κ ∘ S) =ᶠ[𝓝 z] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with z' hz' using (hball z' hz').2
    rw [hid.fderiv_eq, fderiv_id] at h
    exact h.symm
  have hdd : ∀ k l, frameDeriv e k (frameDeriv e l κ) (S y) =
      fderiv ℝ (chartVectorField (E := E) (e l) x₀) y (chartVectorField (e k) x₀ y) := fun k l => by
    rw [← (hdk l).fderiv_eq]
    exact (fderiv_comp_extChartAt_symm_chartVectorField (e k) x₀ hyT
      ((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he l) hκ
        _).mdifferentiableAt (by simp))).symm
  have hbr : fderiv ℝ (chartVectorField (E := E) (e j) x₀) y (chartVectorField (e i) x₀ y) -
      fderiv ℝ (chartVectorField (E := E) (e i) x₀) y (chartVectorField (e j) x₀ y) =
        ∑ k, structureFunction he i j k (S y) • chartVectorField (E := E) (e k) x₀ y := by
    rw [← hdd, ← hdd, frameDeriv_frameDeriv_sub he i j hκ]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (hdk k).eq_of_nhds
  -- the product rule
  have hprod : ∀ k l, frameDeriv e k (fun x => β x l) (S y) =
      fderiv ℝ P y (chartVectorField (e k) x₀ y) (chartVectorField (e l) x₀ y) +
        P y (fderiv ℝ (chartVectorField (E := E) (e l) x₀) y (chartVectorField (e k) x₀ y)) := by
    intro k l
    have h := fderiv_comp_extChartAt_symm_chartVectorField (e k) x₀ hyT
      (h := fun x => β x l) (((contMDiff_pi_space.1 hβ) l _).mdifferentiableAt (by simp))
    have hev : ((fun x => β x l) ∘ S) =ᶠ[𝓝 y] fun z => P z (chartVectorField (e l) x₀ z) := by
      filter_upwards [hT] with z hz using (hPX z hz l).symm
    rw [hev.fderiv_eq, (hPd.hasFDerivAt.clm_apply (hX l).hasFDerivAt).fderiv] at h
    refine h.symm.trans ?_
    simp [add_comm]
  have hP' : P y (∑ k, structureFunction he i j k (S y) • chartVectorField (E := E) (e k) x₀ y) =
      ∑ k, structureFunction he i j k (S y) * β (S y) k := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, hPX y hyT k, smul_eq_mul]
  rw [← hP', ← hbr, map_sub, hprod, hprod]
  simp only [AveragedPoincare.curl, sub_apply, ContinuousLinearMap.flip_apply]
  abel

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]

omit [T2Space M] in
/-- The `L²` norms on a ball of a chart, on the manifold and in the chart. -/
private theorem exists_eLpNorm_chartPatch {F : Type*} [NormedAddCommGroup F]
    [SecondCountableTopology F] (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {p : E} {r : ℝ}
    (hr : Metric.closedBall p r ⊆ (extChartAt I x₀).target) :
    ∃ C : ℝ≥0, ∀ f : M → F, Continuous f →
      eLpNorm (f ∘ (extChartAt I x₀).symm) 2 ((finBasis ℝ E).addHaar.restrict (Metric.ball p r)) ≤
          C * eLpNorm f 2 ((frameVolume e).restrict (chartPatch I x₀ p r)) ∧
      eLpNorm f 2 ((frameVolume e).restrict (chartPatch I x₀ p r)) ≤ C *
        eLpNorm (f ∘ (extChartAt I x₀).symm) 2
          ((finBasis ℝ E).addHaar.restrict (Metric.ball p r)) := by
  have hS := isCompact_image_closedBall (I := I) x₀ hr
  have hsub : (extChartAt I x₀).symm '' Metric.closedBall p r ⊆ (chartAt H x₀).source := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← extChartAt_source I]
    exact (extChartAt I x₀).map_target (hr hy)
  obtain ⟨C, hC⟩ := SobolevEmbedding.exists_eLpNorm_chartExtend (V := F) he x₀ hS hsub
    (p := 2) (by simp)
  refine ⟨C, fun f hf => ?_⟩
  have hB := (isOpen_chartPatch (I := I) x₀ p r).measurableSet
  obtain ⟨-, h1, h2⟩ := hC ((chartPatch I x₀ p r).indicator f)
    (hf.aestronglyMeasurable.indicator hB)
    fun x hx => indicator_of_notMem (fun h => hx (chartPatch_subset_image x₀ p r h)) _
  have he' : SobolevEmbedding.chartExtend I x₀ ((chartPatch I x₀ p r).indicator f) =
      (Metric.ball p r).indicator (f ∘ (extChartAt I x₀).symm) := by
    funext y
    by_cases hy : y ∈ (extChartAt I x₀).target
    · rw [SobolevEmbedding.chartExtend_apply x₀ _ hy]
      have hiff : (extChartAt I x₀).symm y ∈ chartPatch I x₀ p r ↔ y ∈ Metric.ball p r := by
        rw [chartPatch, mem_inter_iff, mem_preimage, (extChartAt I x₀).right_inv hy]
        exact and_iff_right ((extChartAt I x₀).map_target hy)
      by_cases hb : y ∈ Metric.ball p r
      · rw [indicator_of_mem (hiff.2 hb), indicator_of_mem hb, Function.comp_apply]
      · rw [indicator_of_notMem (mt hiff.1 hb), indicator_of_notMem hb]
    · rw [SobolevEmbedding.chartExtend, indicator_of_notMem hy, indicator_of_notMem fun h =>
        hy (hr (Metric.ball_subset_closedBall h))]
  rw [he', eLpNorm_indicator_eq_eLpNorm_restrict hB,
    eLpNorm_indicator_eq_eLpNorm_restrict Metric.isOpen_ball.measurableSet] at h1 h2
  exact ⟨h1, h2⟩

/-- An inequality of squares of norms in `L²`. -/
private theorem eLpNorm_le_of_integral_sq {X F G : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup F] [NormedAddCommGroup G] {f : X → F} {g : X → G} (hf : MemLp f 2 ν)
    (hg : MemLp g 2 ν) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫ x, ‖f x‖ ^ 2 ∂ν ≤ C ^ 2 * ∫ x, ‖g x‖ ^ 2 ∂ν) :
    eLpNorm f 2 ν ≤ ENNReal.ofReal C * eLpNorm g 2 ν := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by simp) (by simp),
    hg.eLpNorm_eq_integral_rpow_norm (by simp) (by simp), ← ENNReal.ofReal_mul hC]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [show ((2 : ℝ)⁻¹) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  calc Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂ν) ≤ Real.sqrt (C ^ 2 * ∫ x, ‖g x‖ ^ 2 ∂ν) := Real.sqrt_le_sqrt h
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]

omit [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] in
/-- A function continuous on a closed ball is square integrable on the ball. -/
private theorem memLp_ball {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F]
    {f : E → F} {p : E} {r : ℝ} (hf : ContinuousOn f (Metric.closedBall p r)) :
    MemLp f 2 ((finBasis ℝ E).addHaar.restrict (Metric.ball p r)) := by
  have : IsFiniteMeasure ((finBasis ℝ E).addHaar.restrict (Metric.ball p r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨C, hC⟩ := (isCompact_closedBall p r).exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.mono Metric.ball_subset_closedBall).aestronglyMeasurable
    Metric.isOpen_ball.measurableSet) C ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono
      fun y hy => hC y (Metric.ball_subset_closedBall hy))

/-- **The inequality of Poincaré for one-forms**: on a ball of a chart a one-form is within a
multiple of its curl on the double ball of an exact form. -/
theorem exists_chartPatch_primitive (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {p : E} {s : ℝ}
    (hs : 0 < s) (hs3 : Metric.closedBall p (3 * s) ⊆ (extChartAt I x₀).target) :
    ∃ C : ℝ≥0, ∀ β : M → Fin 3 → ℝ, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ β →
      ∃ γ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ γ ∧
        eLpNorm (fun x i => β x i - frameDeriv e i γ x) 2
            ((frameVolume e).restrict (chartPatch I x₀ p s)) ≤
          C * eLpNorm (fun x k => frameCurl he (fun i y => β y i) k x) 2
            ((frameVolume e).restrict (chartPatch I x₀ p (2 * s))) := by
  have h2 : Metric.closedBall p (2 * s) ⊆ (extChartAt I x₀).target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hs3
  obtain ⟨C₀, hC₀, hC₀'⟩ := exists_chartForm he x₀ (isCompact_closedBall p (2 * s)) h2
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_chartPatch (F := Fin 3 → ℝ) he x₀ h2
  set μ := (finBasis ℝ E).addHaar
  set S := (extChartAt I x₀).symm
  set D : ℝ := 4 * s * Real.sqrt (2 ^ finrank ℝ E)
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_chartPatch (F := Fin 3 → ℝ) he x₀ (r := s)
    ((Metric.closedBall_subset_closedBall (by linarith)).trans hs3)
  refine ⟨C₂ * (C₀.toNNReal * (D.toNNReal * (C₀.toNNReal * C₁))), fun β hβ => ?_⟩
  obtain ⟨P, hP, hPX, hX, hB⟩ := hC₀' β hβ
  have hbT : Metric.ball p (3 * s) ⊆ (extChartAt I x₀).target :=
    Metric.ball_subset_closedBall.trans hs3
  obtain ⟨γ₀, hγ₀, hγb⟩ := AveragedPoincare.exists_primitive μ Metric.isOpen_ball
    (convex_ball p (3 * s)) Metric.isOpen_ball ⟨p, Metric.mem_ball_self (by positivity)⟩
    Metric.isBounded_ball (convex_ball p (2 * s))
    (Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (by linarith : 2 * s < 3 * s)))
    (R := 4 * s) (by positivity)
    (fun a ha x hx => by
      rw [Metric.mem_ball, dist_eq_norm] at ha hx
      calc ‖x - a‖ = ‖(x - p) - (a - p)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ ‖x - p‖ + ‖a - p‖ := norm_sub_le _ _
        _ ≤ 4 * s := by linarith)
    (hP.mono hbT)
  obtain ⟨κ, -, hκ, -, hκR, hκr, -, -, -⟩ := exists_chartMaps (I := I) x₀ (r := s) hs
    (by linarith : s < 2 * s) h2
  have hκV : ∀ x, κ x ∈ Metric.ball p (3 * s) := fun x =>
    Metric.closedBall_subset_ball (by linarith) (hκR x)
  have hγ : ContMDiff I 𝓘(ℝ) ∞ fun x => γ₀ (κ x) := fun x =>
    (hγ₀.contDiffAt (Metric.isOpen_ball.mem_nhds (hκV x))).comp_contMDiffAt (hκ x)
  refine ⟨fun x => γ₀ (κ x), hγ, ?_⟩
  set f : M → Fin 3 → ℝ := fun x i => β x i - frameDeriv e i (fun y => γ₀ (κ y)) x
  set g : M → Fin 3 → ℝ := fun x k => frameCurl he (fun i y => β y i) k x
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  have hg : Continuous g := continuous_pi fun k => by
    simp only [g, frameCurl]
    exact (((contMDiff_frameDeriv (hei _) (contMDiff_pi_space.1 hβ _)).continuous).sub
      (contMDiff_frameDeriv (hei _) (contMDiff_pi_space.1 hβ _)).continuous).sub
        (continuous_finsetSum _ fun l _ => (contMDiff_structureFunction he _ _ _).continuous.mul
          (contMDiff_pi_space.1 hβ l).continuous)
  have hfc : Continuous f := continuous_pi fun i =>
    (contMDiff_pi_space.1 hβ i).continuous.sub (contMDiff_frameDeriv (hei i) hγ).continuous
  have hgS : ContinuousOn (g ∘ S) (Metric.closedBall p (2 * s)) :=
    hg.comp_continuousOn ((continuousOn_extChartAt_symm x₀).mono h2)
  have hdiff : ContinuousOn (fun y => P y - fderiv ℝ γ₀ y) (Metric.closedBall p (2 * s)) :=
    (hP.continuousOn.mono h2).sub ((hγ₀.continuousOn_fderiv_of_isOpen Metric.isOpen_ball
      (by simp)).mono (Metric.closedBall_subset_ball (by linarith)))
  have hcurl : ContinuousOn (AveragedPoincare.curl P) (Metric.closedBall p (2 * s)) := by
    have hd := (hP.continuousOn_fderiv_of_isOpen
      (isOpen_extChartAt_target_of_boundaryless x₀) (by simp)).mono h2
    exact hd.sub ((ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous.comp_continuousOn hd)
  -- in the chart
  have k1 : eLpNorm (f ∘ S) 2 (μ.restrict (Metric.ball p s)) ≤
      ENNReal.ofReal C₀ *
        eLpNorm (fun y => P y - fderiv ℝ γ₀ y) 2 (μ.restrict (Metric.ball p (2 * s))) := by
    refine le_trans ?_ (mul_le_mul' le_rfl
      (eLpNorm_mono_measure _ (Measure.restrict_mono
        (Metric.ball_subset_ball (by linarith : s ≤ 2 * s)) le_rfl)))
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun y hy => ?_) 2
    have hyT : y ∈ (extChartAt I x₀).target :=
      h2 (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy))
    have hy2 : y ∈ Metric.closedBall p (2 * s) :=
      Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have hd : frameDeriv e i (fun z => γ₀ (κ z)) (S y) =
        fderiv ℝ γ₀ y (chartVectorField (e i) x₀ y) := by
      have h := fderiv_comp_extChartAt_symm_chartVectorField (e i) x₀ hyT
        (h := fun z => γ₀ (κ z)) ((hγ _).mdifferentiableAt (by simp))
      have hev : ((fun z => γ₀ (κ z)) ∘ S) =ᶠ[𝓝 y] γ₀ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
        have hzT : z ∈ (extChartAt I x₀).target :=
          h2 (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz))
        rw [Function.comp_apply, hκr _ ⟨(extChartAt I x₀).map_target hzT,
          by rw [mem_preimage, (extChartAt I x₀).right_inv hzT]; exact hz⟩,
          (extChartAt I x₀).right_inv hzT]
      rw [hev.fderiv_eq] at h
      exact h.symm
    show ‖β (S y) i - frameDeriv e i (fun z => γ₀ (κ z)) (S y)‖ ≤ _
    rw [hd, ← hPX y hyT i, ← sub_apply]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hX y hy2 i)
      (norm_nonneg _))).trans_eq (mul_comm _ _)
  have k2 : eLpNorm (fun y => P y - fderiv ℝ γ₀ y) 2 (μ.restrict (Metric.ball p (2 * s))) ≤
      ENNReal.ofReal D * eLpNorm (AveragedPoincare.curl P) 2
        (μ.restrict (Metric.ball p (2 * s))) := by
    refine eLpNorm_le_of_integral_sq (memLp_ball hdiff) (memLp_ball hcurl) (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hγb
  have k3 : eLpNorm (AveragedPoincare.curl P) 2 (μ.restrict (Metric.ball p (2 * s))) ≤
      ENNReal.ofReal C₀ * eLpNorm (g ∘ S) 2 (μ.restrict (Metric.ball p (2 * s))) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun y hy => ?_) 2
    refine hB y (Metric.ball_subset_closedBall hy) _ (norm_nonneg _) fun i j => ?_
    rw [curl_chartForm he (r := 2 * s) (by positivity) (by linarith : 2 * s < 3 * s) hs3 hβ hP
      hPX hy i j]
    set x := S y
    have hk : ∀ k : Fin 3, |g x k| ≤ ‖g x‖ := fun k =>
      (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (g x) k)
    have hg0 : ∀ k : Fin 3, g x k = frameDeriv e (k + 1) (fun y => β y (k + 2)) x -
        frameDeriv e (k + 2) (fun y => β y (k + 1)) x -
          ∑ l, structureFunction he (k + 1) (k + 2) l x * β x l := fun k => rfl
    show _ ≤ ‖(g ∘ S) y‖
    simp only [Function.comp_apply]
    have hsw : ∀ a b, (frameDeriv e a (fun y => β y b) x - frameDeriv e b (fun y => β y a) x -
        ∑ l, structureFunction he a b l x * β x l) =
        -(frameDeriv e b (fun y => β y a) x - frameDeriv e a (fun y => β y b) x -
        ∑ l, structureFunction he b a l x * β x l) := fun a b => by
      simp only [structureFunction_swap he a b, neg_mul, Finset.sum_neg_distrib]
      ring
    have hkk : ∀ k : Fin 3, |frameDeriv e (k + 1) (fun y => β y (k + 2)) x -
        frameDeriv e (k + 2) (fun y => β y (k + 1)) x -
          ∑ l, structureFunction he (k + 1) (k + 2) l x * β x l| ≤ ‖g x‖ := fun k =>
      hg0 k ▸ hk k
    have hdiag : ∀ a, frameDeriv e a (fun y => β y a) x - frameDeriv e a (fun y => β y a) x -
        ∑ l, structureFunction he a a l x * β x l = 0 := fun a => by
      have := hsw a a
      linarith
    fin_cases i <;> fin_cases j
    · rw [hdiag]; simp
    · exact hkk 2
    · rw [hsw, abs_neg]; exact hkk 1
    · rw [hsw, abs_neg]; exact hkk 2
    · rw [hdiag]; simp
    · exact hkk 0
    · exact hkk 1
    · rw [hsw, abs_neg]; exact hkk 0
    · rw [hdiag]; simp
  -- back to the manifold
  calc eLpNorm f 2 ((frameVolume e).restrict (chartPatch I x₀ p s))
      ≤ _ := (hC₂ f hfc).2
    _ ≤ _ := mul_le_mul' le_rfl (k1.trans (mul_le_mul' le_rfl
          (k2.trans (mul_le_mul' le_rfl (k3.trans (mul_le_mul' le_rfl (hC₁ g hg).1))))))
    _ = _ := by
        simp only [ENNReal.coe_mul, ENNReal.ofReal, mul_assoc]

omit [T2Space M] in
/-- **The inequality of Poincaré for functions**: on a ball of a chart a function is within a
multiple of its differential of a constant. -/
theorem exists_chartPatch_constant (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {p : E} {s : ℝ}
    (hs : 0 < s) (hs3 : Metric.closedBall p (3 * s) ⊆ (extChartAt I x₀).target) :
    ∃ C : ℝ≥0, ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f →
      ∃ c : ℝ, eLpNorm (fun x => f x - c) 2 ((frameVolume e).restrict (chartPatch I x₀ p s)) ≤
        C * eLpNorm (fun x i => frameDeriv e i f x) 2
          ((frameVolume e).restrict (chartPatch I x₀ p s)) := by
  have h1 : Metric.closedBall p s ⊆ (extChartAt I x₀).target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hs3
  obtain ⟨C₀, hC₀, hC₀'⟩ := exists_chartForm he x₀ (isCompact_closedBall p s) h1
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_chartPatch (F := ℝ) he x₀ h1
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_chartPatch (F := Fin 3 → ℝ) he x₀ h1
  set μ := (finBasis ℝ E).addHaar
  set S := (extChartAt I x₀).symm
  set D : ℝ := 2 * s * Real.sqrt (2 ^ finrank ℝ E)
  refine ⟨C₁ * (D.toNNReal * ((C₀ * C₀).toNNReal * C₂)), fun f hf => ?_⟩
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  set g : M → Fin 3 → ℝ := fun x i => frameDeriv e i f x
  have hg : Continuous g := continuous_pi fun i => (contMDiff_frameDeriv (hei i) hf).continuous
  have hfS : ContDiffOn ℝ ∞ (f ∘ S) (extChartAt I x₀).target :=
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn
  obtain ⟨c, hc⟩ := AveragedPoincare.exists_constant μ
    (isOpen_extChartAt_target_of_boundaryless x₀) Metric.isOpen_ball
    ⟨p, Metric.mem_ball_self hs⟩ Metric.isBounded_ball (convex_ball p s)
    (Metric.closure_ball_subset_closedBall.trans h1) (R := 2 * s)
    (fun a ha x hx => by
      rw [Metric.mem_ball, dist_eq_norm] at ha hx
      calc ‖x - a‖ = ‖(x - p) - (a - p)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ ‖x - p‖ + ‖a - p‖ := norm_sub_le _ _
        _ ≤ 2 * s := by linarith)
    (hfS.of_le (by simp))
  have hd : ContinuousOn (fderiv ℝ (f ∘ S)) (Metric.closedBall p s) :=
    (hfS.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target_of_boundaryless x₀)
      (by simp)).mono h1
  have k2 : eLpNorm (fun y => f (S y) - c) 2 (μ.restrict (Metric.ball p s)) ≤
      ENNReal.ofReal D * eLpNorm (fderiv ℝ (f ∘ S)) 2 (μ.restrict (Metric.ball p s)) := by
    refine eLpNorm_le_of_integral_sq
      (memLp_ball (((hfS.continuousOn.mono h1)).sub continuousOn_const)) (memLp_ball hd)
      (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hc
  have k3 : eLpNorm (fderiv ℝ (f ∘ S)) 2 (μ.restrict (Metric.ball p s)) ≤
      ENNReal.ofReal (C₀ * C₀) * eLpNorm (g ∘ S) 2 (μ.restrict (Metric.ball p s)) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun y hy => ?_) 2
    obtain ⟨P, -, hPX, hX, hB⟩ := hC₀' (fun x _ => (1 : ℝ)) contMDiff_const
    have hyT := h1 (Metric.ball_subset_closedBall hy)
    set d := fderiv ℝ (f ∘ S) y
    -- as a bilinear map, against the first coordinate form
    have hb := hB y (Metric.ball_subset_closedBall hy) (d.smulRight (P y))
      (norm_nonneg ((g ∘ S) y)) fun i j => by
        rw [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, hPX y hyT j, mul_one]
        rw [fderiv_comp_extChartAt_symm_chartVectorField (e i) x₀ hyT
          ((hf _).mdifferentiableAt (by simp))]
        exact (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm ((g ∘ S) y) i)
    rw [ContinuousLinearMap.norm_smulRight_apply] at hb
    have hP1 : 1 ≤ ‖P y‖ * C₀ := by
      have h := (P y).le_opNorm (chartVectorField (e 0) x₀ y)
      rw [hPX y hyT 0, norm_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hX y (Metric.ball_subset_closedBall hy) 0)
        (norm_nonneg _))
    by_cases hC : C₀ = 0
    · rw [hC, mul_zero] at hP1
      linarith
    · calc ‖d‖ ≤ ‖d‖ * (‖P y‖ * C₀) := le_mul_of_one_le_right (norm_nonneg _) hP1
        _ = ‖d‖ * ‖P y‖ * C₀ := (mul_assoc _ _ _).symm
        _ ≤ C₀ * ‖(g ∘ S) y‖ * C₀ := mul_le_mul_of_nonneg_right hb hC₀
        _ ≤ _ := le_of_eq (by ring)
  refine ⟨c, ?_⟩
  calc eLpNorm (fun x => f x - c) 2 ((frameVolume e).restrict (chartPatch I x₀ p s))
      ≤ _ := (hC₁ _ (hf.continuous.sub continuous_const)).2
    _ ≤ _ := mul_le_mul' le_rfl (k2.trans (mul_le_mul' le_rfl (k3.trans (mul_le_mul' le_rfl
        (hC₂ g hg).1))))
    _ = _ := by
        simp only [ENNReal.coe_mul, ENNReal.ofReal, mul_assoc]

end Manifold
