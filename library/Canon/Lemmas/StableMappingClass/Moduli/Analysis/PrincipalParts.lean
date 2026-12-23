/-
Meromorphic functions with prescribed principal parts on a compact Riemann surface.
-/
import Canon.Geometry.Manifold.RiemannSurface.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Dbar
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Residue
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Principal parts

A finite family of principal parts on a compact surface is that of a meromorphic function exactly
when its sum of circle integrals against every holomorphic form vanishes: cutting the parts off
gives a form of type `(0, 1)` which is `∂̄` of a function by `exists_dbar_eq_iff`.

## Main results

* `exists_principalParts_iff`.
-/

namespace StableMappingClass.Moduli

open Complex MeasureTheory Set Filter Metric RiemannSurface
open scoped Topology ContDiff ComplexConjugate Manifold

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- A function holomorphic near a point is analytic in every chart of the atlas. -/
theorem analyticAt_comp_symm {f : X → ℂ} (e : atlas ℂ X) {z : ℂ} (hz : z ∈ e.1.target)
    (hf : ∀ᶠ x in 𝓝 (e.1.symm z), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    AnalyticAt ℂ (f ∘ e.1.symm) z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [(e.1.continuousAt_symm hz).eventually hf, e.1.open_target.mem_nhds hz]
    with w hw hwt
  exact mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ)) w hw
    (((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas e.2)).mdifferentiableOn
      (n := ω) (by simp) w hwt).mdifferentiableAt (e.1.open_target.mem_nhds hwt)))

/-- A function analytic in the chart at a point is holomorphic at the point. -/
theorem mdifferentiableAt_of_comp_symm {f : X → ℂ} {x : X}
    (hf : DifferentiableAt ℂ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := by
  refine ((mdifferentiableAt_iff_differentiableAt.2 hf).comp x
    ((contMDiffAt_of_mem_maximalAtlas (n := ω) (IsManifold.chart_mem_maximalAtlas x)
      (mem_chart_source ℂ x)).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
  simp [(chartAt ℂ x).left_inv hy]

/-- A cut-off function times a function holomorphic next to its centre, in the plane. -/
private theorem cutoff_mul {χ p : ℂ → ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hχ : ContDiff ℝ ∞ χ)
    (hχ1 : ∀ z ∈ ball c ρ, χ z = 1)
    (hp : ∀ z ∈ tsupport χ, z ≠ c → AnalyticAt ℂ p z) :
    ContDiff ℝ ∞ (fun z => wirtingerBar χ z * p z) ∧
      ∀ z, z ≠ c → DifferentiableAt ℝ (fun v => χ v * p v) z ∧
        wirtingerBar (fun v => χ v * p v) z = wirtingerBar χ z * p z := by
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, fun z hz => ?_⟩
  · by_cases hz : z ∈ tsupport χ ∧ z ≠ c
    · exact ((contDiff_wirtinger hχ).2.contDiffAt).mul
        (((hp z hz.1 hz.2).contDiffAt (n := ∞)).restrict_scalars ℝ)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      by_cases hzc : z = c
      · filter_upwards [isOpen_ball.mem_nhds (hzc ▸ mem_ball_self hρ : z ∈ ball c ρ)] with y hy
        have h : χ =ᶠ[𝓝 y] fun _ => 1 := by
          filter_upwards [isOpen_ball.mem_nhds hy] with v hv
          exact hχ1 v hv
        simp [(wirtinger_congr h).2,
          (wirtinger_of_differentiableAt (differentiableAt_const (1 : ℂ))).2]
      · filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hz ⟨h, hzc⟩] with y hy
        simp [(wirtinger_of_notMem_tsupport hy).2]
  · by_cases h : z ∈ tsupport χ
    · have hpz := (hp z h hz).differentiableAt
      have hχz : DifferentiableAt ℝ χ z := hχ.differentiable (by simp) z
      refine ⟨hχz.mul (hpz.restrictScalars ℝ), ?_⟩
      rw [(wirtinger_mul hχz (hpz.restrictScalars ℝ)).2, (wirtinger_of_differentiableAt hpz).2,
        mul_zero, add_zero]
    · have hev : (fun v => χ v * p v) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with v hv
        simp [hv]
      refine ⟨(differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq hev, ?_⟩
      simp [(wirtinger_congr hev).2, (wirtinger_of_notMem_tsupport h).2,
        (wirtinger_of_differentiableAt (differentiableAt_const (0 : ℂ))).2]

variable [CompactSpace X]

/-- The form of a test function pairs with a holomorphic form by their integral in the chart. -/
theorem formPairing_chartForm (e : atlas ℂ X) {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ e.1.target) {θ : atlas ℂ X → ℂ → ℂ}
    (hθ : θ ∈ holomorphicOneForms X) :
    formPairing (chartForm e φ) θ = ∫ z, φ z * θ e z := by
  rw [formPairing, integralForm_eq_setIntegral
    (isDensity_zeroOne_mul (chartForm_mem e hφ hc hsub) hθ) e
    (hc.isCompact.image_of_continuousOn (e.1.continuousOn_symm.mono hsub))
    (by rintro _ ⟨y, hy, rfl⟩; exact e.1.map_target (hsub hy))
    fun e' z _ hz => by simp [chartForm_eq_zero_of_notMem e e' hz]]
  simp only [chartForm_self e hsub]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
    simp [image_eq_zero_of_notMem_tsupport fun h => hz (hsub h)]

omit [CompactSpace X] in
/-- A circle integral does not see a holomorphic summand. -/
private theorem eventually_circleIntegral_congr {g p h k : ℂ → ℂ} {c : ℂ} (hh : AnalyticAt ℂ h c)
    (hk : AnalyticAt ℂ k c) (hp : _root_.MeromorphicAt p c) (hg : g =ᶠ[𝓝[≠] c] fun w => p w + h w) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (∮ z in C(c, r), g z * k z) = ∮ z in C(c, r), p z * k z := by
  obtain ⟨s, hs, hev⟩ : ∃ s > (0 : ℝ), ∀ z ∈ closedBall c s, AnalyticAt ℂ h z ∧
      AnalyticAt ℂ k z ∧ (z ≠ c → AnalyticAt ℂ p z ∧ g z = p z + h z) := by
    obtain ⟨s, hs, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (hh.eventually_analyticAt.and (hk.eventually_analyticAt.and
        (eventually_nhdsWithin_iff.1 (hp.eventually_analyticAt.and hg))))
    exact ⟨s, hs, fun z hz => ⟨(h1 hz).1, (h1 hz).2.1, (h1 hz).2.2⟩⟩
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)]
    with r (hr : 0 < r) (hrs : r < s)
  have hne : ∀ z ∈ sphere c r, z ≠ c := fun z hz h => by
    rw [h, mem_sphere, dist_self] at hz; linarith
  have hsub : sphere c r ⊆ closedBall c s :=
    sphere_subset_closedBall.trans (closedBall_subset_closedBall hrs.le)
  have h0 : (∮ z in C(c, r), h z * k z) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
      (fun z hz => ((hev z (closedBall_subset_closedBall hrs.le hz)).1.continuousAt.mul
        (hev z (closedBall_subset_closedBall hrs.le hz)).2.1.continuousAt).continuousWithinAt)
      fun z hz => ((hev z (closedBall_subset_closedBall hrs.le (ball_subset_closedBall hz.1))
        ).1.differentiableAt.mul
        (hev z (closedBall_subset_closedBall hrs.le (ball_subset_closedBall hz.1))
        ).2.1.differentiableAt)
  have hpi : CircleIntegrable (fun z => p z * k z) c r :=
    ContinuousOn.circleIntegrable hr.le fun z hz => (((hev z (hsub hz)).2.2 (hne z hz)
      ).1.continuousAt.mul (hev z (hsub hz)).2.1.continuousAt).continuousWithinAt
  have hhi : CircleIntegrable (fun z => h z * k z) c r :=
    ContinuousOn.circleIntegrable hr.le fun z hz => ((hev z (hsub hz)).1.continuousAt.mul
      (hev z (hsub hz)).2.1.continuousAt).continuousWithinAt
  rw [circleIntegral.integral_congr hr.le (g := fun z => p z * k z + h z * k z) fun z hz => by
      simp only [((hev z (hsub hz)).2.2 (hne z hz)).2, add_mul],
    circleIntegral.integral_add hpi hhi, h0, add_zero]

/-- **Principal parts.** Principal parts at finitely many points of a compact surface are those of
a meromorphic function, holomorphic elsewhere, exactly when the sum of their small circle
integrals against each holomorphic form vanishes. -/
theorem exists_principalParts_iff {ι : Type*} [Fintype ι] {P : ι → X} (hP : Function.Injective P)
    {p : ι → ℂ → ℂ} (hp : ∀ i, _root_.MeromorphicAt (p i) (chartAt ℂ (P i) (P i))) :
    (∃ f : X → ℂ, RiemannSurface.MeromorphicOn f univ ∧
      (∀ x ∉ range P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) ∧
      ∀ i, ∃ h, AnalyticAt ℂ h (chartAt ℂ (P i) (P i)) ∧
        f ∘ (chartAt ℂ (P i)).symm =ᶠ[𝓝[≠] chartAt ℂ (P i) (P i)] fun w => p i w + h w) ↔
    ∀ θ ∈ holomorphicOneForms X, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∑ i, (∮ w in C(chartAt ℂ (P i) (P i), r),
        p i w * θ ⟨chartAt ℂ (P i), chart_mem_atlas ℂ (P i)⟩ w) = 0 := by
  classical
  set e : ι → atlas ℂ X := fun i => ⟨chartAt ℂ (P i), chart_mem_atlas ℂ (P i)⟩ with he
  set z : ι → ℂ := fun i => chartAt ℂ (P i) (P i) with hz
  have hzt : ∀ i, z i ∈ (e i).1.target := fun i => mem_chart_target ℂ (P i)
  constructor
  · rintro ⟨f, -, hfd, hfp⟩ θ hθ
    choose h hha hfe using hfp
    set Q : Finset X := Finset.univ.image P with hQ
    have hoff : ∀ x ∉ Q, ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y := fun x hx => by
      filter_upwards [(Q.finite_toSet.isClosed.isOpen_compl).mem_nhds (Finset.mem_coe.not.2 hx)]
        with y hy
      exact hfd y fun ⟨i, hi⟩ => hy (by simp [Q, ← hi])
    have hres := sum_circleIntegral_eq_zero Q (θ := fun e w => f (e.1.symm w) * θ e w)
      (fun e' w hw hwQ => (analyticAt_comp_symm e' hw (hoff _ hwQ)).mul
        ((hθ e' e').1.analyticAt (e'.1.open_target.mem_nhds hw)))
      fun e' e'' w hw _ => by
        simp only [symm_transition e' e'' hw, (hθ e' e'').2.2 w hw, mul_assoc]
    have hloc : ∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        (∮ w in C(z i, r), f ((e i).1.symm w) * θ (e i) w) =
          ∮ w in C(z i, r), p i w * θ (e i) w := fun i =>
      eventually_circleIntegral_congr (hha i)
        ((hθ (e i) (e i)).1.analyticAt ((e i).1.open_target.mem_nhds (hzt i))) (hp i) (hfe i)
    filter_upwards [hres, eventually_all.2 hloc] with r hr hr'
    rw [Finset.sum_image fun i _ j _ hij => hP hij] at hr
    rw [← hr]
    exact Finset.sum_congr rfl fun i _ => (hr' i).symm
  intro hperp
  obtain ⟨U, hU, hdisj⟩ := (Set.finite_range P).t2_separation
  have hδ : ∀ i, ∃ δ > 0, ∀ w ∈ closedBall (z i) δ,
      w ∈ (e i).1.target ∧ (e i).1.symm w ∈ U (P i) ∧
        (w ≠ z i → AnalyticAt ℂ (p i) w) := fun i => by
    refine Metric.nhds_basis_closedBall.mem_iff.1 (Eventually.and
      ((e i).1.open_target.mem_nhds (hzt i)) (Eventually.and ?_
        (eventually_nhdsWithin_iff.1 (hp i).eventually_analyticAt)))
    refine ((e i).1.continuousAt_symm (hzt i)).preimage_mem_nhds ?_
    rw [show (e i).1.symm (z i) = P i from (chartAt ℂ (P i)).left_inv (mem_chart_source ℂ (P i))]
    exact (hU (P i)).2.mem_nhds (hU (P i)).1
  choose δ hδ hsub using hδ
  let β : ∀ i, ContDiffBump (z i) := fun i =>
    ⟨δ i / 2, 3 * δ i / 4, by have := hδ i; linarith, by have := hδ i; linarith⟩
  set χ : ι → ℂ → ℂ := fun i w => (β i w : ℂ) with hχ
  have hχd : ∀ i, ContDiff ℝ ∞ (χ i) := fun i => ofRealCLM.contDiff.comp (β i).contDiff
  have hχs : ∀ i, tsupport (χ i) ⊆ closedBall (z i) (3 * δ i / 4) := fun i => by
    refine closure_minimal (fun w hw => ?_) isClosed_closedBall
    rw [← (β i).tsupport_eq]
    exact subset_tsupport _ fun h => hw (by simp [χ, h])
  have hχδ : ∀ i, tsupport (χ i) ⊆ closedBall (z i) (δ i) := fun i =>
    (hχs i).trans (closedBall_subset_closedBall (by linarith [hδ i]))
  have hχ1 : ∀ i, ∀ w ∈ ball (z i) (δ i / 2), χ i w = 1 := fun i w hw => by
    simp [χ, (β i).one_of_mem_closedBall (ball_subset_closedBall hw)]
  set φ : ι → ℂ → ℂ := fun i w => wirtingerBar (χ i) w * p i w with hφ
  have hcut := fun i => cutoff_mul (half_pos (hδ i)) (hχd i) (hχ1 i)
    fun w hw hne => (hsub i w (hχδ i hw)).2.2 hne
  have hφs : ∀ i, tsupport (φ i) ⊆ tsupport (χ i) := fun i => closure_minimal
    (fun w hw => by_contra fun h => hw (by simp [φ, (wirtinger_of_notMem_tsupport h).2]))
    (isClosed_tsupport _)
  have hφc : ∀ i, HasCompactSupport (φ i) := fun i =>
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) ((hφs i).trans (hχδ i))
  have hχt : ∀ i, tsupport (χ i) ⊆ (e i).1.target := fun i w hw => (hsub i w (hχδ i hw)).1
  have hφt : ∀ i, tsupport (φ i) ⊆ (e i).1.target := fun i => (hφs i).trans (hχt i)
  have hmem : ∀ i, chartForm (e i) (φ i) ∈ zeroOneForms X := fun i =>
    chartForm_mem (e i) (hcut i).1 (hφc i) (hφt i)
  -- the cut-off parts form a form which is `∂̄` of a function
  obtain ⟨u, hu, hdu⟩ := (exists_dbar_eq_iff (sum_mem (t := Finset.univ) fun i _ => hmem i)).2
    fun θ hθ => by
      obtain ⟨r, hr, hrpos, hrδ⟩ : ∃ r, (∑ i, (∮ w in C(z i, r), p i w * θ (e i) w) = 0) ∧
          0 < r ∧ ∀ i, r < δ i / 2 :=
        ((hperp θ hθ).and ((eventually_mem_nhdsWithin).and (eventually_all.2 fun i =>
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos (hδ i)))))).exists
      have hpair : ∀ i, 2 * I * formPairing (chartForm (e i) (φ i)) θ =
          -∮ w in C(z i, r), p i w * θ (e i) w := fun i => by
        rw [formPairing_chartForm (e i) (hcut i).1 (hφc i) (hφt i) hθ]
        simp only [mul_assoc]
        refine mul_assoc 2 I _ ▸ integral_wirtingerBar_mul_of_punctured (R := δ i) hrpos
          ((hχd i).of_le (by simp)) ((hχs i).trans (closedBall_subset_ball (by linarith [hδ i])))
          (fun w hw => ?_) fun w hw => ?_
        · filter_upwards [isOpen_ball.mem_nhds
            (mem_ball.2 ((mem_closedBall.1 hw).trans_lt (hrδ i)))] with v hv
          exact hχ1 i v hv
        · have hw' := hsub i w (ball_subset_closedBall hw.1)
          exact ((hw'.2.2 hw.2).differentiableAt.mul ((hθ (e i) (e i)).1.differentiableAt
            ((e i).1.open_target.mem_nhds hw'.1))).differentiableWithinAt
      have hsum : formPairing (∑ i, chartForm (e i) (φ i)) θ =
          ∑ i, formPairing (chartForm (e i) (φ i)) θ := by
        simp only [formPairing, Finset.sum_apply, Finset.sum_mul]
        exact integralForm_sum _ fun i _ => isDensity_zeroOne_mul (hmem i) hθ
      have h2 : 2 * I * formPairing (∑ i, chartForm (e i) (φ i)) θ = 0 := by
        rw [hsum, Finset.mul_sum]
        simp only [hpair, Finset.sum_neg_distrib, hr, neg_zero]
      exact (mul_eq_zero.1 h2).resolve_left (by simp)
  -- the function
  set q : ι → X → ℂ := fun i => (e i).1.source.indicator fun x => χ i ((e i).1 x) * p i ((e i).1 x)
    with hq
  set K : ι → Set X := fun i => (e i).1.symm '' tsupport (χ i) with hK
  have hKc : ∀ i, IsClosed (K i) := fun i =>
    (((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hχδ i)
      ).image_of_continuousOn ((e i).1.continuousOn_symm.mono (hχt i))).isClosed
  have hKs : ∀ i, K i ⊆ (e i).1.source := fun i => by
    rintro _ ⟨w, hw, rfl⟩
    exact (e i).1.map_target (hχt i hw)
  have hKU : ∀ i, K i ⊆ U (P i) := fun i => by
    rintro _ ⟨w, hw, rfl⟩
    exact (hsub i w (hχδ i hw)).2.1
  have hq0 : ∀ i, ∀ x ∉ K i, q i x = 0 := fun i x hx => by
    refine indicator_apply_eq_zero.2 fun hxs => ?_
    rw [image_eq_zero_of_notMem_tsupport (f := χ i) fun h => hx ⟨_, h, (e i).1.left_inv hxs⟩,
      zero_mul]
  -- the derivatives of the pieces
  have hpiece : ∀ i (e' : atlas ℂ X), ∀ w ∈ e'.1.target, e'.1.symm w ≠ P i →
      DifferentiableAt ℝ (q i ∘ e'.1.symm) w ∧
        wirtingerBar (q i ∘ e'.1.symm) w = chartForm (e i) (φ i) e' w := by
    intro i e' w hw hne
    by_cases hs : e'.1.symm w ∈ (e i).1.source
    · set v := e'.1.symm.trans (e i).1 with hv
      have hwv : w ∈ v.source := ⟨hw, hs⟩
      have hvz : v w ≠ z i := fun h => hne ((e i).1.injOn hs (mem_chart_source ℂ (P i)) h)
      have hev : q i ∘ e'.1.symm =ᶠ[𝓝 w] (fun y => χ i y * p i y) ∘ v := by
        filter_upwards [v.open_source.mem_nhds hwv] with y hy
        simp only [Function.comp_apply, q, indicator_of_mem (show e'.1.symm y ∈ (e i).1.source from
          hy.2)]
        rfl
      have hvd := differentiableAt_transition (e i) e' hwv
      obtain ⟨h1, h2⟩ := (hcut i).2 _ hvz
      refine ⟨(h1.comp w (hvd.restrictScalars ℝ)).congr_of_eventuallyEq hev, ?_⟩
      rw [(wirtinger_congr hev).2, (wirtinger_comp_holomorphic h1 hvd).2, h2, chartForm,
        indicator_of_mem hwv]
    · have hev : q i ∘ e'.1.symm =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [(e'.1.continuousAt_symm hw).preimage_mem_nhds
          ((hKc i).isOpen_compl.mem_nhds fun h => hs (hKs i h))] with y hy
        exact hq0 i _ hy
      refine ⟨(differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq hev, ?_⟩
      rw [(wirtinger_congr hev).2, (wirtinger_of_differentiableAt (differentiableAt_const _)).2,
        chartForm, indicator_of_notMem fun h => hs h.2]
  set f : X → ℂ := fun x => (∑ i, q i x) + (-1) * u x with hf
  have hfd : ∀ (e' : atlas ℂ X), ∀ w ∈ e'.1.target, e'.1.symm w ∉ range P →
      DifferentiableAt ℂ (f ∘ e'.1.symm) w := by
    intro e' w hw hwP
    have hne : ∀ i, e'.1.symm w ≠ P i := fun i h => hwP ⟨i, h.symm⟩
    have hS : ∀ s : Finset ι, DifferentiableAt ℝ (fun y => ∑ i ∈ s, q i (e'.1.symm y)) w ∧
        wirtingerBar (fun y => ∑ i ∈ s, q i (e'.1.symm y)) w =
          ∑ i ∈ s, chartForm (e i) (φ i) e' w := fun s => by
      induction s using Finset.induction_on with
      | empty =>
        simp [(wirtinger_of_differentiableAt (differentiableAt_const (0 : ℂ))).2]
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        obtain ⟨h1, h2⟩ := hpiece a e' w hw (hne a)
        refine ⟨h1.add ih.1, ?_⟩
        rw [← h2, ← ih.2]
        exact (wirtinger_add h1 ih.1).2
    obtain ⟨h1, h2⟩ := hS Finset.univ
    have h3 : DifferentiableAt ℝ (fun y => (-1) * u (e'.1.symm y)) w :=
      (hu.differentiableAt e' hw).const_mul (-1)
    have hd : DifferentiableAt ℝ (f ∘ e'.1.symm) w := h1.add h3
    refine differentiableAt_of_wirtingerBar_eq_zero hd ?_
    have hue := congrFun (congrFun hdu e') w
    simp only [dbar, indicator_of_mem hw, Finset.sum_apply] at hue
    rw [show f ∘ e'.1.symm = fun y => (∑ i, q i (e'.1.symm y)) + (-1) * u (e'.1.symm y) from rfl,
      (wirtinger_add h1 h3).2, h2, (wirtinger_const_mul (f := fun y => u (e'.1.symm y)) (-1)
        (hu.differentiableAt e' hw)).2]
    rw [show wirtingerBar (fun y => u (e'.1.symm y)) w = _ from hue]
    ring
  have hopen : IsOpen (range P)ᶜ := (Set.finite_range P).isClosed.isOpen_compl
  have hana : ∀ (x : X), x ∉ range P → AnalyticAt ℂ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
    intro x hx
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x),
      ((chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)).preimage_mem_nhds
        (hopen.mem_nhds (by rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]))] with w hw hw'
    exact hfd ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ w hw hw'
  -- at the points
  have hat : ∀ i, ∃ h, AnalyticAt ℂ h (z i) ∧
      f ∘ (e i).1.symm =ᶠ[𝓝[≠] z i] fun w => p i w + h w := by
    intro i
    set B := ball (z i) (δ i / 2)
    have hBt : B ⊆ (e i).1.target := fun w hw =>
      (hsub i w (closedBall_subset_closedBall (half_le_self (hδ i).le)
        (ball_subset_closedBall hw))).1
    have hBU : ∀ w ∈ B, (e i).1.symm w ∈ U (P i) := fun w hw =>
      (hsub i w (closedBall_subset_closedBall (half_le_self (hδ i).le)
        (ball_subset_closedBall hw))).2.1
    have hother : ∀ k, k ≠ i → ∀ w ∈ B, (e i).1.symm w ∉ K k := fun k hk w hw h =>
      (hdisj (mem_range_self k) (mem_range_self i) (fun h' => hk (hP h'))).le_bot
        ⟨hKU k h, hBU w hw⟩
    refine ⟨fun w => (-1) * u ((e i).1.symm w), ?_, ?_⟩
    · rw [Complex.analyticAt_iff_eventually_differentiableAt]
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos (hδ i)) : z i ∈ B)] with w hw
      have hd := hu.differentiableAt (e i) (hBt hw)
      refine (differentiableAt_of_wirtingerBar_eq_zero hd ?_).const_mul (-1)
      have hue := congrFun (congrFun hdu (e i)) w
      simp only [dbar, indicator_of_mem (hBt hw), Finset.sum_apply] at hue
      rw [hue]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = i
      · subst hk
        have h1 : χ k =ᶠ[𝓝 w] fun _ => 1 := by
          filter_upwards [isOpen_ball.mem_nhds hw] with v hv
          exact hχ1 k v hv
        rw [chartForm_self (e k) (hφt k)]
        simp [φ, (wirtinger_congr h1).2,
          (wirtinger_of_differentiableAt (differentiableAt_const (1 : ℂ))).2]
      · exact chartForm_eq_zero_of_notMem (e k) (e i) fun h =>
          hother k hk w hw (image_mono (hφs k) h)
    · filter_upwards [nhdsWithin_le_nhds
        (isOpen_ball.mem_nhds (mem_ball_self (half_pos (hδ i)) : z i ∈ B))] with w hw
      simp only [Function.comp_apply, f]
      rw [Finset.sum_eq_single i (fun k _ hk => hq0 k _ (hother k hk w hw))
        (fun h => absurd (Finset.mem_univ i) h)]
      simp [q, indicator_of_mem ((e i).1.map_target (hBt hw)), (e i).1.right_inv (hBt hw),
        hχ1 i w hw]
  refine ⟨f, fun x _ => ?_, fun x hx => mdifferentiableAt_of_comp_symm (hana x hx).differentiableAt,
    hat⟩
  by_cases hx : x ∈ range P
  · obtain ⟨i, rfl⟩ := hx
    obtain ⟨h, hh, hev⟩ := hat i
    exact ((hp i).add hh.meromorphicAt).congr hev.symm
  · exact (hana x hx).meromorphicAt

end

end StableMappingClass.Moduli
