/-
The residue theorem on a compact Riemann surface.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Forms

/-!
# The residue theorem

A form on a compact Riemann surface which is holomorphic off finitely many points has small circle
integrals round them of sum zero: Stokes for a cut-off function vanishing next to the points.

## Main results

* `StableMappingClass.Moduli.sum_circleIntegral_eq_zero`.
-/

open Complex MeasureTheory Set Filter Metric
open scoped Topology ContDiff Manifold ComplexConjugate

noncomputable section

namespace StableMappingClass.Moduli

open RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

/-- The integral is additive in finite sums. -/
theorem integralForm_sum {ι : Type*} (s : Finset ι) {D : ι → atlas ℂ X → ℂ → ℂ}
    (hD : ∀ i ∈ s, IsDensity (D i)) :
    integralForm (fun e z => ∑ i ∈ s, D i e z) = ∑ i ∈ s, integralForm (D i) := by
  obtain ⟨C, hC⟩ : ∃ C : Cutoffs X, ∀ D, integralForm D = C.integral D := ⟨_, fun _ => rfl⟩
  simp only [hC, Cutoffs.integral, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun i hi =>
    integrableOn_mul_density (hD i hi) (C.smooth j).continuous _ (C.tsupport_subset j)

omit [CompactSpace X] in
/-- The `∂̄` of a function constant next to the poles of a form times the form is a density. -/
theorem isDensity_dbar_mul {P : Finset X} {θ : atlas ℂ X → ℂ → ℂ}
    (hθ : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∉ P → AnalyticAt ℂ (θ e) z)
    (hθt : ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source, e'.1.symm z ∉ P →
      θ e' z = θ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z)
    {b : X → ℂ} (hb : IsSmoothFunction b) (hbP : ∀ x ∈ P, ∃ c, b =ᶠ[𝓝 x] fun _ => c) :
    IsDensity fun e z => dbar b e z * θ e z := by
  have h0 : ∀ (e : atlas ℂ X), ∀ z ∈ e.1.target, e.1.symm z ∈ P →
      dbar b e =ᶠ[𝓝 z] fun _ => 0 := fun e z hz hP => by
    obtain ⟨c, hc⟩ := hbP _ hP
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hc
    filter_upwards [e.1.open_target.mem_nhds hz,
      (e.1.continuousAt_symm hz).preimage_mem_nhds (hUo.mem_nhds hxU)] with y hy hyU
    have h : b ∘ e.1.symm =ᶠ[𝓝 y] fun _ => c := by
      filter_upwards [(e.1.continuousAt_symm hy).preimage_mem_nhds (hUo.mem_nhds hyU)] with w hw
      exact hU _ hw
    simp [dbar, indicator_of_mem hy, (wirtinger_congr h).2,
      wirtinger_of_differentiableAt (differentiableAt_const c)]
  intro e e'
  refine ⟨ContinuousOn.locallyIntegrableOn (fun z hz => ?_) e.1.open_target.measurableSet,
    fun z hz => ?_⟩
  · by_cases hP : e.1.symm z ∈ P
    · refine (continuousAt_const.congr (f := fun _ => (0 : ℂ)) ?_).continuousWithinAt
      filter_upwards [h0 e z hz hP] with y hy
      simp [hy]
    · exact ((dbar_mem hb e e).1.continuousOn z hz).mul
        (hθ e z hz hP).continuousAt.continuousWithinAt
  · by_cases hP : e'.1.symm z ∈ P
    · have hz' : z ∈ e'.1.target ∧ e'.1.symm z ∈ e.1.source := by
        simpa [OpenPartialHomeomorph.trans_source] using hz
      have hw : (e'.1.symm.trans e.1) z ∈ e.1.target := e.1.map_source hz'.2
      simp only
      rw [(h0 e' z hz'.1 hP).eq_of_nhds,
        (h0 e _ hw (by rwa [symm_transition e e' hz])).eq_of_nhds]
      simp
    · simp only [hθt e e' z hz hP, (dbar_transition hb e e' hz).2, normSq_eq_conj_mul_self]
      ring

/-- **The residue theorem.**  The small circle integrals of a form holomorphic off a finite set,
round the points of the set, add up to zero. -/
theorem sum_circleIntegral_eq_zero (P : Finset X) {θ : atlas ℂ X → ℂ → ℂ}
    (hθ : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∉ P → AnalyticAt ℂ (θ e) z)
    (hθt : ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source, e'.1.symm z ∉ P →
      θ e' z = θ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∑ x ∈ P,
      (∮ z in C(chartAt ℂ x x, r), θ ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ z) = 0 := by
  classical
  set e : X → atlas ℂ X := fun x => ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ with he
  obtain ⟨U, hU, hdisj⟩ := P.finite_toSet.t2_separation
  have hδ : ∀ x, ∃ δ > 0, closedBall (chartAt ℂ x x) δ ⊆
      (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' U x := fun x => by
    refine Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem
      ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)) ?_)
    refine ((chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)).preimage_mem_nhds ?_
    rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    exact (hU x).2.mem_nhds (hU x).1
  choose δ hδ hsub using hδ
  have hev : ∀ x ∈ P, ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < δ x / 2 := fun x _ =>
    (eventually_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by have := hδ x; linarith)))
  filter_upwards [(Finset.eventually_all P).2 hev] with r hr
  let φ : ∀ x, ContDiffBump (chartAt ℂ x x) := fun x =>
    ⟨δ x / 2, 3 * δ x / 4, by have := hδ x; linarith, by have := hδ x; linarith⟩
  set χ : X → ℂ → ℂ := fun x z => (φ x z : ℂ) with hχ
  have hχd : ∀ x, ContDiff ℝ ∞ (χ x) := fun x => ofRealCLM.contDiff.comp (φ x).contDiff
  have hχs : ∀ x, tsupport (χ x) ⊆ closedBall (chartAt ℂ x x) (3 * δ x / 4) := fun x => by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    rw [← (φ x).tsupport_eq]
    exact subset_tsupport _ fun h => hz (by simp [hχ, h])
  have hχt : ∀ x, tsupport (χ x) ⊆ (chartAt ℂ x).target := fun x z hz =>
    (hsub x (closedBall_subset_closedBall (by have := hδ x; linarith) (hχs x hz))).1
  set b : X → X → ℂ := fun x => (e x).1.source.indicator (χ x ∘ (e x).1) with hb
  have hbs : ∀ x, IsSmoothFunction (b x) ∧
      tsupport (b x) ⊆ (e x).1.symm '' tsupport (χ x) := fun x =>
    isSmoothFunction_indicator (e x) (hχd x)
      ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hχs x)) (hχt x)
  have hbU : ∀ x, tsupport (b x) ⊆ U x ∩ (e x).1.source := fun x => (hbs x).2.trans <| by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hsub x (closedBall_subset_closedBall (by have := hδ x; linarith) (hχs x hz))).2,
      (e x).1.map_target (hχt x hz)⟩
  have hb1 : ∀ x, b x =ᶠ[𝓝 x] fun _ => 1 := fun x => by
    filter_upwards [((e x).1.isOpen_inter_preimage isOpen_ball).mem_nhds
      (show x ∈ (e x).1.source ∩ (e x).1 ⁻¹' ball (chartAt ℂ x x) (δ x / 2) from
        ⟨mem_chart_source ℂ x, mem_ball_self (by have := hδ x; linarith)⟩)] with y hy
    simp [hb, hχ, indicator_of_mem hy.1,
      (φ x).one_of_mem_closedBall (ball_subset_closedBall hy.2)]
  have hb0 : ∀ x ∈ P, ∀ y ∈ P, y ≠ x → b y =ᶠ[𝓝 x] fun _ => 0 := fun x hx y hy hyx =>
    notMem_tsupport_iff_eventuallyEq.1 fun h =>
      (hdisj hy hx hyx).le_bot ⟨(hbU y h).1, (hU x).1⟩
  have hbP : ∀ y ∈ P, ∀ x ∈ P, ∃ c, b y =ᶠ[𝓝 x] fun _ => c := fun y hy x hx => by
    by_cases h : y = x
    · exact ⟨1, h ▸ hb1 y⟩
    · exact ⟨0, hb0 x hx y hy h⟩
  -- the cut-off
  obtain ⟨hus, hdbar⟩ : IsSmoothFunction (fun y => 1 + ∑ x ∈ P, (-1) * b x y) ∧
      dbar (fun y => 1 + ∑ x ∈ P, (-1) * b x y) = fun e z => ∑ x ∈ P, -dbar (b x) e z := by
    have hS : ∀ s : Finset X, IsSmoothFunction (fun y => ∑ x ∈ s, (-1) * b x y) ∧
        dbar (fun y => ∑ x ∈ s, (-1) * b x y) = fun e z => ∑ x ∈ s, -dbar (b x) e z := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨by simpa using isSmoothFunction_const (0 : ℂ), by
          simp only [Finset.sum_empty, dbar_const]; rfl⟩
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have h : IsSmoothFunction fun y => (-1) * b a y :=
          (isSmoothFunction_const (X := X) (-1)).mul (hbs a).1
        refine ⟨h.add ih.1, ?_⟩
        change dbar ((fun y => (-1) * b a y) + fun y => ∑ x ∈ s, (-1) * b x y) = _
        rw [(dbar_add h ih.1).1, ih.2, (dbar_const_mul (-1) (hbs a).1).1]
        funext e z
        simp
    refine ⟨(isSmoothFunction_const 1).add (hS P).1, ?_⟩
    change dbar ((fun _ => 1) + fun y => ∑ x ∈ P, (-1) * b x y) = _
    rw [(dbar_add (isSmoothFunction_const 1) (hS P).1).1, dbar_const, zero_add, (hS P).2]
  have huP : ∀ y ∈ tsupport (fun y => 1 + ∑ x ∈ P, (-1) * b x y), y ∉ P := fun y hy hyP => by
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hy
    filter_upwards [hb1 y, (Finset.eventually_all (P.erase y)).2 fun x hx =>
      hb0 y hyP x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)] with w hw hw'
    rw [← Finset.add_sum_erase P _ hyP, hw,
      Finset.sum_eq_zero fun x hx => by rw [hw' x hx, mul_zero]]
    simp
  have hstokes := formPairing_dbar_eq_zero_of_analyticAt hus
    (fun e z hz h => hθ e z hz (huP _ h)) fun e e' z hz h => hθt e e' z hz (huP _ h)
  -- the integrals round the points
  have hdens : ∀ x ∈ P, IsDensity fun e z => dbar (b x) e z * θ e z := fun x hx =>
    isDensity_dbar_mul hθ hθt (hbs x).1 (hbP x hx)
  have hpiece : ∀ x ∈ P, 2 * I * integralForm (fun e z => dbar (b x) e z * θ e z) =
      -∮ z in C(chartAt ℂ x x, r), θ (e x) z := fun x hx => by
    have hr' := hr x hx
    have hd := hδ x
    rw [integralForm_eq_setIntegral (hdens x hx) (e x) (isClosed_tsupport (b x)).isCompact
      ((hbU x).trans inter_subset_right) fun e' z _ hz => by
        simp [(dbar_eq_zero_of_notMem e' hz).2],
      setIntegral_congr_fun (e x).1.open_target.measurableSet
        (g := fun z => wirtingerBar (χ x) z * θ (e x) z) fun z hz => ?_,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        simp [(wirtinger_of_notMem_tsupport fun h => hz (hχt x h)).2]]
    · refine integral_wirtingerBar_mul_of_punctured (R := δ x) hr'.1 ((hχd x).of_le (by simp))
        ((hχs x).trans (closedBall_subset_ball (by linarith))) (fun z hz => ?_) fun z hz => ?_
      · filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 ((mem_closedBall.1 hz).trans_lt hr'.2))]
          with w hw
        simp [hχ, (φ x).one_of_mem_closedBall (ball_subset_closedBall hw)]
      · have hzt := hsub x (ball_subset_closedBall hz.1)
        refine (hθ (e x) z hzt.1 fun hP => hz.2 ?_).differentiableAt.differentiableWithinAt
        rcases eq_or_ne ((e x).1.symm z) x with h | h
        · have h2 : (e x).1 ((e x).1.symm z) = z := (e x).1.right_inv hzt.1
          rw [h] at h2
          exact h2.symm
        · exact ((hdisj hP hx h).le_bot ⟨(hU _).1, hzt.2⟩).elim
    · simp only [dbar, indicator_of_mem hz]
      rw [(wirtinger_congr (show b x ∘ (e x).1.symm =ᶠ[𝓝 z] χ x by
        filter_upwards [(e x).1.open_target.mem_nhds hz] with w hw
        simp [hb, indicator_of_mem ((e x).1.map_target hw), (e x).1.right_inv hw])).2]
  have hneg : ∀ x ∈ P, IsDensity fun e z => -dbar (b x) e z * θ e z := fun x hx e e' => by
    simp only [neg_mul]
    refine ⟨((hdens x hx) e e').1.neg, fun z hz => ?_⟩
    have h := ((hdens x hx) e e').2 z hz
    simp only at h
    simp only [h]
  rw [formPairing, hdbar] at hstokes
  simp only [Finset.sum_mul] at hstokes
  rw [integralForm_sum P hneg] at hstokes
  have := congrArg (fun v => 2 * I * v) hstokes
  simp only [Finset.mul_sum, mul_zero] at this
  refine Eq.trans (Finset.sum_congr rfl fun x hx => ?_) this
  rw [show (fun e z => -dbar (b x) e z * θ e z) = (-1 : ℂ) • fun e z => dbar (b x) e z * θ e z by
    funext e z; simp, integralForm_smul, mul_left_comm, hpiece x hx]
  simp [he]

end StableMappingClass.Moduli
