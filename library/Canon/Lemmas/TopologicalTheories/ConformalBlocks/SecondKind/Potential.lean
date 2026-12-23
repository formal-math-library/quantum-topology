/-
Forms with one pole on a compact surface, up to forms without periods.
-/
import Canon.TopologicalTheories.ConformalBlocks.BergmanConnection
import Canon.Lemmas.ConformalBlock.Coordinates.Expansion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Beltrami.Space
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Velocity
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PrincipalParts
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A form with one pole

A principal part cut off in a chart has `∂̄` of the shape `∂̄u + k̄` with `k` holomorphic.  The
function less `u` has the holomorphic `∂`, a form with the one pole, whose periods are those of
`-k̄`; adding a holomorphic form `h` gives all forms with this pole, with the periods of `h - k̄`.

## Main results

* `FarTopology.ConformalBlocks.exists_secondKind_potential`: the forms with one pole.
* `FarTopology.ConformalBlocks.pathIntegral_covectorOfForm_del_add`: the periods of `∂F + h`.
-/

open Set Filter Metric StableMappingClass.Moduli LaurentSeries
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

/-- A function whose `∂̄` is the conjugate of a holomorphic function has a holomorphic `∂`. -/
theorem differentiableAt_wirtinger_of_wirtingerBar_eq_conj {F k : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hk : DifferentiableOn ℂ k U) (hF : ∀ z ∈ U, DifferentiableAt ℝ F z)
    (h : ∀ z ∈ U, wirtingerBar F z = conj (k z)) {z : ℂ} (hz : z ∈ U) :
    DifferentiableAt ℂ (wirtinger F) z := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨K, hK⟩ := (hk.mono hball).isExactOn_ball
  set g : ℂ → ℂ := fun w => F w + (-1) * conj (K w)
  have hKd : ∀ w ∈ ball z r, DifferentiableAt ℝ K w := fun w hw =>
    (hK w hw).differentiableAt.restrictScalars ℝ
  have hKc : ∀ w ∈ ball z r, DifferentiableAt ℝ (fun v => conj (K v)) w := fun w hw =>
    Complex.conjCLE.differentiableAt.comp w (hKd w hw)
  have hg : ∀ w ∈ ball z r, DifferentiableAt ℂ g w ∧ wirtinger F w = deriv g w := fun w hw => by
    have hd : DifferentiableAt ℝ g w := (hF w (hball hw)).add ((hKc w hw).const_mul _)
    have hw1 := wirtinger_add (hF w (hball hw)) ((hKc w hw).const_mul (-1))
    rw [(wirtinger_const_mul (-1) (hKc w hw)).1, (wirtinger_const_mul (-1) (hKc w hw)).2,
      (wirtinger_conj (hKd w hw)).1, (wirtinger_conj (hKd w hw)).2,
      (wirtinger_of_differentiableAt (hK w hw).differentiableAt).1,
      (wirtinger_of_differentiableAt (hK w hw).differentiableAt).2, (hK w hw).deriv, h w (hball hw),
      map_zero, mul_zero, add_zero] at hw1
    have hg' : DifferentiableAt ℂ g w := differentiableAt_of_wirtingerBar_eq_zero hd
      (hw1.2.trans (by ring))
    exact ⟨hg', hw1.1.symm.trans (wirtinger_of_differentiableAt hg').1⟩
  refine ((DifferentiableOn.deriv (fun w hw => (hg w hw).1.differentiableWithinAt)
    isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self hr))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with w hw
  exact (hg w hw).2

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- A function supported in a disc of a chart vanishes on the surface near each other point. -/
theorem eventually_indicator_eq_zero (e : atlas ℂ X) {c : ℂ} {δ : ℝ}
    (hsub : closedBall c δ ⊆ e.1.target) {ψ : ℂ → ℂ} (hψ : ∀ w ∉ closedBall c δ, ψ w = 0) {y : X}
    (hy : y ∉ e.1.source) : ∀ᶠ x in 𝓝 y, e.1.source.indicator (ψ ∘ e.1) x = 0 := by
  have hK : IsClosed (e.1.symm '' closedBall c δ) :=
    ((isCompact_closedBall c δ).image_of_continuousOn (e.1.continuousOn_symm.mono hsub)).isClosed
  have hyK : y ∉ e.1.symm '' closedBall c δ := by
    rintro ⟨w, hw, rfl⟩
    exact hy (e.1.map_target (hsub hw))
  filter_upwards [hK.isOpen_compl.mem_nhds hyK] with x hx
  refine indicator_apply_eq_zero.2 fun hxs => hψ _ fun h => hx ⟨_, h, e.1.left_inv hxs⟩

/-- A function smooth off the centre of a disc of a chart, supported in the disc, moved to the
surface, with its `∂̄`. -/
theorem exists_wirtingerBar_indicator (e : atlas ℂ X) {c : ℂ} {δ : ℝ}
    (hsub : closedBall c δ ⊆ e.1.target) {ψ φ : ℂ → ℂ}
    (hψ : ∀ w, w ≠ c → ContDiffAt ℝ ∞ ψ w ∧ wirtingerBar ψ w = φ w)
    (hψ0 : ∀ w ∉ closedBall c δ, ψ w = 0) (hφ0 : tsupport φ ⊆ closedBall c δ)
    (e' : atlas ℂ X) {z : ℂ} (hz : z ∈ e'.1.target) (hzx : e'.1.symm z ≠ e.1.symm c) :
    ContDiffAt ℝ ∞ (e.1.source.indicator (ψ ∘ e.1) ∘ e'.1.symm) z ∧
      wirtingerBar (e.1.source.indicator (ψ ∘ e.1) ∘ e'.1.symm) z = chartForm e φ e' z := by
  by_cases hs : e'.1.symm z ∈ e.1.source
  · set v := e'.1.symm.trans e.1
    have hzv : z ∈ v.source := ⟨hz, hs⟩
    have hvc : v z ≠ c := fun h => hzx (by
      rw [← h]
      exact (e.1.left_inv hs).symm)
    have hev : e.1.source.indicator (ψ ∘ e.1) ∘ e'.1.symm =ᶠ[𝓝 z] ψ ∘ v := by
      filter_upwards [v.open_source.mem_nhds hzv] with w hw
      exact indicator_of_mem (show e'.1.symm w ∈ e.1.source from hw.2) _
    have hvd := differentiableAt_transition e e' hzv
    obtain ⟨h1, h2⟩ := hψ _ hvc
    have hvs : ContDiffAt ℝ ∞ v z := (((differentiableOn_transition e e').contDiffOn v.open_source
      (n := ∞)).contDiffAt (v.open_source.mem_nhds hzv)).restrict_scalars ℝ
    refine ⟨(h1.comp z hvs).congr_of_eventuallyEq hev, ?_⟩
    rw [(wirtinger_congr hev).2, (wirtinger_comp_holomorphic (h1.differentiableAt (by simp)) hvd).2,
      h2, chartForm, indicator_of_mem hzv]
  · have hev : e.1.source.indicator (ψ ∘ e.1) ∘ e'.1.symm =ᶠ[𝓝 z] fun _ => 0 :=
      (e'.1.continuousAt_symm hz).eventually (eventually_indicator_eq_zero e hsub hψ0 hs)
    refine ⟨contDiffAt_const.congr_of_eventuallyEq hev, ?_⟩
    rw [(wirtinger_congr hev).2, chartForm_eq_zero_of_notMem e e' fun h => hs ?_]
    · exact (wirtinger_of_differentiableAt (differentiableAt_const (0 : ℂ))).2
    · obtain ⟨w, hw, hw'⟩ := h
      exact hw' ▸ e.1.map_target (hsub (hφ0 hw))

variable [CompactSpace X]

/-- **A cut-off principal part** on the surface: the function, less a smooth one, has `∂̄` the
conjugate of a holomorphic form and near the centre is the part plus a function. -/
theorem exists_cutoff_potential (e : atlas ℂ X) {c : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hsub : closedBall c δ ⊆ e.1.target) {p : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hOδ : closedBall c δ \ {c} ⊆ O) (hp : DifferentiableOn ℂ p O) :
    ∃ (F : X → ℂ) (k : atlas ℂ X → ℂ → ℂ), k ∈ RiemannSurface.holomorphicOneForms X ∧
      (∀ θ ∈ RiemannSurface.holomorphicOneForms X, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        2 * Complex.I * formPairing (fun e' z => conj (k e' z)) θ =
          -∮ z in C(c, r), p z * θ e z) ∧
      (∀ e' : atlas ℂ X, ∀ z ∈ e'.1.target, e'.1.symm z ≠ e.1.symm c →
        DifferentiableAt ℝ (F ∘ e'.1.symm) z ∧
          wirtingerBar (F ∘ e'.1.symm) z = conj (k e' z)) ∧
      ∃ g : ℂ → ℂ, (∀ z ∈ ball c (δ / 2), DifferentiableAt ℝ g z ∧
          wirtingerBar g z = conj (k e z)) ∧
        ∀ z ∈ ball c (δ / 2), F (e.1.symm z) = p z + g z := by
  let β : ContDiffBump c := ⟨δ / 2, 3 * δ / 4, by linarith, by linarith⟩
  set χ : ℂ → ℂ := fun w => (β w : ℂ) with hχ
  have hχd : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp β.contDiff
  have hχb : tsupport χ ⊆ closedBall c (3 * δ / 4) := by
    refine closure_minimal (fun w hw => ?_) isClosed_closedBall
    rw [← β.tsupport_eq]
    exact subset_tsupport _ fun h => hw (by simp [χ, h])
  have hχs : tsupport χ ⊆ closedBall c δ :=
    hχb.trans (closedBall_subset_closedBall (by linarith))
  have hχ1 : ∀ w ∈ ball c (δ / 2), χ =ᶠ[𝓝 w] fun _ => 1 := fun w hw => by
    filter_upwards [isOpen_ball.mem_nhds hw] with v hv
    simp [χ, β.one_of_mem_closedBall (ball_subset_closedBall hv)]
  set ψ : ℂ → ℂ := fun w => χ w * p w
  set φ : ℂ → ℂ := fun w => wirtingerBar χ w * p w
  have hpc : ∀ w ∈ O, ContDiffAt ℝ ∞ p w := fun w hw =>
    ((hp.contDiffOn hO (n := ∞)).contDiffAt (hO.mem_nhds hw)).restrict_scalars ℝ
  have hφ1 : ∀ w ∈ ball c (δ / 2), φ =ᶠ[𝓝 w] fun _ => 0 := fun w hw => by
    filter_upwards [(hχ1 w hw).eventually_nhds] with v hv
    simp [φ, (wirtinger_congr hv).2,
      (wirtinger_of_differentiableAt (differentiableAt_const (1 : ℂ))).2]
  have hout : ∀ w ∉ tsupport χ, φ =ᶠ[𝓝 w] (fun _ => (0 : ℂ)) ∧ ψ =ᶠ[𝓝 w] fun _ => 0 := by
    intro w hw
    constructor <;> filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hw] with v hv
    · simp [φ, (wirtinger_of_notMem_tsupport hv).2]
    · simp [ψ, image_eq_zero_of_notMem_tsupport hv]
  have hφd : ContDiff ℝ ∞ φ := contDiff_iff_contDiffAt.2 fun w => by
    by_cases hw : w ∈ tsupport χ
    · by_cases hwc : w = c
      · subst hwc
        exact contDiffAt_const.congr_of_eventuallyEq (hφ1 _ (mem_ball_self (half_pos hδ)))
      · exact (contDiff_wirtinger hχd).2.contDiffAt.mul (hpc w (hOδ ⟨hχs hw, hwc⟩))
    · exact contDiffAt_const.congr_of_eventuallyEq (hout w hw).1
  have hsupp : Function.support φ ⊆ tsupport χ := fun w hw =>
    by_contra fun h => hw (hout w h).1.eq_of_nhds
  have hφs : tsupport φ ⊆ closedBall c δ :=
    (closure_minimal hsupp (isClosed_tsupport χ)).trans hχs
  have hψd : ∀ w, w ≠ c → ContDiffAt ℝ ∞ ψ w ∧ wirtingerBar ψ w = φ w := fun w hwc => by
    by_cases hw : w ∈ tsupport χ
    · have hpw := hOδ ⟨hχs hw, hwc⟩
      have hpd : DifferentiableAt ℂ p w := hp.differentiableAt (hO.mem_nhds hpw)
      refine ⟨hχd.contDiffAt.mul (hpc w hpw), ?_⟩
      rw [show ψ = fun v => χ v * p v from rfl,
        (wirtinger_mul (hχd.differentiable (by simp) w) (hpd.restrictScalars ℝ)).2,
        (wirtinger_of_differentiableAt hpd).2, mul_zero, add_zero]
    · refine ⟨contDiffAt_const.congr_of_eventuallyEq (hout w hw).2, ?_⟩
      rw [(wirtinger_congr (hout w hw).2).2, (hout w hw).1.eq_of_nhds]
      exact (wirtinger_of_differentiableAt (differentiableAt_const (0 : ℂ))).2
  have hψ0 : ∀ w ∉ closedBall c δ, ψ w = 0 := fun w hw =>
    (hout w fun h => hw (hχs h)).2.eq_of_nhds
  have hmem := chartForm_mem e hφd ((isCompact_closedBall c δ).of_isClosed_subset
    (isClosed_tsupport φ) hφs) (hφs.trans hsub)
  obtain ⟨⟨⟨u, hu : IsSmoothFunction u⟩, k, hk⟩, he⟩ :=
    Beltrami.parts_surjective (Beltrami.EnergyForm.of hmem)
  have hσ : ∀ e' : atlas ℂ X, ∀ z ∈ e'.1.target,
      chartForm e φ e' z = wirtingerBar (u ∘ e'.1.symm) z + conj (k e' z) := fun e' z hz => by
    have h := congrFun (congrFun (congrArg Beltrami.EnergyForm.coeff he) e') z
    simp only [Beltrami.coeff_parts, Beltrami.EnergyForm.coeff_of, dbar, indicator_of_mem hz] at h
    exact h.symm
  refine ⟨fun y => e.1.source.indicator (ψ ∘ e.1) y + (-1) * u y, k, hk, fun θ hθ => ?_,
    fun e' z hz hzx => ?_, fun z => (-1) * u (e.1.symm z), fun z hz => ?_, fun z hz => ?_⟩
  · have hsplit : chartForm e φ = fun e' z => dbar u e' z + conj (k e' z) :=
      (congrArg Beltrami.EnergyForm.coeff he).symm
    have hφc : HasCompactSupport φ :=
      (isCompact_closedBall c δ).of_isClosed_subset (isClosed_tsupport φ) hφs
    have hpair : formPairing (fun e' z => conj (k e' z)) θ = ∫ z, φ z * θ e z := by
      rw [← formPairing_chartForm e hφd hφc (hφs.trans hsub) hθ, hsplit]
      simp only [formPairing, add_mul]
      have hadd := integralForm_add (isDensity_zeroOne_mul (dbar_mem hu) hθ)
        (isDensity_zeroOne_mul (conjForm_mem hk) hθ)
      refine Eq.symm (hadd.trans ?_)
      rw [show integralForm (fun e' z => dbar u e' z * θ e' z) = 0 from
        formPairing_dbar_eq_zero hu hθ, zero_add]
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hδ))] with r (hr : 0 < r) (hrδ : r < δ / 2)
    rw [hpair, show (fun z => φ z * θ e z) = fun z => wirtingerBar χ z * (p z * θ e z) from
      funext fun z => mul_assoc ..]
    refine integral_wirtingerBar_mul_of_punctured hr (hχd.of_le (by simp))
      ((hχb).trans (closedBall_subset_ball (by linarith : 3 * δ / 4 < δ)))
      (fun w hw => hχ1 w (mem_ball.2 ((mem_closedBall.1 hw).trans_lt hrδ))) fun w hw => ?_
    refine ((hp.differentiableAt (hO.mem_nhds (hOδ ⟨ball_subset_closedBall hw.1, hw.2⟩))).mul
      ((hθ e e).1.differentiableAt (e.1.open_target.mem_nhds
        (hsub (ball_subset_closedBall hw.1))))).differentiableWithinAt
  · obtain ⟨h1, h2⟩ := exists_wirtingerBar_indicator e hsub hψd hψ0 hφs e' hz hzx
    have h3 : DifferentiableAt ℝ (fun w => (-1) * u (e'.1.symm w)) z :=
      (hu.differentiableAt e' hz).const_mul _
    refine ⟨(h1.differentiableAt (by simp)).add h3, ?_⟩
    refine ((wirtinger_add (h1.differentiableAt (by simp)) h3).2).trans ?_
    rw [h2, (wirtinger_const_mul (f := fun w => u (e'.1.symm w)) (-1)
      (hu.differentiableAt e' hz)).2, hσ e' z hz]
    show _ + -1 * wirtingerBar (u ∘ e'.1.symm) z = _
    ring
  · have hzt : z ∈ e.1.target := hsub (closedBall_subset_closedBall (half_le_self hδ.le)
      (ball_subset_closedBall hz))
    refine ⟨(hu.differentiableAt e hzt).const_mul _, ?_⟩
    have h := hσ e z hzt
    rw [chartForm_self e (hφs.trans hsub), (hφ1 z hz).eq_of_nhds] at h
    rw [(wirtinger_const_mul (f := fun w => u (e.1.symm w)) (-1) (hu.differentiableAt e hzt)).2]
    show -1 * wirtingerBar (u ∘ e.1.symm) z = _
    linear_combination h
  · have hzt : z ∈ e.1.target := hsub (closedBall_subset_closedBall (half_le_self hδ.le)
      (ball_subset_closedBall hz))
    simp [indicator_of_mem (e.1.map_target hzt), e.1.right_inv hzt, ψ, (hχ1 z hz).eq_of_nhds]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

omit [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- Where `F` is differentiable, the coefficients of `∂F + h` transform as those of a form. -/
theorem del_add_transition {F : X → ℂ} {h : atlas ℂ X → ℂ → ℂ}
    (hh : h ∈ RiemannSurface.holomorphicOneForms X) (e e' : atlas ℂ X) {z : ℂ}
    (hz : z ∈ (e'.1.symm.trans e.1).source)
    (hF : DifferentiableAt ℝ (F ∘ e.1.symm) ((e'.1.symm.trans e.1) z)) :
    (del F + h) e' z =
      (del F + h) e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z := by
  have hz1 : z ∈ e'.1.target := hz.1
  have hz2 : (e'.1.symm.trans e.1) z ∈ e.1.target := e.1.map_source hz.2
  have hev : F ∘ e'.1.symm =ᶠ[𝓝 z] (F ∘ e.1.symm) ∘ (e'.1.symm.trans e.1) := by
    filter_upwards [(e'.1.symm.trans e.1).open_source.mem_nhds hz] with w hw
    simp only [Function.comp_apply, symm_transition e e' hw]
  simp only [Pi.add_apply, del, indicator_of_mem hz1, indicator_of_mem hz2,
    (wirtinger_congr hev).1,
    (wirtinger_comp_holomorphic hF (differentiableAt_transition e e' hz)).1,
    (hh e e').2.2 z hz, add_mul]

omit [CompactSpace X] in
/-- Where `∂̄F` is conjugate to a holomorphic form, `∂F + h` is a holomorphic form. -/
theorem isHolomorphicFormOn_covectorOfForm_del_add (hC : HasRegularCharts X) {U : Set X}
    (hU : IsOpen U) {F : X → ℂ} {h k : atlas ℂ X → ℂ → ℂ}
    (hh : h ∈ RiemannSurface.holomorphicOneForms X) (hk : k ∈ RiemannSurface.holomorphicOneForms X)
    (hF : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∈ U →
      DifferentiableAt ℝ (F ∘ e.1.symm) z ∧ wirtingerBar (F ∘ e.1.symm) z = conj (k e z)) :
    IsHolomorphicFormOn (covectorOfForm (del F + h)) U := by
  refine isHolomorphicFormOn_covectorOfForm hC hU (fun e z hz hzU => ?_) fun e e' z hz hzU =>
    del_add_transition hh e e' hz (hF e _ (e.1.map_source hz.2)
      ((symm_transition e e' hz).symm ▸ hzU)).1
  have hd : DifferentiableAt ℂ (wirtinger (F ∘ e.1.symm)) z :=
    differentiableAt_wirtinger_of_wirtingerBar_eq_conj (e.1.isOpen_inter_preimage_symm hU)
      ((hk e e).1.mono inter_subset_left) (fun w hw => (hF e w hw.1 hw.2).1)
      (fun w hw => (hF e w hw.1 hw.2).2) ⟨hz, hzU⟩
  refine (hd.add ((hh e e).1.differentiableAt
    (e.1.open_target.mem_nhds hz))).congr_of_eventuallyEq ?_
  filter_upwards [e.1.open_target.mem_nhds hz] with w hw
  simp [del, indicator_of_mem hw]

omit [CompactSpace X] in
/-- Along a loop where `∂̄F` is the conjugate of `k`, the integral of `∂F + h` is that of
`h - k̄`. -/
theorem pathIntegral_covectorOfForm_del_add (hC : HasRegularCharts X)
    (hs : ∀ e ∈ atlas ℂ X, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source) {U : Set X} (hU : IsOpen U)
    {F : X → ℂ} {h k : atlas ℂ X → ℂ → ℂ}
    (hh : h ∈ RiemannSurface.holomorphicOneForms X) (hk : k ∈ RiemannSurface.holomorphicOneForms X)
    (hF : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∈ U →
      DifferentiableAt ℝ (F ∘ e.1.symm) z ∧ wirtingerBar (F ∘ e.1.symm) z = conj (k e z))
    {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) (hper : Function.Periodic γ 1)
    (hγU : range γ ⊆ U) :
    pathIntegral (covectorOfForm (del F + h)) γ =
      pathIntegral (covectorOfForm h - covectorOfConjForm fun e z => conj (k e z)) γ := by
  set η : CovectorField X := covectorOfForm (del F + h)
  set kbar : atlas ℂ X → ℂ → ℂ := fun e' z => conj (k e' z)
  set W : CovectorField X := covectorOfForm h - covectorOfConjForm kbar
  have hk' : kbar ∈ zeroOneForms X := conjForm_mem hk
  have hdF : ∀ t, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) F (γ t) ∧
      η (γ t) = coordinateDifferential F (γ t) + W (γ t) := fun t => by
    set y := γ t
    have hyU : y ∈ U := hγU (mem_range_self t)
    have hyc := mem_chart_source ℂ y
    obtain ⟨hd, hdb⟩ := hF (chartMem y) _ ((chartMem y).1.map_source hyc)
      (by rwa [(chartMem y).1.left_inv hyc])
    have hev : F =ᶠ[𝓝 y] (F ∘ (chartAt ℂ y).symm) ∘ chartAt ℂ y := by
      filter_upwards [(chartAt ℂ y).open_source.mem_nhds hyc] with w hw
      simp [(chartAt ℂ y).left_inv hw]
    refine ⟨((hd.mdifferentiableAt).comp y (hC.mdifferentiableAt
      (IsManifold.chart_mem_maximalAtlas y) hyc)).congr_of_eventuallyEq hev, ?_⟩
    rw [mfderiv_eq_covector hC hd]
    refine ContinuousLinearMap.ext fun w => ?_
    show covectorOfForm (del F + h) y w = (covectorOfForm (del F) y w +
      covectorOfConjForm (dbar F) y w) + (covectorOfForm h y w - covectorOfConjForm kbar y w)
    have hb : covectorOfConjForm (dbar F) y w = covectorOfConjForm kbar y w := by
      show dbar F (chartMem y) (chartAt ℂ y y) * _ = kbar (chartMem y) (chartAt ℂ y y) * _
      rw [dbar, indicator_of_mem (mem_chart_target ℂ y), hdb]
    rw [hb, map_add]
    show covectorOfForm (del F) y w + covectorOfForm h y w = _
    ring
  have hcW : Continuous fun t => W (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)) :=
    continuous_covector_velocity hC hs hh hk' hγ
  have hcη := (isHolomorphicFormOn_covectorOfForm_del_add hC hU hh hk hF).continuous_velocity
    hC hs hU hγ hγU
  have hcF : Continuous fun t => coordinateDifferential F (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)) := (hcη.sub hcW).congr fun t => by
    show η (γ t) _ - W (γ t) _ = _
    rw [(hdF t).2]
    exact add_sub_cancel_right _ _
  have hsplit : pathIntegral η γ =
      pathIntegral ((fun y => coordinateDifferential F y) + W) γ :=
    intervalIntegral.integral_congr fun t _ => by
      rw [(hdF t).2]
      rfl
  rw [hsplit, pathIntegral_add hcF hcW,
    pathIntegral_differential_loop hγ hper (fun t => (hdF t).1) hcF, zero_add]

/-- **The forms with one pole.** For a point, a coordinate there and an order there is a
holomorphic `k` such that for every holomorphic `h` some form is holomorphic off the point, has
there the single polar term `dξ / ξ ^ (m + 2)`, and has the periods of `h - k̄`. -/
theorem exists_secondKind_potential (hC : HasRegularCharts X)
    (hs : ∀ e ∈ atlas ℂ X, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source) {x : X}
    {ξ : OpenPartialHomeomorph X ℂ} (hξ : ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (hx : x ∈ ξ.source) (hξx : ξ x = 0) (m : ℕ) :
    ∃ k ∈ RiemannSurface.holomorphicOneForms X,
      (∀ θ ∈ RiemannSurface.holomorphicOneForms X, ∀ (g : ℂ → ℂ) (a : LaurentSeries ℂ),
        a.IsExpansionAtZero g →
        (∀ᶠ y in 𝓝[≠] x, ∀ v, covectorOfForm θ y v = g (ξ y) * coordinateDifferential ξ y v) →
        formPairing (fun e z => conj (k e z)) θ = Real.pi * a.coeff m / ((m : ℂ) + 1)) ∧
      ∀ h ∈ RiemannSurface.holomorphicOneForms X, ∃ (η : CovectorField X)
          (c : LaurentSeries ℂ) (f : ℂ → ℂ),
        IsHolomorphicFormOn η {x}ᶜ ∧
        (∀ n : ℤ, n < 0 → c.coeff n = if n = -((m : ℤ) + 2) then 1 else 0) ∧
        c.IsExpansionAtZero f ∧
        (∀ y ∈ ξ.source \ {x}, ∀ v, η y v = f (ξ y) * coordinateDifferential ξ y v) ∧
        ∀ γ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ → Function.Periodic γ 1 → range γ ⊆ {x}ᶜ →
          pathIntegral η γ =
            pathIntegral (covectorOfForm h - covectorOfConjForm fun e z => conj (k e z)) γ := by
  set e := chartMem x
  have hxe : x ∈ e.1.source := mem_chart_source ℂ x
  set c := e.1 x
  set v := e.1.symm ≫ₕ ξ
  have hcv : c ∈ v.source := ⟨e.1.map_source hxe, by simpa [c, e.1.left_inv hxe] using hx⟩
  have hvd := differentiableOn_maximalAtlas_change (IsManifold.subset_maximalAtlas e.2) hξ
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.mem_iff.1 (v.open_source.mem_nhds hcv)
  have hec : e.1.symm c = x := e.1.left_inv hxe
  have hv0 : v c = 0 := by simp [v, hec, hξx]
  set O := v.source \ {c}
  have hO : IsOpen O := v.open_source.sdiff isClosed_singleton
  have hvne : ∀ w ∈ O, v w ≠ 0 := fun w hw h =>
    hw.2 (v.injOn hw.1 hcv (h.trans hv0.symm))
  set p : ℂ → ℂ := fun w => (v w ^ (m + 1))⁻¹ * (-1 / ((m : ℂ) + 1))
  have hp : DifferentiableOn ℂ p O :=
    (((hvd.mono sdiff_subset).pow (m + 1)).inv fun w hw => pow_ne_zero _ (hvne w hw)).mul_const _
  obtain ⟨F, k, hk, hkθ, hF, g, hg, hFg⟩ := exists_cutoff_potential e hδ
    (hball.trans fun w hw => hw.1)
    hO (fun w hw => ⟨hball hw.1, hw.2⟩) hp
  rw [hec] at hF
  refine ⟨k, hk, fun θ hθ g' a ha hag => ?_, fun h hh => ?_⟩
  · -- the pairing is a residue, and substitution moves it to the coordinate
    set ψ : ℂ → ℂ := fun s => (ξ.symm ≫ₕ e.1) s
    have h0 : (0 : ℂ) ∈ (ξ.symm ≫ₕ e.1).source := ⟨hξx ▸ ξ.map_source hx, by
      show ξ.symm 0 ∈ e.1.source
      rw [← hξx, ξ.left_inv hx]; exact hxe⟩
    have hψd := differentiableOn_maximalAtlas_change hξ (IsManifold.subset_maximalAtlas e.2)
    have hψ : AnalyticAt ℂ ψ 0 := hψd.analyticAt ((ξ.symm ≫ₕ e.1).open_source.mem_nhds h0)
    have hψ0 : ψ 0 = c := by
      show e.1 (ξ.symm 0) = c
      rw [← hξx, ξ.left_inv hx]
    have hvψ : ∀ s ∈ (ξ.symm ≫ₕ e.1).source, v (ψ s) = s := fun s hs => by
      show ξ (e.1.symm (e.1 (ξ.symm s))) = s
      rw [e.1.left_inv (show ξ.symm s ∈ e.1.source from hs.2),
        ξ.right_inv (show s ∈ ξ.target from hs.1)]
    have hvan : AnalyticAt ℂ v c := hvd.analyticAt (v.open_source.mem_nhds hcv)
    have hψ' : deriv ψ 0 ≠ 0 := fun h => by
      have h1 : deriv ((v : ℂ → ℂ) ∘ ψ) 0 = 1 := by
        rw [(show ((v : ℂ → ℂ) ∘ ψ) =ᶠ[𝓝 0] id by
          filter_upwards [(ξ.symm ≫ₕ e.1).open_source.mem_nhds h0] with s hs
          exact hvψ s hs).deriv_eq, deriv_id]
      rw [deriv_comp 0 (hψ0.symm ▸ hvan.differentiableAt) hψ.differentiableAt, h, mul_zero] at h1
      exact zero_ne_one h1
    have hm : _root_.MeromorphicAt (fun z => p z * θ e z) c :=
      ((hvan.meromorphicAt.pow (m + 1)).inv.mul (MeromorphicAt.const _ c)).mul
        (((hθ e e).1.analyticAt (e.1.open_target.mem_nhds (e.1.map_source hxe))).meromorphicAt)
    have hexp : LaurentSeries.IsExpansionAtZero
        (HahnSeries.single (-((m : ℤ) + 1)) (-1 / ((m : ℂ) + 1)) * a) fun s =>
          p (ψ s) * θ e (ψ s) * deriv ψ s := by
      refine ((isExpansionAtZero_monomial _ _).mul_series ha).of_eventuallyEq ?_
      have hξ0 : (0 : ℂ) ∈ ξ.target := hξx ▸ ξ.map_source hx
      have ht : Tendsto ξ.symm (𝓝[≠] (0 : ℂ)) (𝓝[≠] x) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := (ξ.continuousAt_symm hξ0).tendsto
          rw [← hξx, ξ.left_inv hx, hξx] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [nhdsWithin_le_nhds (ξ.open_target.mem_nhds hξ0), self_mem_nhdsWithin]
            with s hs (hs0 : s ≠ 0)
          exact fun h => hs0 (by rw [← ξ.right_inv hs]; exact (congrArg ξ h).trans hξx)
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        ((ξ.symm ≫ₕ e.1).open_source.mem_nhds h0), ht.eventually hag] with s hs hs'
      have hse : ξ.symm s ∈ e.1.source := hs.2
      have hval : g' s = θ e (ψ s) * deriv ψ s := by
        refine hC.eq_of_mul_eq hξ (ξ.map_target hs.1) fun w => ?_
        have h1 := hs' w
        rw [covectorOfForm_apply hC (fun a b z hz _ => (hθ a b).2.2 z hz) e hse w,
          coordinateDifferential_change hC hξ (IsManifold.subset_maximalAtlas e.2)
            (ξ.map_target hs.1) hse, ξ.right_inv (show s ∈ ξ.target from hs.1), ← mul_assoc] at h1
        exact h1.symm
      show -1 / ((m : ℂ) + 1) * s ^ (-((m : ℤ) + 1)) * g' s = _
      simp only [p, hvψ s hs, hval, zpow_neg, show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by simp,
        zpow_natCast]
      ring
    have hres : TopologicalRecursion.residue (fun z => p z * θ e z) c =
        -1 / ((m : ℂ) + 1) * a.coeff m := by
      rw [← TopologicalRecursion.residue_comp_mul_deriv hψ hψ0 hψ' hm, hexp.residue_eq]
      have := HahnSeries.coeff_single_mul_add (r := (-1 / ((m : ℂ) + 1))) (x := a) (a := (m : ℤ))
        (b := -((m : ℤ) + 1))
      rwa [show (m : ℤ) + -((m : ℤ) + 1) = -1 by ring] at this
    obtain ⟨r, hr, -, hr'⟩ := ((hkθ θ hθ).and
      (TopologicalRecursion.hasCircleResidue_residue hm)).exists
    rw [hr', hres] at hr
    have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp
    refine mul_left_cancel₀ hI ?_
    rw [hr]
    ring
  set θ : atlas ℂ X → ℂ → ℂ := del F + h
  have hθtr : ∀ e' e'' : atlas ℂ X, ∀ z ∈ (e''.1.symm.trans e'.1).source, e''.1.symm z ≠ x →
      θ e'' z = θ e' ((e''.1.symm.trans e'.1) z) * deriv (e''.1.symm.trans e'.1) z :=
    fun e' e'' z hz hzx => del_add_transition hh e' e'' hz
      (hF e' _ (e'.1.map_source hz.2) fun h0 => hzx ((symm_transition e' e'' hz).symm.trans h0)).1
  set η : CovectorField X := covectorOfForm θ
  have hη : IsHolomorphicFormOn η {x}ᶜ :=
    isHolomorphicFormOn_covectorOfForm_del_add hC isOpen_compl_singleton hh hk hF
  obtain ⟨f, hf, hfη⟩ := hη ξ hξ
  -- near the point
  set φ : ℂ → ℂ := fun s => (ξ.symm ≫ₕ e.1) s
  have h0φ : (0 : ℂ) ∈ (ξ.symm ≫ₕ e.1).source :=
    ⟨hξx ▸ ξ.map_source hx, by
      show ξ.symm 0 ∈ e.1.source
      rw [← hξx, ξ.left_inv hx]; exact hxe⟩
  have hφd := differentiableOn_maximalAtlas_change hξ (IsManifold.subset_maximalAtlas e.2)
  have hφ0 : φ 0 = c := by
    show e.1 (ξ.symm 0) = c
    rw [← hξx, ξ.left_inv hx]
  have hWo : IsOpen (ball c (δ / 2)) := isOpen_ball
  set H : ℂ → ℂ := fun z => wirtinger g z + h e z
  have hHd : DifferentiableOn ℂ H (ball c (δ / 2)) := fun z hz => by
    have hzt : ball c (δ / 2) ⊆ e.1.target := fun w hw => (hball (closedBall_subset_closedBall
      (half_le_self hδ.le) (ball_subset_closedBall hw))).1
    exact ((differentiableAt_wirtinger_of_wirtingerBar_eq_conj hWo ((hk e e).1.mono hzt)
      (fun w hw => (hg w hw).1) (fun w hw => (hg w hw).2) hz).add ((hh e e).1.differentiableAt
        (e.1.open_target.mem_nhds (hzt hz)))).differentiableWithinAt
  have hcball : φ 0 ∈ ball c (δ / 2) := by
    rw [hφ0]
    exact mem_ball_self (half_pos hδ)
  have hφa : AnalyticAt ℂ φ 0 := hφd.analyticAt ((ξ.symm ≫ₕ e.1).open_source.mem_nhds h0φ)
  obtain ⟨a, ha, ha0⟩ := exists_isExpansionAtZero_of_analyticAt (F := fun s => H (φ s) * deriv φ s)
    (((hHd.analyticAt (hWo.mem_nhds hcball)).comp hφa).mul hφa.deriv)
  refine ⟨η, HahnSeries.single (-((m : ℤ) + 2)) 1 + a, f, hη, fun n hn => ?_, ?_, hfη,
    fun γ hγ hper hγx => ?_⟩
  · rw [HahnSeries.coeff_add, ha0 n hn, add_zero, HahnSeries.coeff_single]
    simp
  · refine ((isExpansionAtZero_monomial _ 1).add_series ha).of_eventuallyEq ?_
    have hnear : ∀ᶠ s in 𝓝 (0 : ℂ), s ∈ (ξ.symm ≫ₕ e.1).source ∧ φ s ∈ ball c (δ / 2) := by
      refine Filter.Eventually.and ((ξ.symm ≫ₕ e.1).open_source.mem_nhds h0φ) ?_
      exact
        (hφd.differentiableAt ((ξ.symm ≫ₕ e.1).open_source.mem_nhds h0φ)).continuousAt.eventually
        (hWo.mem_nhds hcball)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hnear.eventually_nhds,
      self_mem_nhdsWithin] with s hs (hs0 : s ≠ 0)
    obtain ⟨hs1, hs2⟩ := hs.self_of_nhds
    set y := ξ.symm s
    have hy : y ∈ ξ.source := ξ.map_target hs1.1
    have hye : y ∈ e.1.source := hs1.2
    have hyx : y ≠ x := fun hyx => hs0 (by
      rw [← ξ.right_inv (show s ∈ ξ.target from hs1.1)]; exact (congrArg ξ hyx).trans hξx)
    have hval : f s = θ e (φ s) * deriv φ s := by
      refine hC.eq_of_mul_eq hξ hy fun w => ?_
      have h1 := hfη y ⟨hy, hyx⟩ w
      rw [covectorOfForm_apply hC (fun a b z hz hzy => hθtr a b z hz (hzy ▸ hyx)) e hye w,
        coordinateDifferential_change hC hξ (IsManifold.subset_maximalAtlas e.2) hy hye,
        ξ.right_inv (show s ∈ ξ.target from hs1.1), ← mul_assoc] at h1
      exact h1.symm
    rw [hval]
    have hφdiff : DifferentiableAt ℂ φ s :=
      hφd.differentiableAt ((ξ.symm ≫ₕ e.1).open_source.mem_nhds hs1)
    have hφc : φ s ≠ c := fun h' => hyx (by
      rw [show y = e.1.symm (φ s) from (e.1.left_inv hye).symm, h', hec])
    have hpO : φ s ∈ O := ⟨hball (closedBall_subset_closedBall (half_le_self hδ.le)
      (ball_subset_closedBall hs2)), hφc⟩
    have hpd : DifferentiableAt ℂ p (φ s) := hp.differentiableAt (hO.mem_nhds hpO)
    -- `∂` of the potential
    have hdel : θ e (φ s) = deriv p (φ s) + H (φ s) := by
      have hev : F ∘ e.1.symm =ᶠ[𝓝 (φ s)] fun w => p w + g w := by
        filter_upwards [hWo.mem_nhds hs2] with w hw
        exact hFg w hw
      simp only [θ, Pi.add_apply, del, indicator_of_mem (show φ s ∈ e.1.target from
        e.1.map_source hye), (wirtinger_congr hev).1,
        (wirtinger_add (hpd.restrictScalars ℝ) (hg _ hs2).1).1,
        (wirtinger_of_differentiableAt hpd).1, H]
      ring
    have hpφ : (fun w => p (φ w)) =ᶠ[𝓝 s] fun w => (w ^ (m + 1))⁻¹ * (-1 / ((m : ℂ) + 1)) := by
      filter_upwards [(ξ.symm ≫ₕ e.1).open_source.mem_nhds hs1] with w hw
      show (v (φ w) ^ (m + 1))⁻¹ * _ = _
      rw [show v (φ w) = w by
        show ξ (e.1.symm (e.1 (ξ.symm w))) = w
        rw [e.1.left_inv (show ξ.symm w ∈ e.1.source from hw.2),
          ξ.right_inv (show w ∈ ξ.target from hw.1)]]
    have hder : deriv p (φ s) * deriv φ s = s ^ (-((m : ℤ) + 2)) := by
      rw [← deriv_comp s hpd hφdiff, show p ∘ φ = fun w => p (φ w) from rfl, hpφ.deriv_eq]
      have h1 : HasDerivAt (fun w : ℂ => (w ^ (m + 1))⁻¹ * (-1 / ((m : ℂ) + 1)))
          (-(((m + 1 : ℕ) : ℂ) * s ^ (m + 1 - 1)) / (s ^ (m + 1)) ^ 2 * (-1 / ((m : ℂ) + 1))) s :=
        ((hasDerivAt_pow (m + 1) s).inv (pow_ne_zero _ hs0)).mul_const _
      rw [h1.deriv, zpow_neg, show ((m : ℤ) + 2) = ((m + 2 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast]
      have hm : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
      push_cast
      field_simp
      ring
    rw [hdel, add_mul, hder]
    simp [Pi.add_apply]
  · exact pathIntegral_covectorOfForm_del_add hC hs isOpen_compl_singleton hh hk hF hγ hper hγx

end FarTopology.ConformalBlocks

end
