/-
Surfaces stretched along a band.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.NearlyWithin
import Canon.Lemmas.StableMappingClass.Recon.Connected.Band
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Stretching along a band

A band of a harmonic map to the circle is replaced by one which is longer by `s`: the coordinates
of its discs are followed by a diffeomorphism of the line in the real part, which is a translation
outside the core, so the changes of coordinates stay holomorphic.  The identity between two
stretched surfaces has small dilatation when their parameters are close.

## Main definitions

* `StableMappingClass.Recon.Band.Stretched`: the stretched surface, with the space of the surface.

## Main results

* `StableMappingClass.Recon.Band.mdifferentiable_toStretched_zero`: nothing is stretched at zero.
* `StableMappingClass.Recon.Band.exists_hasDilatationLE_stretched`: continuity in the parameter.
-/

open Bruschlinsky Set Function Metric Filter Topology StableMappingClass.Moduli
open scoped Manifold ContDiff NNReal Complex

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

namespace Band

variable (B : Band X) (s : ℝ≥0)

/-- The step from `0` to `1` across the core of the band. -/
def step (t : ℝ) : ℝ := Real.smoothTransition ((t + B.width / 2) / B.width)

/-- The step is smooth. -/
theorem contDiff_step : ContDiff ℝ 1 B.step :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)

/-- The step is `0` before the core. -/
theorem step_of_le {t : ℝ} (h : t ≤ -(B.width / 2)) : B.step t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) B.width_pos.le)

/-- The step is `1` after the core. -/
theorem step_of_ge {t : ℝ} (h : B.width / 2 ≤ t) : B.step t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div B.width_pos).2 (by linarith))

/-- The step is monotone. -/
theorem monotone_step : Monotone B.step := fun _ _ hab =>
  Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (add_le_add_left hab _) B.width_pos.le)

/-- The derivative of the step is bounded. -/
theorem exists_abs_deriv_step_le : ∃ M, ∀ t, |deriv B.step t| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -B.width) (b := B.width)).exists_bound_of_continuousOn
    (B.contDiff_step.continuous_deriv le_rfl).continuousOn
  refine ⟨max M 0, fun t => ?_⟩
  by_cases ht : t ∈ Icc (-B.width) B.width
  · exact (hM t ht).trans (le_max_left _ _)
  · refine le_trans (le_of_eq ?_) (le_max_right _ _)
    rw [abs_eq_zero]
    have hδ := B.width_pos
    rcases not_and_or.1 ht with h | h
    · have he : B.step =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds (show t < -(B.width / 2) by linarith [not_le.1 h])] with u hu
        exact B.step_of_le (le_of_lt hu)
      rw [he.deriv_eq, deriv_const]
    · have he : B.step =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (show B.width / 2 < t by linarith [not_le.1 h])] with u hu
        exact B.step_of_ge (le_of_lt hu)
      rw [he.deriv_eq, deriv_const]

/-- The stretching of the line. -/
def stretchFun (t : ℝ) : ℝ := t + s * B.step t

/-- The stretching is smooth. -/
theorem contDiff_stretchFun : ContDiff ℝ 1 (B.stretchFun s) :=
  contDiff_id.add (contDiff_const.mul B.contDiff_step)

/-- The derivative of the stretching. -/
theorem hasDerivAt_stretchFun (t : ℝ) :
    HasDerivAt (B.stretchFun s) (1 + s * deriv B.step t) t :=
  (hasDerivAt_id' t).add
    ((B.contDiff_step.differentiable one_ne_zero t).hasDerivAt.const_mul _)

/-- The derivative of the stretching is at least one. -/
theorem one_le_deriv_stretchFun (t : ℝ) : 1 ≤ 1 + (s : ℝ) * deriv B.step t :=
  le_add_of_nonneg_right (mul_nonneg s.2 B.monotone_step.deriv_nonneg)

/-- The stretching of the line as a homeomorphism. -/
def stretch : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (B.stretchFun s)
    (fun _ _ hab => add_lt_add_of_lt_of_le hab
      (mul_le_mul_of_nonneg_left (B.monotone_step hab.le) s.2))
    ((B.contDiff_stretchFun s).continuous.surjective
      (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (mul_nonneg s.2
        (Real.smoothTransition.nonneg _))) tendsto_id)
      (tendsto_atBot_mono (fun t => add_le_add_right (mul_le_of_le_one_right s.2
        (Real.smoothTransition.le_one _)) t)
        (tendsto_id.atBot_add tendsto_const_nhds)))).toHomeomorph

/-- The stretching is the function. -/
theorem stretch_apply (t : ℝ) : B.stretch s t = t + s * B.step t :=
  rfl

/-- The inverse stretching is smooth. -/
theorem contDiff_stretch_symm : ContDiff ℝ 1 (B.stretch s).symm :=
  (B.stretch s).contDiff_symm_deriv
    (fun t => (zero_lt_one.trans_le (B.one_le_deriv_stretchFun s t)).ne')
    (B.hasDerivAt_stretchFun s) (B.contDiff_stretchFun s)

/-- The derivative of the inverse stretching. -/
theorem hasDerivAt_stretch_symm (u : ℝ) :
    HasDerivAt (B.stretch s).symm (1 + s * deriv B.step ((B.stretch s).symm u))⁻¹ u :=
  (B.hasDerivAt_stretchFun s _).of_local_left_inverse (B.stretch s).symm.continuous.continuousAt
    (zero_lt_one.trans_le (B.one_le_deriv_stretchFun s _)).ne'
    (Eventually.of_forall (B.stretch s).apply_symm_apply)

/-- The stretching of the plane in the real part. -/
def stretchPlane : ℂ ≃ₜ ℂ where
  toFun z := B.stretch s z.re + z.im * Complex.I
  invFun z := (B.stretch s).symm z.re + z.im * Complex.I
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The real part of a stretched point. -/
theorem stretchPlane_re (z : ℂ) : (B.stretchPlane s z).re = B.stretch s z.re := by
  simp [stretchPlane]

/-- The imaginary part of a stretched point. -/
theorem stretchPlane_im (z : ℂ) : (B.stretchPlane s z).im = z.im := by
  simp [stretchPlane]

/-- Off the core the stretching is a translation. -/
theorem stretchPlane_eventually {z : ℂ} (hz : z.re ∉ Icc (-(B.width / 2)) (B.width / 2)) :
    ∃ c : ℝ, B.stretchPlane s =ᶠ[𝓝 z] fun u => u + c := by
  rcases not_and_or.1 hz with h | h
  · refine ⟨0, ?_⟩
    filter_upwards [(Complex.continuous_re.continuousAt).eventually
      (Iio_mem_nhds (not_le.1 h))] with u hu
    refine Complex.ext ?_ ?_
    · simp [stretchPlane_re, stretch_apply, B.step_of_le (le_of_lt hu)]
    · simp [stretchPlane_im]
  · refine ⟨s, ?_⟩
    filter_upwards [(Complex.continuous_re.continuousAt).eventually
      (Ioi_mem_nhds (not_le.1 h))] with u hu
    refine Complex.ext ?_ ?_
    · simp [stretchPlane_re, stretch_apply, B.step_of_ge (le_of_lt hu)]
    · simp [stretchPlane_im]

/-- Off the core the inverse stretching is a translation. -/
theorem stretchPlane_symm_eventually {z : ℂ}
    (hz : ((B.stretchPlane s).symm z).re ∉ Icc (-(B.width / 2)) (B.width / 2)) :
    ∃ c : ℝ, (B.stretchPlane s).symm =ᶠ[𝓝 z] fun u => u - c := by
  obtain ⟨c, hc⟩ := B.stretchPlane_eventually s hz
  refine ⟨c, ?_⟩
  filter_upwards [(B.stretchPlane s).symm.continuous.continuousAt.eventually hc] with u hu
  rw [(B.stretchPlane s).apply_symm_apply] at hu
  linear_combination -hu

/-- The core of the band. -/
def core : Set X := B.toMap ⁻¹' (Circle.exp '' Icc (-(B.width / 2)) (B.width / 2))

/-- The core is closed. -/
theorem isClosed_core : IsClosed B.core :=
  (isCompact_Icc.image Circle.exp.continuous).isClosed.preimage B.toMap.continuous

/-- The core is read in the coordinates. -/
theorem mem_core_iff {i : Fin B.card} {x : X} (hx : x ∈ (B.coord i).source) :
    x ∈ B.core ↔ (B.coord i x).re ∈ Icc (-(B.width / 2)) (B.width / 2) := by
  have hb : B.coord i x ∈ ball (0 : ℂ) B.radius := B.target_eq i ▸ (B.coord i).map_source hx
  have hre : |(B.coord i x).re| < 1 :=
    ((Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 hb)).trans B.radius_lt
  rw [core, mem_preimage, B.map_eq i x hx]
  refine ⟨fun ⟨t, ht, he⟩ => ?_, fun h => mem_image_of_mem _ h⟩
  have h1 : B.width ≤ 1 / 4 := by linarith [B.width_le, B.radius_lt]
  have := Circle.exp_injOn_Icc (a := -1) (b := 1) (by linarith [Real.pi_gt_three])
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
    ⟨(abs_lt.1 hre).1.le, (abs_lt.1 hre).2.le⟩ he
  rwa [← this]

/-- The coordinates cover the core. -/
theorem exists_mem_source_of_mem_core {x : X} (hx : x ∈ B.core) :
    ∃ i, x ∈ (B.coord i).source := by
  obtain ⟨t, ht, he⟩ := hx
  obtain ⟨i, hi, -⟩ := B.exists_mem_source x t
    ⟨by linarith [ht.1, B.width_pos], by linarith [ht.2, B.width_pos]⟩ he.symm
  exact ⟨i, hi⟩

/-- The stretched surface. -/
def Stretched (_B : Band X) (_s : ℝ≥0) : Type := X

/-- The topology of the stretched surface is that of the surface. -/
instance : TopologicalSpace (B.Stretched s) := inferInstanceAs (TopologicalSpace X)

/-- The identity onto the stretched surface. -/
def toStretched : X ≃ₜ B.Stretched s := Homeomorph.refl X

instance [CompactSpace X] : CompactSpace (B.Stretched s) := inferInstanceAs (CompactSpace X)

instance [ConnectedSpace X] : ConnectedSpace (B.Stretched s) := inferInstanceAs (ConnectedSpace X)

/-- A stretched coordinate of a disc. -/
def stretchedCoord (i : Fin B.card) : OpenPartialHomeomorph (B.Stretched s) ℂ :=
  (B.coord i).trans (B.stretchPlane s).toOpenPartialHomeomorph

/-- An old coordinate off the core. -/
def offCore (e : OpenPartialHomeomorph X ℂ) : OpenPartialHomeomorph (B.Stretched s) ℂ :=
  e.restrOpen B.coreᶜ B.isClosed_core.isOpen_compl

open scoped Classical in
/-- The atlas of the stretched surface. -/
instance : ChartedSpace ℂ (B.Stretched s) where
  atlas := range (B.stretchedCoord s) ∪ B.offCore s '' atlas ℂ X
  chartAt x :=
    if h : x ∈ B.core then B.stretchedCoord s (B.exists_mem_source_of_mem_core h).choose
    else B.offCore s (chartAt ℂ (show X from x))
  mem_chart_source x := by
    split_ifs with h
    · exact ⟨(B.exists_mem_source_of_mem_core h).choose_spec, trivial⟩
    · exact ⟨mem_chart_source ℂ (show X from x), h⟩
  chart_mem_atlas x := by
    split_ifs with h
    · exact Or.inl (mem_range_self _)
    · exact Or.inr (mem_image_of_mem _ (chart_mem_atlas ℂ (show X from x)))

/-- The chart at a point of the core. -/
theorem chartAt_of_mem {x : X} (h : x ∈ B.core) :
    chartAt ℂ (B.toStretched s x) =
      B.stretchedCoord s (B.exists_mem_source_of_mem_core h).choose :=
  dif_pos h

/-- The chart at a point off the core. -/
theorem chartAt_of_notMem {x : X} (h : x ∉ B.core) :
    chartAt ℂ (B.toStretched s x) = B.offCore s (chartAt ℂ x) :=
  dif_neg h

variable [RiemannSurface X]

/-- A holomorphic map whose real part is that of the argument is locally a translation. -/
theorem eventually_eq_add_of_re_eq {f : ℂ → ℂ} {z : ℂ} (hf : ∀ᶠ u in 𝓝 z, DifferentiableAt ℂ f u)
    (hre : ∀ᶠ u in 𝓝 z, (f u).re = u.re) : f =ᶠ[𝓝 z] fun u => u + (f z - z) := by
  have ha : AnalyticAt ℂ (fun u => f u - u) z :=
    Complex.analyticAt_iff_eventually_differentiableAt.2
      (hf.mono fun u hu => hu.sub differentiableAt_id)
  rcases ha.eventually_constant_or_nhds_le_map_nhds with h | h
  · filter_upwards [h] with u hu
    linear_combination hu
  · exfalso
    have h0 : ∀ᶠ w in 𝓝 (f z - z), w.re = 0 := h (hre.mono fun u hu => by simp [hu])
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 h0
    have h1 := hball (f z - z) (mem_ball_self hρ)
    have h2 := hball (f z - z + (ρ / 2 : ℝ)) (by simp [dist_eq_norm, abs_of_pos hρ]; linarith)
    rw [Complex.add_re, Complex.ofReal_re] at h2
    linarith

/-- The changes of coordinates are holomorphic. -/
theorem differentiableAt_change {e e' : OpenPartialHomeomorph (B.Stretched s) ℂ}
    (he : e ∈ atlas ℂ (B.Stretched s)) (he' : e' ∈ atlas ℂ (B.Stretched s)) {w : ℂ}
    (hw : w ∈ (e.symm ≫ₕ e').source) : DifferentiableAt ℂ (e.symm ≫ₕ e') w := by
  have hold : ∀ e₀ ∈ atlas ℂ X, e₀.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) := fun e₀ h =>
    mdifferentiable_of_mem_atlas h
  have hcomp : ∀ e₀ e₁ : OpenPartialHomeomorph X ℂ, e₀.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) →
      e₁.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) → ∀ z ∈ e₀.target, e₀.symm z ∈ e₁.source →
      DifferentiableAt ℂ (e₁ ∘ e₀.symm) z := fun e₀ e₁ h₀ h₁ z hz hz' =>
    mdifferentiableAt_iff_differentiableAt.1
      ((h₁.mdifferentiableAt hz').comp z (h₀.mdifferentiableAt_symm hz))
  rcases he with ⟨i, rfl⟩ | ⟨e₀, he₀, rfl⟩ <;> rcases he' with ⟨j, rfl⟩ | ⟨e₁, he₁, rfl⟩
  · obtain ⟨⟨-, hz⟩, hz', -⟩ := hw
    set z := (B.stretchPlane s).symm w
    change z ∈ (B.coord i).target at hz
    change (B.coord i).symm z ∈ (B.coord j).source at hz'
    set f := B.coord j ∘ (B.coord i).symm
    have hev : ∀ᶠ u in 𝓝 z, u ∈ (B.coord i).target ∧ (B.coord i).symm u ∈ (B.coord j).source :=
      ((B.coord i).isOpen_inter_preimage_symm (B.coord j).open_source).mem_nhds ⟨hz, hz'⟩
    have hf : f =ᶠ[𝓝 z] fun u => u + (f z - z) := by
      refine eventually_eq_add_of_re_eq (hev.mono fun u hu => hcomp _ _
        (B.mdifferentiable_coord i) (B.mdifferentiable_coord j) u hu.1 hu.2) (hev.mono ?_)
      rintro u ⟨hu, hu'⟩
      have h1 := B.map_eq i _ ((B.coord i).map_target hu)
      rw [B.map_eq j _ hu', (B.coord i).right_inv hu] at h1
      have hb : ∀ {k} {y}, y ∈ (B.coord k).target → y.re ∈ Icc (-1 : ℝ) 1 := fun {k y} hy => by
        rw [B.target_eq, mem_ball_zero_iff] at hy
        exact abs_le.1 (((Complex.abs_re_le_norm y).trans hy.le).trans B.radius_lt.le)
      exact Circle.exp_injOn_Icc (by linarith [Real.pi_gt_three])
        (hb ((B.coord j).map_source hu')) (hb hu) h1
    have him : (f z - z).re = 0 := by
      obtain ⟨u, hu, hu'⟩ := (hf.and hev).exists
      have h1 := B.map_eq i _ ((B.coord i).map_target hz)
      rw [B.map_eq j _ hz', (B.coord i).right_inv hz] at h1
      have hb : ∀ {k} {y}, y ∈ (B.coord k).target → y.re ∈ Icc (-1 : ℝ) 1 := fun {k y} hy => by
        rw [B.target_eq, mem_ball_zero_iff] at hy
        exact abs_le.1 (((Complex.abs_re_le_norm y).trans hy.le).trans B.radius_lt.le)
      rw [Complex.sub_re, sub_eq_zero]
      exact Circle.exp_injOn_Icc (by linarith [Real.pi_gt_three])
        (hb ((B.coord j).map_source hz')) (hb hz) h1
    refine DifferentiableAt.congr_of_eventuallyEq
      (f := fun u => u + (f z - z)) (differentiableAt_id.add_const _) ?_
    filter_upwards [(B.stretchPlane s).symm.continuous.continuousAt.eventually hf] with u hu
    change B.stretchPlane s (f ((B.stretchPlane s).symm u)) = _
    rw [hu]
    refine Complex.ext ?_ ?_
    · rw [B.stretchPlane_re, Complex.add_re, Complex.add_re, him, add_zero, add_zero,
        ← B.stretchPlane_re, Homeomorph.apply_symm_apply]
    · rw [B.stretchPlane_im, Complex.add_im, Complex.add_im, ← B.stretchPlane_im s,
        Homeomorph.apply_symm_apply]
  · obtain ⟨⟨-, hz⟩, hz', hoff⟩ := hw
    set z := (B.stretchPlane s).symm w
    change z ∈ (B.coord i).target at hz
    change (B.coord i).symm z ∈ e₁.source at hz'
    change (B.coord i).symm z ∈ B.coreᶜ at hoff
    rw [mem_compl_iff, B.mem_core_iff ((B.coord i).map_target hz),
      (B.coord i).right_inv hz] at hoff
    obtain ⟨c, hc⟩ := B.stretchPlane_symm_eventually s hoff
    refine DifferentiableAt.congr_of_eventuallyEq (f := e₁ ∘ (B.coord i).symm ∘ fun u => u - c)
      (DifferentiableAt.comp (g := e₁ ∘ (B.coord i).symm) w ?_ (differentiableAt_id.sub_const _)) ?_
    · rw [← hc.eq_of_nhds]
      exact hcomp _ _ (B.mdifferentiable_coord i) (hold e₁ he₁) z hz hz'
    · filter_upwards [hc] with u hu
      exact congrArg (fun v => e₁ ((B.coord i).symm v)) hu
  · obtain ⟨⟨hz, hoff⟩, hz', -⟩ := hw
    change e₀.symm w ∈ (B.coord j).source at hz'
    change e₀.symm w ∈ B.coreᶜ at hoff
    rw [mem_compl_iff, B.mem_core_iff hz'] at hoff
    obtain ⟨c, hc⟩ := B.stretchPlane_eventually s hoff
    have hd := hcomp _ _ (hold e₀ he₀) (B.mdifferentiable_coord j) w hz hz'
    refine DifferentiableAt.congr_of_eventuallyEq
      (f := fun u => (B.coord j ∘ e₀.symm) u + c) (hd.add_const _) ?_
    exact hd.continuousAt.eventually hc
  · obtain ⟨⟨hz, -⟩, hz', -⟩ := hw
    exact hcomp _ _ (hold e₀ he₀) (hold e₁ he₁) w hz hz'

instance : RiemannSurface (B.Stretched s) where
  toIsManifold := isManifold_of_contDiffOn 𝓘(ℂ) ω (B.Stretched s) fun e e' he he' => by
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
      preimage_id, id_comp, comp_id]
    exact DifferentiableOn.contDiffOn
      (fun w hw => (B.differentiableAt_change s he he' hw).differentiableWithinAt)
      (e.symm ≫ₕ e').open_source
  toT2Space := inferInstanceAs (T2Space X)

/-- The identity from the surface is holomorphic when nothing is stretched. -/
theorem mdifferentiable_toStretched_zero :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (B.toStretched 0) := by
  intro x
  have hmem : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  rw [mdifferentiableAt_iff]
  refine ⟨(B.toStretched 0).continuous.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, mfld_simps,
    differentiableWithinAt_univ]
  by_cases h : x ∈ B.core
  · rw [B.chartAt_of_mem 0 h]
    set i := (B.exists_mem_source_of_mem_core h).choose
    have hi := (B.exists_mem_source_of_mem_core h).choose_spec
    refine DifferentiableAt.congr_of_eventuallyEq (mdifferentiableAt_iff_differentiableAt.1
      (((B.mdifferentiable_coord i).mdifferentiableAt (by simpa using hi)).comp _
        ((mdifferentiable_of_mem_atlas (chart_mem_atlas ℂ x)).mdifferentiableAt_symm
          (mem_chart_target ℂ x)))) (Eventually.of_forall fun u => ?_)
    change B.stretchPlane 0 (B.coord i ((chartAt ℂ x).symm u)) = B.coord i ((chartAt ℂ x).symm u)
    refine Complex.ext ?_ ?_
    · simp [stretchPlane_re, stretch_apply]
    · simp [stretchPlane_im]
  · rw [B.chartAt_of_notMem 0 h]
    refine DifferentiableAt.congr_of_eventuallyEq differentiableAt_id ?_
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)] with u hu
    exact (chartAt ℂ x).right_inv hu

/-- The identity between stretched surfaces. -/
def restretch (s s' : ℝ≥0) : B.Stretched s ≃ₜ B.Stretched s' := Homeomorph.refl X

omit [RiemannSurface X] in
/-- **The identity between stretched surfaces** is continuously differentiable, with dilatation
small for close parameters. -/
theorem exists_hasDilatationLE_stretched :
    ∃ M : ℝ, ∀ s s' : ℝ≥0, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (B.restretch s s') ∧
      HasDilatationLE (B.restretch s s') univ (|(s' : ℝ) - s| * M) := by
  obtain ⟨M, hM⟩ := B.exists_abs_deriv_step_le
  refine ⟨M, fun s s' => ?_⟩
  have hloc : ∀ x : B.Stretched s, ∃ (F : ℂ → ℂ) (k : ℝ), 0 < k ∧
      |k - 1| ≤ |(s' : ℝ) - s| * M ∧ ContDiffAt ℝ 1 F (chartAt ℂ x x) ∧
      writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) x (B.restretch s s') =ᶠ[𝓝 (chartAt ℂ x x)] F ∧
      ∀ v : ℂ, fderiv ℝ F (chartAt ℂ x x) v = (k * v.re : ℝ) + v.im * Complex.I := by
    intro x
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, mfld_simps]
    by_cases h : x ∈ B.core
    · rw [show chartAt ℂ x = _ from B.chartAt_of_mem s h,
        show chartAt ℂ (B.restretch s s' x) = _ from B.chartAt_of_mem s' h]
      set i := (B.exists_mem_source_of_mem_core h).choose
      have hi : x ∈ (B.stretchedCoord s i).source :=
        ⟨(B.exists_mem_source_of_mem_core h).choose_spec, trivial⟩
      set w := B.stretchedCoord s i x
      set t := (B.stretch s).symm w.re
      set k := (1 + (s' : ℝ) * deriv B.step t) / (1 + s * deriv B.step t) with hk
      have h1 := B.one_le_deriv_stretchFun s t
      have h2 := B.one_le_deriv_stretchFun s' t
      have hg : HasDerivAt (fun u => B.stretch s' ((B.stretch s).symm u)) k w.re :=
        (B.hasDerivAt_stretchFun s' t).comp w.re (B.hasDerivAt_stretch_symm s w.re)
      refine ⟨fun z => ((B.stretch s' ((B.stretch s).symm z.re) : ℝ) : ℂ) + z.im * Complex.I, k,
        div_pos (by linarith) (by linarith), ?_, ?_, ?_, fun v => ?_⟩
      · rw [hk, div_sub_one (by linarith), add_sub_add_left_eq_sub, ← sub_mul, abs_div, abs_mul]
        refine (div_le_self (by positivity) ?_).trans
          (mul_le_mul_of_nonneg_left (hM t) (abs_nonneg _))
        rwa [abs_of_pos (by linarith)]
      · exact ((Complex.ofRealCLM.contDiff.comp (((B.contDiff_stretchFun s').comp
          (B.contDiff_stretch_symm s)).comp Complex.reCLM.contDiff)).add
          ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul
            contDiff_const)).contDiffAt
      · filter_upwards [(B.stretchedCoord s i).open_target.mem_nhds
          ((B.stretchedCoord s i).map_source hi)] with z hz
        change B.stretchPlane s' (B.coord i ((B.coord i).symm ((B.stretchPlane s).symm z))) = _
        rw [(B.coord i).right_inv (show (B.stretchPlane s).symm z ∈ (B.coord i).target from hz.2)]
        simp [stretchPlane]
      · have hd := (Complex.ofRealCLM.hasFDerivAt.comp w
          (hg.hasFDerivAt.comp w Complex.reCLM.hasFDerivAt)).add
          ((Complex.ofRealCLM.hasFDerivAt.comp w Complex.imCLM.hasFDerivAt).mul_const Complex.I)
        erw [hd.fderiv]
        simp [mul_comm]
    · rw [show chartAt ℂ x = _ from B.chartAt_of_notMem s h,
        show chartAt ℂ (B.restretch s s' x) = _ from B.chartAt_of_notMem s' h]
      refine ⟨id, 1, one_pos, ?_, contDiffAt_id, ?_, fun v => ?_⟩
      · rw [sub_self, abs_zero]
        exact mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hM 0))
      · filter_upwards [(B.offCore s (chartAt ℂ (show X from x))).open_target.mem_nhds
          ((B.offCore s _).map_source ⟨mem_chart_source ℂ (show X from x), h⟩)] with z hz
        exact (chartAt ℂ (show X from x)).right_inv hz.1
      · rw [fderiv_id]
        simp
  refine ⟨fun x => ?_, fun x _ L hL => ?_⟩
  · obtain ⟨F, k, -, -, hF, hev, -⟩ := hloc x
    rw [contMDiffAt_iff]
    refine ⟨(B.restretch s s').continuous.continuousAt, ?_⟩
    exact (hF.congr_of_eventuallyEq hev).contDiffWithinAt
  · obtain ⟨F, k, hk, hkM, hF, hev, hv⟩ := hloc x
    have hd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (B.restretch s s') x
        (fderiv ℝ F (chartAt ℂ x x)) :=
      ⟨(B.restretch s s').continuous.continuousAt,
        (((hF.differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq hev
          ).hasFDerivWithinAt⟩
    obtain rfl : L = fderiv ℝ F (chartAt ℂ x x) := hL.trans hd.mfderiv
    refine ⟨⟨fun u v huv => ?_, fun v => ⟨((v.re / k : ℝ) : ℂ) + v.im * Complex.I, ?_⟩⟩, ?_⟩
    · rw [hv, hv] at huv
      have hre := congrArg Complex.re huv
      have him := congrArg Complex.im huv
      simp at hre him
      exact Complex.ext (hre.resolve_right hk.ne') him
    · rw [hv]
      refine Complex.ext ?_ ?_
      · simp [mul_div_cancel₀ _ hk.ne']
      · simp
    · rw [hv, hv]
      have h1 : ‖((k * (1 : ℂ).re : ℝ) : ℂ) + (1 : ℂ).im * Complex.I +
          Complex.I * (((k * Complex.I.re : ℝ) : ℂ) + Complex.I.im * Complex.I)‖ = |k - 1| := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real]
        refine congrArg (fun u : ℂ => ‖u‖) (Complex.ext ?_ ?_) <;> simp [sub_eq_add_neg]
      have h2 : ‖((k * (1 : ℂ).re : ℝ) : ℂ) + (1 : ℂ).im * Complex.I -
          Complex.I * (((k * Complex.I.re : ℝ) : ℂ) + Complex.I.im * Complex.I)‖ = k + 1 := by
        rw [← abs_of_pos (add_pos hk one_pos), ← Real.norm_eq_abs, ← Complex.norm_real]
        refine congrArg (fun u : ℂ => ‖u‖) (Complex.ext ?_ ?_) <;> simp
      rw [h1, h2]
      exact hkM.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hkM) (by linarith))

end Band

end StableMappingClass.Recon
