/-
Smooth parametrisations of circles which are straight in charts.
-/
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Smooth parametrisations of straight circles

A topologically embedded circle of a smooth surface which is, near each of its points, contained
in the real axis of a smooth chart is the image of a smooth embedding of the circle.

The real parts of the charts are local coordinates of the circle, related by smooth increasing
changes.  A sum of periodic smooth steps in these coordinates is a function on the line with
positive derivative in each coordinate, and the parametrisation runs along its inverse.

## Main results

* `Surface.exists_isSmoothEmbedding_range_eq`: the parametrisation.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The point of a circle at an angle. -/
private def lift (a : Circle → X) (s : ℝ) : X :=
  a (Circle.exp s)

/-- The real coordinate of a circle in a chart. -/
private def coord (a : Circle → X) (φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞) (s : ℝ) : ℝ :=
  (φ (lift a s)).re

/-- The chart contains an interval about `s₀` in the real axis, with increasing coordinate. -/
private def IsCoord (a : Circle → X) (φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞)
    (s₀ : ℝ) : Prop :=
  ∃ δ > 0, (∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), lift a s ∈ φ.source ∧ (φ (lift a s)).im = 0) ∧
    StrictMonoOn (coord a φ) (Ioo (s₀ - δ) (s₀ + δ))

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
private theorem lift_add_int_mul (a : Circle → X) (s : ℝ) (m : ℤ) :
    lift a (s + m * (2 * π)) = lift a s := by
  unfold lift
  rw [Circle.exp_eq_exp.2 ⟨m, rfl⟩]

private theorem IsCoord.add_int_mul {a : Circle → X}
    {φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞} {s₀ : ℝ} (h : IsCoord a φ s₀) (m : ℤ) :
    IsCoord a φ (s₀ + m * (2 * π)) := by
  obtain ⟨δ, hδ, hm, hmono⟩ := h
  have hl : ∀ s, lift a (s - m * (2 * π)) = lift a s := fun s => by
    rw [← lift_add_int_mul a (s - m * (2 * π)) m, sub_add_cancel]
  refine ⟨δ, hδ, fun s hs => ?_, fun s hs t ht hst => ?_⟩
  · have := hm (s - m * (2 * π)) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rwa [hl] at this
  · have := hmono (a := s - m * (2 * π)) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      (b := t - m * (2 * π)) ⟨by linarith [ht.1], by linarith [ht.2]⟩ (sub_lt_sub_right hst _)
    simpa only [coord, hl] using this

variable {a : Circle → X} {φ ψ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞} {s₀ : ℝ}

private theorem IsCoord.mem_source (h : IsCoord a φ s₀) : lift a s₀ ∈ φ.source := by
  obtain ⟨δ, hδ, hm, -⟩ := h
  exact (hm s₀ ⟨by linarith, lt_add_of_pos_right _ hδ⟩).1

private theorem IsCoord.apply_eq (h : IsCoord a φ s₀) :
    φ (lift a s₀) = (coord a φ s₀ : ℂ) := by
  obtain ⟨δ, hδ, hm, -⟩ := h
  apply Complex.ext <;> simp [coord, (hm s₀ ⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩).2]

private theorem IsCoord.eventually (h : IsCoord a φ s₀) : ∀ᶠ s in 𝓝 s₀, IsCoord a φ s := by
  obtain ⟨δ, hδ, hm, hmono⟩ := h
  filter_upwards [Ioo_mem_nhds (show s₀ - δ / 2 < s₀ by linarith)
    (show s₀ < s₀ + δ / 2 from lt_add_of_pos_right _ (div_pos hδ zero_lt_two))] with s hs
  have hsub : Ioo (s - δ / 2) (s + δ / 2) ⊆ Ioo (s₀ - δ) (s₀ + δ) := fun u hu =>
    ⟨by linarith [hu.1, hs.1], by linarith [hu.2, hs.2]⟩
  exact ⟨δ / 2, div_pos hδ zero_lt_two, fun u hu => hm u (hsub hu), hmono.mono hsub⟩

private theorem IsCoord.continuousAt (ha : Continuous a) (h : IsCoord a φ s₀) :
    ContinuousAt (coord a φ) s₀ :=
  Complex.continuous_re.continuousAt.comp
    ((φ.contMDiffOn_toFun.continuousOn.continuousAt (φ.open_source.mem_nhds h.mem_source)).comp
      (show ContinuousAt (lift a) s₀ from (ha.comp Circle.exp.continuous).continuousAt))

/-- A smooth change between two coordinates of the same point. -/
private theorem IsCoord.exists_change (h : IsCoord a φ s₀)
    (hs : lift a s₀ ∈ ψ.source) :
    ∃ τ : ℝ → ℝ, ContDiffAt ℝ ∞ τ (coord a φ s₀) ∧
      coord a ψ =ᶠ[𝓝 s₀] τ ∘ coord a φ := by
  refine ⟨fun x => (ψ (φ.symm (x : ℂ))).re, ?_, ?_⟩
  · have hsy : φ.symm (φ (lift a s₀)) = lift a s₀ := φ.left_inv' h.mem_source
    have htgt : φ (lift a s₀) ∈ φ.target := φ.map_source' h.mem_source
    rw [h.apply_eq] at htgt hsy
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm (coord a φ s₀ : ℂ) :=
      φ.symm.contMDiffOn_toFun.contMDiffAt (φ.open_target.mem_nhds htgt)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ (φ.symm (coord a φ s₀ : ℂ)) :=
      ψ.contMDiffOn_toFun.contMDiffAt (ψ.open_source.mem_nhds (by rw [hsy]; exact hs))
    exact Complex.reCLM.contDiff.contDiffAt.comp (coord a φ s₀)
      ((contMDiffAt_iff_contDiffAt.1 (h2.comp (coord a φ s₀ : ℂ) h1)).comp (coord a φ s₀)
        Complex.ofRealCLM.contDiff.contDiffAt)
  · filter_upwards [h.eventually] with s hs'
    show _ = (ψ (φ.symm (coord a φ s : ℂ))).re
    rw [← hs'.apply_eq, show φ.symm (φ (lift a s)) = lift a s from φ.left_inv' hs'.mem_source]
    rfl

/-- The coordinate covers a neighbourhood of each of its values. -/
private theorem IsCoord.nhds_le_map (ha : Continuous a) (h : IsCoord a φ s₀) :
    𝓝 (coord a φ s₀) ≤ (𝓝 s₀).map (coord a φ) := by
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (mem_map.1 hU)
  obtain ⟨δ, hδ, hm, hmono⟩ := h
  set r := min δ ε / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrδ : r < δ := by linarith [min_le_left δ ε]
  have hrε : r < ε := by linarith [min_le_right δ ε]
  have hsub : Icc (s₀ - r) (s₀ + r) ⊆ Ioo (s₀ - δ) (s₀ + δ) := fun u hu =>
    ⟨(sub_lt_sub_left hrδ _).trans_le hu.1, by linarith [hu.2]⟩
  have hc : ContinuousOn (coord a φ) (Icc (s₀ - r) (s₀ + r)) := fun u hu => by
    refine (IsCoord.continuousAt ha (φ := φ) ?_).continuousWithinAt
    obtain ⟨hu1, hu2⟩ := hsub hu
    refine ⟨min (u - (s₀ - δ)) (s₀ + δ - u), lt_min (by linarith) (sub_pos.2 hu2), ?_⟩
    have hsub' : Ioo (u - min (u - (s₀ - δ)) (s₀ + δ - u))
        (u + min (u - (s₀ - δ)) (s₀ + δ - u)) ⊆ Ioo (s₀ - δ) (s₀ + δ) := fun v hv =>
      ⟨(le_sub_comm.1 (min_le_left (u - (s₀ - δ)) (s₀ + δ - u))).trans_lt hv.1,
        by linarith [hv.2, min_le_right (u - (s₀ - δ)) (s₀ + δ - u)]⟩
    exact ⟨fun v hv => hm v (hsub' hv), hmono.mono hsub'⟩
  have himg := hc.image_Icc_of_monotoneOn (le_add_of_le_of_nonneg (sub_le_self _ hr0.le) hr0.le)
      (hmono.monotoneOn.mono hsub)
  have h1 : coord a φ (s₀ - r) < coord a φ s₀ :=
    hmono (hsub ⟨le_rfl, by linarith⟩) ⟨by linarith, lt_add_of_pos_right _ (hr0.trans_le hrδ.le)⟩
        (sub_lt_self _ hr0)
  have h2 : coord a φ s₀ < coord a φ (s₀ + r) :=
    hmono ⟨sub_lt_self _ (hr0.trans_le hrδ.le), lt_add_of_pos_right _ (hr0.trans_le hrδ.le)⟩ (hsub
        ⟨le_add_of_le_of_nonneg (sub_le_self _ hr0.le) hr0.le, le_rfl⟩) (lt_add_of_pos_right _ hr0)
  filter_upwards [Icc_mem_nhds h1 h2] with x hx
  rw [← himg] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  refine hεU ?_
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨neg_lt.2 ((neg_le.2 (le_sub_iff_add_le'.2 hu.1)).trans_lt hrε),
      (sub_le_iff_le_add'.2 hu.2).trans_lt hrε⟩

/-- Coordinates of the same point change with positive derivative. -/
private theorem IsCoord.exists_change_pos (ha : Continuous a) (h : IsCoord a φ s₀)
    (h' : IsCoord a ψ s₀) :
    ∃ τ : ℝ → ℝ, ContDiffAt ℝ ∞ τ (coord a φ s₀) ∧ 0 < deriv τ (coord a φ s₀) ∧
      coord a ψ =ᶠ[𝓝 s₀] τ ∘ coord a φ := by
  obtain ⟨τ, hτ, e⟩ := h.exists_change h'.mem_source
  obtain ⟨σ, hσ, e'⟩ := h'.exists_change h.mem_source
  refine ⟨τ, hτ, ?_, e⟩
  have hid : (fun x => σ (τ x)) =ᶠ[𝓝 (coord a φ s₀)] id := by
    refine Eventually.filter_mono (h.nhds_le_map ha) (eventually_map.2 ?_)
    filter_upwards [e, e'] with s hs hs'
    show σ (τ (coord a φ s)) = coord a φ s
    rw [show τ (coord a φ s) = coord a ψ s from hs.symm]
    exact hs'.symm
  have hτs : τ (coord a φ s₀) = coord a ψ s₀ := e.eq_of_nhds.symm
  have hd : HasDerivAt (fun x => σ (τ x))
      (deriv σ (coord a ψ s₀) * deriv τ (coord a φ s₀)) (coord a φ s₀) := by
    refine HasDerivAt.comp (coord a φ s₀) ?_ (hτ.differentiableAt (by simp)).hasDerivAt
    rw [hτs]
    exact (hσ.differentiableAt (by simp)).hasDerivAt
  have h1 : deriv σ (coord a ψ s₀) * deriv τ (coord a φ s₀) = 1 :=
    hd.unique ((hasDerivAt_id (coord a φ s₀)).congr_of_eventuallyEq hid)
  refine lt_of_le_of_ne ?_ fun h0 => by simp [← h0] at h1
  -- the change is increasing to the right of the point
  obtain ⟨δ, hδ, -, hmono'⟩ := h'
  obtain ⟨η, hη, hmη, hmono⟩ := h
  have hslope := (hτ.differentiableAt (by simp)).hasDerivAt.tendsto_slope
  refine ge_of_tendsto (hslope.mono_left (nhdsGT_le_nhdsNE (coord a φ s₀))) ?_
  have hev : ∀ᶠ x in 𝓝 (coord a φ s₀), coord a φ s₀ < x → τ (coord a φ s₀) ≤ τ x := by
    refine Eventually.filter_mono
      (IsCoord.nhds_le_map ha (h := ⟨η, hη, hmη, hmono⟩)) (eventually_map.2 ?_)
    filter_upwards [e, Ioo_mem_nhds (show s₀ - δ < s₀ from sub_lt_self _ hδ)
      (show s₀ < s₀ + δ from lt_add_of_pos_right _ hδ), Ioo_mem_nhds
          (show s₀ - η < s₀ from sub_lt_self _ hη)
      (show s₀ < s₀ + η from lt_add_of_pos_right _ hη)] with s hs h1s h2s hlt
    rw [hτs, show τ (coord a φ s) = coord a ψ s from hs.symm]
    have hm : s₀ < s := (hmono.lt_iff_lt ⟨sub_lt_self _ hη, by linarith⟩ h2s).1 hlt
    exact (hmono' ⟨by linarith, lt_add_of_pos_right _ hδ⟩ h1s hm).le
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx'
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 (hx hx')) (by linarith [mem_Ioi.1 hx'])

/-- Each point of a circle which is straight in a chart has an increasing coordinate. -/
private theorem exists_isCoord (ha : IsEmbedding a)
    (h : ∀ z : Circle, ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞,
      a z ∈ φ.source ∧ ∀ᶠ w in 𝓝 z, (φ (a w)).im = 0) (s₀ : ℝ) :
    ∃ φ, IsCoord a φ s₀ := by
  obtain ⟨φ, hφ, him⟩ := h (Circle.exp s₀)
  have hc : Continuous (lift a) := ha.continuous.comp Circle.exp.continuous
  have hev : ∀ᶠ s in 𝓝 s₀, lift a s ∈ φ.source ∧ (φ (lift a s)).im = 0 :=
    (hc.continuousAt.eventually (φ.open_source.mem_nhds hφ)).and
      (Circle.exp.continuous.continuousAt.eventually him)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := min ε 1 with hδ
  have hδ0 : 0 < δ := lt_min hε one_pos
  have hm : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), lift a s ∈ φ.source ∧ (φ (lift a s)).im = 0 := by
    intro s hs
    refine hball ?_
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1, min_le_left ε 1], (sub_lt_iff_lt_add'.2 hs.2).trans_le
        (min_le_left ε 1)⟩
  have hinj : InjOn (coord a φ) (Ioo (s₀ - δ) (s₀ + δ)) := by
    intro s hs t ht he
    have h1 : φ (lift a s) = φ (lift a t) :=
      Complex.ext he (by rw [(hm s hs).2, (hm t ht).2])
    have h2 : lift a s = lift a t := φ.toPartialEquiv.injOn (hm s hs).1 (hm t ht).1 h1
    obtain ⟨m, hm'⟩ := Circle.exp_eq_exp.1 (ha.injective h2)
    have hπ := Real.two_le_pi
    have h3 : (m : ℝ) < (1 : ℤ) := by
      push_cast
      nlinarith [hs.2, ht.1, min_le_right ε 1]
    have h4 : ((-1 : ℤ) : ℝ) < m := by
      push_cast
      nlinarith [hs.1, ht.2, min_le_right ε 1]
    obtain rfl : m = 0 := by
      have h3' := Int.cast_lt.1 h3
      have h4' := Int.cast_lt.1 h4
      omega
    simpa using hm'
  have hcont : ContinuousOn (coord a φ) (Ioo (s₀ - δ) (s₀ + δ)) := fun s hs =>
    (Complex.continuous_re.continuousAt.comp
      ((φ.contMDiffOn_toFun.continuousOn.continuousAt (φ.open_source.mem_nhds (hm s hs).1)).comp
        hc.continuousAt)).continuousWithinAt
  rcases hcont.strictMonoOn_of_injOn_Ioo (lt_add_of_lt_of_nonneg (sub_lt_self _ hδ0) hδ0.le) hinj
      with hup | hdown
  · exact ⟨φ, δ, hδ0, hm, hup⟩
  · let L : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.neg ℝ
    refine ⟨φ.trans L.toDiffeomorph.toPartialDiffeomorph, δ, hδ0,
      fun s hs => ⟨⟨(hm s hs).1, mem_univ _⟩, ?_⟩, fun s hs t ht hst => ?_⟩
    · show (-φ (lift a s)).im = 0
      simp [(hm s hs).2]
    · show (-φ (lift a s)).re < (-φ (lift a t)).re
      simpa [coord] using hdown hs ht hst

/-- A periodic function which is smooth and increasing in every coordinate, strictly so near a
prescribed point. -/
private theorem exists_step (ha : Continuous a) {t : ℝ} (hu : IsCoord a φ t) :
    ∃ f : ℝ → ℝ, ∃ r > 0, (∀ s, f (s + 2 * π) = f s + 1) ∧
      ∀ s₀ ψ, IsCoord a ψ s₀ → ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g (coord a ψ s₀) ∧
        f =ᶠ[𝓝 s₀] g ∘ coord a ψ ∧ 0 ≤ deriv g (coord a ψ s₀) ∧
          (s₀ ∈ Ioo (t - r) (t + r) → 0 < deriv g (coord a ψ s₀)) := by
  obtain ⟨δ, hδ, hm, hmono⟩ := hu
  set r := min δ 1 / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrδ : r < δ := by linarith [min_le_left δ 1]
  have hr1 : r < 1 := by linarith [min_le_right δ 1]
  have hπ := Real.two_le_pi
  have hI : Icc (t - r) (t + r) ⊆ Ioo (t - δ) (t + δ) := fun u hu =>
    ⟨(sub_lt_sub_left hrδ _).trans_le hu.1, by linarith [hu.2]⟩
  set c := coord a φ (t - r) with hc
  set d := coord a φ (t + r) with hd
  have hcd : c < d := hmono (hI ⟨le_rfl, le_add_of_le_of_nonneg (sub_le_self _ hr0.le) hr0.le⟩) (hI
      ⟨le_add_of_le_of_nonneg (sub_le_self _ hr0.le) hr0.le, le_rfl⟩) (by linarith)
  have hdc : 0 < d - c := sub_pos.2 hcd
  set θ : ℝ → ℝ := fun x => Real.smoothTransition ((x - c) / (d - c)) with hθ
  have hθs : ContDiff ℝ ∞ θ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  set g₀ : ℝ → ℝ := fun s => θ (coord a φ (max (t - r) (min (t + r) s))) with hg₀
  -- the step is the transition on the interval and constant outside
  have hlo : ∀ s, s ≤ t - r → g₀ s = 0 := by
    intro s hs
    rw [hg₀, hθ]
    simp only
    rw [min_eq_right (by linarith), max_eq_left hs, ← hc, sub_self, zero_div,
      Real.smoothTransition.zero]
  have hhi : ∀ s, t + r ≤ s → g₀ s = 1 := by
    intro s hs
    rw [hg₀, hθ]
    simp only
    rw [min_eq_left hs, max_eq_right (by linarith), ← hd, div_self hdc.ne',
      Real.smoothTransition.one]
  have hmid : ∀ s ∈ Ioo (t - δ) (t + δ), g₀ s = θ (coord a φ s) := by
    intro s hs
    rcases le_or_gt s (t - r) with h1 | h1
    · rw [hlo s h1, hθ]
      refine (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hdc.le)).symm
      rw [sub_nonpos, hc]
      exact hmono.monotoneOn hs (hI ⟨le_rfl, le_add_of_le_of_nonneg (sub_le_self _ hr0.le) hr0.le⟩)
          h1
    rcases le_or_gt (t + r) s with h2 | h2
    · rw [hhi s h2, hθ]
      refine (Real.smoothTransition.one_of_one_le ((one_le_div hdc).2 ?_)).symm
      rw [hd]
      linarith [hmono.monotoneOn (hI ⟨le_add_of_le_of_nonneg (sub_le_self _ hr0.le) hr0.le, le_rfl⟩)
          hs h2]
    rw [hg₀]
    simp only
    rw [min_eq_right h2.le, max_eq_right h1.le]
  -- its periodic extension
  have hp : 0 < 2 * π := by positivity
  set f : ℝ → ℝ := fun s =>
    (toIcoDiv hp (t - π) s : ℝ) + g₀ (toIcoMod hp (t - π) s) with hf
  have hfper : ∀ s, f (s + 2 * π) = f s + 1 := by
    intro s
    simp only [hf]
    rw [toIcoDiv_add_right, toIcoMod_add_right]
    push_cast
    exact add_right_comm _ _ _
  -- near a point the extension is a translate of the step
  have hloc : ∀ (m : ℤ) (x : ℝ), x ∈ Ioo (t - π - 1) (t + π + 1) →
      f (x + m * (2 * π)) = m + g₀ x := by
    intro m x hx
    have hshift : ∀ k : ℤ, x - k * (2 * π) ∈ Ico (t - π) (t - π + 2 * π) →
        f (x + m * (2 * π)) = (m + k) + g₀ (x - k * (2 * π)) := by
      intro k hk
      have hd' : toIcoDiv hp (t - π) (x + m * (2 * π)) = m + k := by
        refine toIcoDiv_eq_of_sub_zsmul_mem_Ico hp ?_
        simp only [zsmul_eq_mul, Int.cast_add]
        convert hk using 1
        ring
      have hm' : toIcoMod hp (t - π) (x + m * (2 * π)) = x - k * (2 * π) := by
        rw [← self_sub_toIcoDiv_zsmul hp, hd']
        simp only [zsmul_eq_mul, Int.cast_add]
        ring
      simp only [hf]
      rw [hd', hm', Int.cast_add]
    rcases lt_or_ge x (t - π) with h1 | h1
    · rw [hshift (-1) ⟨by push_cast; linarith [hx.1], by push_cast; linarith⟩,
        hlo x (by linarith), hhi _ (by push_cast; linarith [hx.1])]
      push_cast
      ring
    rcases lt_or_ge x (t + π) with h2 | h2
    · rw [hshift 0 ⟨by push_cast; linarith, by push_cast; linarith⟩]
      simp
    · rw [hshift 1 ⟨by push_cast; linarith, by push_cast; linarith [hx.2]⟩,
        hhi x (by linarith), hlo _ (by push_cast; linarith [hx.2])]
      push_cast
      exact add_zero _
  refine ⟨f, r, hr0, hfper, fun s₀ ψ hψ => ?_⟩
  set m := toIcoDiv hp (t - π) s₀ with hm₀
  set x₀ := toIcoMod hp (t - π) s₀ with hx₀
  have hsx : s₀ = x₀ + m * (2 * π) := by
    have := self_sub_toIcoDiv_zsmul hp (t - π) s₀
    rw [zsmul_eq_mul, ← hm₀, ← hx₀] at this
    exact le_antisymm (sub_le_iff_le_add.1 this.le) (le_sub_iff_add_le.1 this.ge)
  have hxI : x₀ ∈ Ico (t - π) (t - π + 2 * π) := toIcoMod_mem_Ico hp (t - π) s₀
  have hnear : ∀ᶠ s in 𝓝 s₀, s - m * (2 * π) ∈ Ioo (t - π - 1) (t + π + 1) := by
    refine Tendsto.eventually
      (show Tendsto (fun s => s - m * (2 * π)) (𝓝 s₀) (𝓝 x₀) from ?_)
      (Ioo_mem_nhds (sub_lt_iff_lt_add.2 (lt_add_of_le_of_pos hxI.1 zero_lt_one))
          (by linarith [hxI.2]))
    exact (by fun_prop : Continuous fun s => s - (m : ℝ) * (2 * π)).tendsto' _ _
      (sub_eq_iff_eq_add.2 hsx)
  have hfs : ∀ᶠ s in 𝓝 s₀, f s = m + g₀ (s - m * (2 * π)) := by
    filter_upwards [hnear] with s hs
    rw [← hloc m _ hs, sub_add_cancel]
  by_cases hin : x₀ ∈ Ioo (t - δ) (t + δ)
  · have hux : IsCoord a φ x₀ := by
      refine ⟨min (x₀ - (t - δ)) (t + δ - x₀), lt_min (sub_pos.2 hin.1) (sub_pos.2 hin.2),
        fun v hv => hm v ⟨?_, ?_⟩, hmono.mono fun v hv => ⟨?_, ?_⟩⟩
      all_goals linarith [hv.1, hv.2, min_le_left (x₀ - (t - δ)) (t + δ - x₀),
        min_le_right (x₀ - (t - δ)) (t + δ - x₀)]
    have hus : IsCoord a φ s₀ := hsx ▸ hux.add_int_mul m
    obtain ⟨τ, hτ, hτpos, he⟩ := hψ.exists_change_pos ha hus
    have hx' : coord a φ x₀ = τ (coord a ψ s₀) := by
      rw [← show coord a φ s₀ = τ (coord a ψ s₀) from he.eq_of_nhds]
      simp only [coord, hsx, lift_add_int_mul]
    have hder : HasDerivAt (fun y => (m : ℝ) + θ (τ y))
        (deriv θ (τ (coord a ψ s₀)) * deriv τ (coord a ψ s₀)) (coord a ψ s₀) :=
      (((hθs.differentiable (by simp)).differentiableAt.hasDerivAt).comp _
        (hτ.differentiableAt (by simp)).hasDerivAt).const_add _
    have hθd : ∀ y, deriv θ y = deriv Real.smoothTransition ((y - c) / (d - c)) * (d - c)⁻¹ := by
      intro y
      refine HasDerivAt.deriv ?_
      exact ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
        _).hasDerivAt.comp y (((hasDerivAt_id y).sub_const c).div_const (d - c) |>.congr_deriv
          (by rw [one_div]))
    refine ⟨fun y => m + θ (τ y), contDiffAt_const.add (hθs.contDiffAt.comp _ hτ), ?_, ?_, ?_⟩
    · filter_upwards [hfs, he, (continuous_sub_right ((m : ℝ) * (2 * π))).continuousAt.eventually
        (Ioo_mem_nhds (a := t - δ) (b := t + δ) (hin.1.trans_le (le_sub_iff_add_le.2 hsx.ge))
            ((sub_le_iff_le_add.2 hsx.le).trans_lt hin.2))]
        with s h1 h2 h3
      show f s = m + θ (τ (coord a ψ s))
      rw [h1, hmid _ h3, ← show coord a φ s = τ (coord a ψ s) from h2]
      simp only [coord, ← lift_add_int_mul a (s - m * (2 * π)) m, sub_add_cancel]
    · rw [hder.deriv, hθd]
      have := Monotone.deriv_nonneg (x := (τ (coord a ψ s₀) - c) / (d - c))
        Real.smoothTransition.monotone
      positivity
    · intro hs
      rw [hder.deriv, hθd]
      have hxs : x₀ = s₀ := by
        rw [hx₀, toIcoMod_eq_self]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [← hxs] at hs
      have hsI : x₀ ∈ Icc (t - r) (t + r) := ⟨hs.1.le, hs.2.le⟩
      refine mul_pos (mul_pos (Real.deriv_smoothTransition_pos ?_ ?_) (inv_pos.2 hdc)) hτpos
      · rw [← hx']
        exact div_pos (sub_pos.2 (hmono (hI ⟨le_rfl, le_add_of_le_of_nonneg (sub_le_self _ hr0.le)
            hr0.le⟩) hin hs.1)) hdc
      · rw [← hx', div_lt_one hdc]
        linarith [hmono hin (hI ⟨le_add_of_le_of_nonneg (sub_le_self _ hr0.le) hr0.le, le_rfl⟩)
            hs.2]
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hin
    refine ⟨fun _ => f s₀, contDiffAt_const, ?_, by simp, fun hs => ?_⟩
    · have hcv : g₀ =ᶠ[𝓝 x₀] fun _ => g₀ x₀ := by
        rcases hin with h1 | h1
        · filter_upwards [gt_mem_nhds (show x₀ < t - r from h1.trans_lt (sub_lt_sub_left hrδ _))]
            with v hv
          rw [hlo v hv.le, hlo x₀ (h1.trans (sub_le_sub le_rfl hrδ.le))]
        · filter_upwards [lt_mem_nhds (show t + r < x₀ from
            (add_lt_add_of_le_of_lt le_rfl hrδ).trans_le h1)] with v hv
          rw [hhi v hv.le, hhi x₀ ((add_le_add le_rfl hrδ.le).trans h1)]
      have ht' : Tendsto (fun s => s - m * (2 * π)) (𝓝 s₀) (𝓝 x₀) :=
        (by fun_prop : Continuous fun s => s - (m : ℝ) * (2 * π)).tendsto' _ _
          (sub_eq_iff_eq_add.2 hsx)
      filter_upwards [hfs, ht'.eventually hcv] with s h1 h2
      show f s = f s₀
      rw [h1, h2, hfs.self_of_nhds, show s₀ - m * (2 * π) = x₀ from sub_eq_iff_eq_add.2 hsx]
    · have hxs : x₀ = s₀ := by
        rw [hx₀, toIcoMod_eq_self]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rcases hin with h1 | h1 <;> linarith [hs.1, hs.2]

/-- The coordinates of a straight circle are those of a global parameter of period `2π`. -/
private theorem exists_parameter (ha : IsEmbedding a)
    (h : ∀ z : Circle, ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞,
      a z ∈ φ.source ∧ ∀ᶠ w in 𝓝 z, (φ (a w)).im = 0) :
    ∃ H : ℝ → ℝ, (∀ s, H (s + 2 * π) = H s + 2 * π) ∧ ∀ s₀, ∃ φ, IsCoord a φ s₀ ∧
      ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g (coord a φ s₀) ∧ 0 < deriv g (coord a φ s₀) ∧
        H =ᶠ[𝓝 s₀] g ∘ coord a φ := by
  choose χ hχ using exists_isCoord ha h
  choose f r hr hper hf using fun t => exists_step ha.continuous (hχ t)
  obtain ⟨S, -, hS⟩ := isCompact_Icc.elim_nhds_subcover (fun t => Ioo (t - r t) (t + r t))
    (fun t _ => Ioo_mem_nhds (sub_lt_self _ (hr t)) (by linarith [hr t])) (X := ℝ)
    (s := Icc 0 (2 * π))
  have hne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    simpa [hne] using hS (left_mem_Icc.2 (by positivity : (0 : ℝ) ≤ 2 * π))
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  refine ⟨fun s => 2 * π / S.card * ∑ t ∈ S, f t s, fun s => ?_, fun s₀ => ?_⟩
  · simp only [hper, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    field_simp
  · -- move the point into the first turn
    have hp : 0 < 2 * π := by positivity
    set m := toIcoDiv hp 0 s₀ with hm
    set x₀ := toIcoMod hp 0 s₀ with hx₀
    have hsx : s₀ = x₀ + m * (2 * π) := by
      have := self_sub_toIcoDiv_zsmul hp 0 s₀
      rw [zsmul_eq_mul, ← hm, ← hx₀] at this
      exact le_antisymm (sub_le_iff_le_add.1 this.le) (le_sub_iff_add_le.1 this.ge)
    have hxI : x₀ ∈ Ico 0 (0 + 2 * π) := toIcoMod_mem_Ico hp 0 s₀
    obtain ⟨k, hk, hkx⟩ : ∃ k ∈ S, x₀ ∈ Ioo (k - r k) (k + r k) := by
      obtain ⟨k, hk, hkx⟩ := mem_iUnion₂.1
        (hS (show x₀ ∈ Icc 0 (2 * π) from ⟨hxI.1, by linarith [hxI.2]⟩))
      exact ⟨k, hk, hkx⟩
    refine ⟨χ x₀, hsx ▸ (hχ x₀).add_int_mul m, ?_⟩
    have hcx : coord a (χ x₀) s₀ = coord a (χ x₀) x₀ := by
      simp only [coord, hsx, lift_add_int_mul]
    choose g hg hge hg0 hgpos using fun t => hf t x₀ (χ x₀) (hχ x₀)
    have hd : HasDerivAt (fun y => (m : ℝ) * (2 * π) + 2 * π / S.card * ∑ t ∈ S, g t y)
        (2 * π / S.card * ∑ t ∈ S, deriv (g t) (coord a (χ x₀) x₀)) (coord a (χ x₀) x₀) :=
      ((HasDerivAt.fun_sum fun t _ =>
        ((hg t).differentiableAt (by simp)).hasDerivAt).const_mul _).const_add _
    refine ⟨fun y => (m : ℝ) * (2 * π) + 2 * π / S.card * ∑ t ∈ S, g t y, ?_, ?_, ?_⟩
    · rw [hcx]
      exact contDiffAt_const.add (contDiffAt_const.mul (ContDiffAt.sum fun t _ => hg t))
    · rw [hcx, hd.deriv]
      exact mul_pos (div_pos hp hn) (Finset.sum_pos' (fun t _ => hg0 t) ⟨k, hk, hgpos k hkx⟩)
    · have ht : Tendsto (fun s => s - m * (2 * π)) (𝓝 s₀) (𝓝 x₀) :=
        (by fun_prop : Continuous fun s => s - (m : ℝ) * (2 * π)).tendsto' _ _
          (sub_eq_iff_eq_add.2 hsx)
      filter_upwards [(S.finite_toSet.eventually_all).2 fun t _ => ht.eventually (hge t)]
        with s hs
      have hfm : ∀ t, f t s = f t (s - m * (2 * π)) + m := by
        intro t
        have hP : Periodic (fun u => f t u - u / (2 * π)) (2 * π) := by
          intro u
          simp only [hper]
          field_simp
          ring
        have := hP.sub_int_mul_eq (x := s) m
        have he : (s - m * (2 * π)) / (2 * π) = s / (2 * π) - m := by field_simp
        linarith [this, he]
      show 2 * π / S.card * ∑ t ∈ S, f t s =
        (m : ℝ) * (2 * π) + 2 * π / S.card * ∑ t ∈ S, g t (coord a (χ x₀) s)
      have hl : coord a (χ x₀) (s - m * (2 * π)) = coord a (χ x₀) s := by
        show (χ x₀ (lift a _)).re = (χ x₀ (lift a s)).re
        rw [← lift_add_int_mul a (s - m * (2 * π)) m, sub_add_cancel]
      have hsum : ∑ t ∈ S, f t s = ∑ t ∈ S, (g t (coord a (χ x₀) s) + m) := by
        refine Finset.sum_congr rfl fun t ht' => ?_
        rw [hfm t, hs t ht', Function.comp_apply, hl]
      rw [hsum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, add_comm]
      congr 1
      rw [← mul_assoc, div_mul_cancel₀ _ hn.ne', mul_comm]

/-- **Straight circles are smoothly parametrised.**  An embedded circle of a smooth surface which
is near each of its points in the real axis of a smooth chart has the image of a smoothly embedded
circle, with the same base point. -/
theorem exists_isSmoothEmbedding_range_eq [T2Space X] [IsManifold 𝓘(ℝ, ℂ) ∞ X]
    {a : Circle → X} (ha : IsEmbedding a)
    (h : ∀ z : Circle, ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞,
      a z ∈ φ.source ∧ ∀ᶠ w in 𝓝 z, (φ (a w)).im = 0) :
    ∃ b : Circle → X, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b ∧ range b = range a ∧
      b 1 = a 1 := by
  obtain ⟨H, hper, hH⟩ := exists_parameter ha h
  have hcont : Continuous H := continuous_iff_continuousAt.2 fun s => by
    obtain ⟨φ, hφ, g, hg, -, he⟩ := hH s
    exact (hg.continuousAt.comp (hφ.continuousAt ha.continuous)).congr he.symm
  have hinc : ∀ s, ∀ᶠ u in 𝓝[>] s, H s < H u := by
    intro s
    obtain ⟨φ, hφ, g, hg, hg', he⟩ := hH s
    have hpos := ((hg.differentiableAt (by simp)).hasDerivAt.tendsto_slope).eventually
      (lt_mem_nhds hg')
    obtain ⟨δ, hδ, -, hmono⟩ := id hφ
    have hv : Tendsto (coord a φ) (𝓝[>] s) (𝓝[≠] coord a φ s) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(hφ.continuousAt ha.continuous).tendsto.mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (show s < s + δ by linarith)] with u hu
      exact (hmono ⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩
          ⟨sub_lt_iff_lt_add.2 (lt_add_of_lt_of_nonneg hu.1 hδ.le), hu.2⟩ hu.1).ne'
    filter_upwards [hv.eventually hpos, he.filter_mono nhdsWithin_le_nhds,
      Ioo_mem_nhdsGT (show s < s + δ from lt_add_of_pos_right _ hδ)] with u h1 h2 hu
    have h3 := hmono ⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩
        ⟨sub_lt_iff_lt_add.2 (lt_add_of_lt_of_nonneg hu.1 hδ.le), hu.2⟩ hu.1
    rw [slope_def_field, lt_div_iff₀ (sub_pos.2 h3), zero_mul, sub_pos] at h1
    rw [h2, he.eq_of_nhds]
    exact h1
  have hstrict : StrictMono H := by
    intro s u hsu
    obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hsu.le)
      hcont.continuousOn
    have key : ∀ c ∈ Icc s u, IsMaxOn H (Icc s u) c → c = u := by
      intro c hc hmax
      by_contra hne
      have hcu : c < u := lt_of_le_of_ne hc.2 hne
      obtain ⟨v, hv1, hv2⟩ := ((hinc c).and (Ioo_mem_nhdsGT hcu)).exists
      exact absurd (hmax (show v ∈ Icc s u from ⟨hc.1.trans hv2.1.le, hv2.2.le⟩))
        (not_le.2 hv1)
    obtain rfl := key c hc hmax
    rcases (show H s ≤ H c from hmax (left_mem_Icc.2 hsu.le)).lt_or_eq with h1 | h1
    · exact h1
    · exact absurd (key s (left_mem_Icc.2 hsu.le)
        fun v hv => (hmax hv).trans_eq h1.symm) hsu.ne
  have hperk : ∀ (s : ℝ) (k : ℤ), H (s + k * (2 * π)) = H s + k * (2 * π) := by
    have hP : Periodic (fun u => H u - u) (2 * π) := fun u => by simp only [hper]; ring
    intro s k
    have := hP.int_mul k s
    linarith
  have hsurj : Surjective H := by
    intro y
    obtain ⟨k, hk⟩ : ∃ k : ℤ, y - H 0 ∈ Ico (k * (2 * π)) ((k + 1 : ℤ) * (2 * π)) := by
      refine ⟨⌊(y - H 0) / (2 * π)⌋, ?_, ?_⟩
      · exact (le_div_iff₀ (by positivity)).1 (Int.floor_le _)
      · push_cast
        exact (div_lt_iff₀ (by positivity)).1 (Int.lt_floor_add_one _)
    have h1 := hperk 0 k
    have h2 := hperk 0 (k + 1)
    rw [zero_add] at h1 h2
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc
      (show (k : ℝ) * (2 * π) ≤ (k + 1 : ℤ) * (2 * π) by push_cast; nlinarith [Real.pi_pos])
      hcont.continuousOn (show y ∈ Icc (H (k * (2 * π))) (H ((k + 1 : ℤ) * (2 * π))) from
        ⟨h1.trans_le (le_sub_iff_add_le'.1 hk.1), (sub_le_iff_le_add'.1 hk.2.le).trans_eq h2.symm⟩)
    exact ⟨s, hs⟩
  let e : ℝ ≃o ℝ := hstrict.orderIsoOfSurjective H hsurj
  let G : ℝ → ℝ := fun y => e.symm (y + H 0)
  have hG : ∀ y, H (G y) = y + H 0 := fun y => e.apply_symm_apply _
  have hGc : Continuous G := e.symm.toHomeomorph.continuous.comp (continuous_add_const _)
  have hGper : ∀ y, G (y + 2 * π) = G y + 2 * π := fun y => hstrict.injective (by
    rw [hper, hG, hG]; exact add_right_comm _ _ _)
  set γ : ℝ → X := fun y => lift a (G y) with hγ
  have hγper : Periodic γ (2 * π) := fun y => by
    simpa [hγ, hGper y] using lift_add_int_mul a (G y) 1
  have hγinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * π) := by
    intro s t he
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (ha.injective he)
    refine ⟨k, ?_⟩
    have h1 := hperk (G t) k
    rw [← hk, hG, hG] at h1
    linarith
  have hloc : ∀ y, ∃ (φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞) (q : ℝ → ℝ),
      γ y ∈ φ.source ∧ ContDiffAt ℝ ∞ q y ∧ deriv q y ≠ 0 ∧
        γ =ᶠ[𝓝 y] (φ.symm ∘ fun z => (q z : ℂ)) ∧ φ ∘ γ =ᶠ[𝓝 y] fun z => (q z : ℂ) := by
    intro y
    obtain ⟨φ, hφ, g, hg, hg', he⟩ := hH (G y)
    set v₀ := coord a φ (G y) with hv₀
    have hgd : HasDerivAt g (deriv g v₀) v₀ := (hg.differentiableAt (by simp)).hasDerivAt
    have hf' := hgd.hasFDerivAt_equiv hg'.ne'
    set inv := hg.localInverse hf' (by simp)
    refine ⟨φ, fun z => coord a φ (G z), hφ.mem_source, ?_, ?_⟩
    all_goals
      have hgy : g v₀ = y + H 0 := (he.eq_of_nhds).symm.trans (hG y)
      have hvG : Tendsto (fun z => coord a φ (G z)) (𝓝 y) (𝓝 v₀) :=
        (hφ.continuousAt ha.continuous).tendsto.comp (hGc.tendsto y)
      have hq : (fun z => coord a φ (G z)) =ᶠ[𝓝 y] fun z => inv (z + H 0) := by
        filter_upwards [hvG.eventually ((hg.hasStrictFDerivAt' hf' (by simp)).eventually_left_inverse),
          (hGc.tendsto y).eventually he] with z h1 h2
        rw [← hG z, h2]
        exact h1.symm
      have hinv : ContDiffAt ℝ ∞ (fun z => coord a φ (G z)) y := by
        refine ContDiffAt.congr_of_eventuallyEq ?_ hq
        exact ContDiffAt.comp y (by rw [← hgy]; exact hg.to_localInverse hf' (by simp))
          (contDiffAt_id.add contDiffAt_const)
    · exact hinv
    · have hsrc : ∀ᶠ z in 𝓝 y, IsCoord a φ (G z) := (hGc.tendsto y).eventually hφ.eventually
      refine ⟨fun h0 => ?_, ?_, ?_⟩
      · have h1 : HasDerivAt (fun z => g (coord a φ (G z))) 1 y := by
          refine ((hasDerivAt_id y).add_const (H 0)).congr_of_eventuallyEq ?_
          filter_upwards [(hGc.tendsto y).eventually he] with z hz
          rw [id, ← hG z, hz]
          rfl
        have h2 := hgd.comp y (hinv.differentiableAt (by simp)).hasDerivAt
        rw [h0, mul_zero] at h2
        exact one_ne_zero (h1.unique h2)
      · filter_upwards [hsrc] with z hz
        show γ z = φ.symm (coord a φ (G z) : ℂ)
        rw [← hz.apply_eq]
        exact (φ.left_inv' hz.mem_source).symm
      · filter_upwards [hsrc] with z hz
        exact hz.apply_eq
  have hcast : ∀ {q : ℝ → ℝ} {y : ℝ}, ContDiffAt ℝ ∞ q y →
      ContDiffAt ℝ ∞ (fun z => (q z : ℂ)) y :=
    fun hq => Complex.ofRealCLM.contDiff.contDiffAt.comp _ hq
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ := by
    intro y
    obtain ⟨φ, q, hm, hq, -, he, he'⟩ := hloc y
    refine ContMDiffAt.congr_of_eventuallyEq ?_ he
    refine (φ.symm.contMDiffOn_toFun.contMDiffAt (φ.open_target.mem_nhds ?_)).comp y
      (contMDiffAt_iff_contDiffAt.2 (hcast hq))
    show ((q y : ℂ)) ∈ φ.target
    rw [← show φ (γ y) = (q y : ℂ) from he'.eq_of_nhds]
    exact φ.map_source' hm
  have hvel : ∀ y, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ y ≠ 0 := by
    intro y h0
    obtain ⟨φ, q, hm, hq, hne, -, he'⟩ := hloc y
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℝ) (fun _ : ℝ => (0 : ℝ →L[ℝ] ℝ)) y 0 :=
      hasMFDerivAt_const _ _
    have hd := mfderiv_comp y
      ((φ.contMDiffOn_toFun.contMDiffAt (φ.open_source.mem_nhds hm)).mdifferentiableAt (by simp))
      ((hsm y).mdifferentiableAt (by simp))
    rw [h0, Filter.EventuallyEq.mfderiv_eq he'] at hd
    have hq' : HasDerivAt (fun z => (q z : ℂ)) ((deriv q y : ℝ) : ℂ) y :=
      (hq.differentiableAt (by simp)).hasDerivAt.ofReal_comp
    rw [mfderiv_eq_fderiv] at hd
    have := congrArg (fun A => A (1 : ℝ)) hd
    simp only [hq'.hasFDerivAt.fderiv, ContinuousLinearMap.comp_zero] at this
    exact hne (Complex.ofReal_eq_zero.1
      ((ContinuousLinearMap.toSpanSingleton_apply_one ℝ ((deriv q y : ℝ) : ℂ)).symm.trans this))
  refine ⟨Manifold.circleDescent γ,
    Manifold.isSmoothEmbedding_circleDescent (by simp) hsm hγper hvel hγinj, ?_, ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨z, rfl⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      refine ⟨Circle.exp (H s - H 0), ?_⟩
      rw [Manifold.circleDescent_exp hγper]
      show lift a (G (H s - H 0)) = _
      rw [hstrict.injective ((hG (H s - H 0)).trans (sub_add_cancel _ _))]
      rfl
  · rw [← Circle.exp_zero, Manifold.circleDescent_exp hγper]
    show lift a (G 0) = a (Circle.exp 0)
    rw [hstrict.injective ((hG 0).trans (zero_add _))]
    rfl

end Surface

end
