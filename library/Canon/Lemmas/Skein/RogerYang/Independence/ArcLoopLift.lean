/-
A lift of the boundary loop of a disc with two punctures.
-/
import Canon.Lemmas.Teichmuller.Penner.Cusp
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The loop around two punctures

Let `e : ℂ → Sbar` be a disc of the closed surface whose only punctures are `e (-1)` and `e 1`.
The two discs of radius `2` about these points overlap in a lens over which the two lifts of the
punctured discs may be taken equal.  An ellipse around the segment `[-1, 1]` runs in the first
disc and then in the second one, so it lifts to a path moved forward by the product of the two
turns, and the segment lifts to a line between the two cusps.

## Main definitions

* `Skein.RogerYang.ellipsePoint`, `Skein.RogerYang.arcLoop`: the loop.

## Main statements

* `Skein.RogerYang.exists_lift_arcLoop`: the lifts of the loop and of the segment.
-/

open UpperHalfPlane Set Filter Topology Teichmuller
open scoped MatrixGroups

noncomputable section

namespace Skein.RogerYang

/-- The point of the ellipse with semiaxes `2` and `1 / 2` over a point of the circle. -/
def ellipsePoint (u : Circle) : ℂ := ⟨2 * (u : ℂ).re, (u : ℂ).im / 2⟩

/-- The loop of the ellipse around `[-1, 1]` in the disc `e`, of period one. -/
def arcLoop {Sbar : Type*} (e : ℂ → Sbar) (t : ℝ) : Sbar :=
  e (ellipsePoint (Circle.exp (2 * Real.pi * t)))

/-- A complex number has norm less than `2` when the squares of its parts add up to less than
`4`. -/
theorem norm_lt_two_iff (z : ℂ) : ‖z‖ < 2 ↔ z.re * z.re + z.im * z.im < 4 := by
  rw [← sq_lt_sq₀ (norm_nonneg z) zero_le_two, Complex.sq_norm, Complex.normSq_apply]
  norm_num

/-- The ellipse is continuous. -/
theorem continuous_ellipsePoint : Continuous ellipsePoint := by
  have h : ellipsePoint = fun u : Circle =>
      ((2 * (u : ℂ).re : ℝ) : ℂ) + (((u : ℂ).im / 2 : ℝ) : ℂ) * Complex.I :=
    funext fun u => Complex.mk_eq_add_mul_I _ _
  rw [h]
  fun_prop

/-- The ellipse has no double point. -/
theorem ellipsePoint_injective : Function.Injective ellipsePoint := fun u v h => by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [ellipsePoint] at h1 h2
  exact Circle.coe_injective (Complex.ext (by linarith) (by linarith))

/-- The ellipse misses both `1` and `-1`. -/
theorem ellipsePoint_ne (u : Circle) : ellipsePoint u ≠ -1 ∧ ellipsePoint u ≠ 1 := by
  have hu : (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  constructor <;> intro h
  all_goals
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [ellipsePoint, Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im] at h1 h2
    nlinarith

/-- The right half of the ellipse is in the disc of radius `2` about `1`, away from the ray to
the left of the centre. -/
theorem ellipsePoint_sub_one {u : Circle} (hu : 0 ≤ (u : ℂ).re) :
    ellipsePoint u - 1 ∈ Complex.slitPlane ∧ ‖ellipsePoint u - 1‖ < 2 := by
  have hn : (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  refine ⟨?_, ?_⟩
  · rw [Complex.mem_slitPlane_iff]
    rcases eq_or_ne (u : ℂ).im 0 with h | h
    · left
      have : (u : ℂ).re = 1 := by nlinarith
      simp [ellipsePoint, this]
    · right
      simpa [ellipsePoint] using h
  · rw [norm_lt_two_iff]
    simp [ellipsePoint]
    nlinarith

/-- The left half of the ellipse is in the disc of radius `2` about `-1`, away from the ray to
the right of the centre. -/
theorem neg_ellipsePoint_sub_one {u : Circle} (hu : (u : ℂ).re ≤ 0) :
    -ellipsePoint u - 1 ∈ Complex.slitPlane ∧ ‖-ellipsePoint u - 1‖ < 2 := by
  have h : -ellipsePoint u = ellipsePoint (-u) :=
    Complex.ext (by simp [ellipsePoint]) (by simp [ellipsePoint]; ring)
  rw [h]
  exact ellipsePoint_sub_one (by simpa using hu)

/-- The map of the plane onto the unit disc is odd. -/
theorem univUnitBall_neg (x : ℂ) :
    OpenPartialHomeomorph.univUnitBall (-x) = -OpenPartialHomeomorph.univUnitBall x := by
  simp [OpenPartialHomeomorph.univUnitBall_apply]

/-- The map of the unit disc onto the plane is odd. -/
theorem univUnitBall_symm_neg (x : ℂ) :
    OpenPartialHomeomorph.univUnitBall.symm (-x) =
      -OpenPartialHomeomorph.univUnitBall.symm x := by
  simp [OpenPartialHomeomorph.univUnitBall_symm_apply]

/-- The logarithm of the coordinate of the disc of radius `2` spread over the plane. -/
def discLog (w : ℂ) : ℂ :=
  Complex.log (OpenPartialHomeomorph.univUnitBall.symm ((2 : ℝ)⁻¹ • w))

/-- The coordinate is a positive multiple. -/
theorem exists_univUnitBall_symm_eq {w : ℂ} (hw : ‖w‖ < 2) :
    ∃ k : ℝ, 0 < k ∧
      OpenPartialHomeomorph.univUnitBall.symm ((2 : ℝ)⁻¹ • w) = (k : ℂ) * w := by
  refine ⟨(√(1 - ‖(2 : ℝ)⁻¹ • w‖ ^ 2))⁻¹ * 2⁻¹, ?_, ?_⟩
  · have h1 : ‖(2 : ℝ)⁻¹ • w‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith
    have h2 : ‖(2 : ℝ)⁻¹ • w‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) h1 two_ne_zero
    exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by linarith))) (by norm_num)
  · rw [OpenPartialHomeomorph.univUnitBall_symm_apply, smul_smul, Complex.real_smul]

/-- The logarithm read back is the point. -/
theorem exp_discLog {w : ℂ} (hw : ‖w‖ < 2) (h0 : w ≠ 0) :
    (2 : ℝ) • OpenPartialHomeomorph.univUnitBall (Complex.exp (discLog w)) = w := by
  obtain ⟨k, hk, e⟩ := exists_univUnitBall_symm_eq hw
  rw [discLog, Complex.exp_log (by rw [e]; exact mul_ne_zero (by exact_mod_cast hk.ne') h0),
    OpenPartialHomeomorph.univUnitBall.right_inv (mem_ball_zero_iff.2 (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith)),
    smul_inv_smul₀ two_ne_zero]

/-- The logarithm is continuous off the negative ray. -/
theorem continuousAt_discLog {w : ℂ} (hw : ‖w‖ < 2) (hs : w ∈ Complex.slitPlane) :
    ContinuousAt discLog w := by
  obtain ⟨k, hk, e⟩ := exists_univUnitBall_symm_eq hw
  have hmem : (2 : ℝ)⁻¹ • w ∈ (OpenPartialHomeomorph.univUnitBall (E := ℂ)).target :=
    mem_ball_zero_iff.2 (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith)
  refine ContinuousAt.comp (g := Complex.log) (continuousAt_clog ?_)
    (ContinuousAt.comp (g := OpenPartialHomeomorph.univUnitBall.symm)
      (OpenPartialHomeomorph.univUnitBall.continuousAt_symm hmem) (continuous_const_smul _).continuousAt)
  rw [e, Complex.mem_slitPlane_iff] at *
  rcases hs with h | h
  · exact Or.inl (by simpa using mul_pos hk h)
  · exact Or.inr (by simpa using ⟨hk.ne', h⟩)

/-- Opposite points of the lower half-plane differ by half a turn. -/
theorem discLog_neg {w : ℂ} (hw : ‖w‖ < 2) (him : w.im < 0) :
    discLog (-w) = discLog w + Real.pi * Complex.I := by
  obtain ⟨k, hk, e⟩ := exists_univUnitBall_symm_eq hw
  obtain ⟨k', hk', e'⟩ := exists_univUnitBall_symm_eq (w := -w) (by rwa [norm_neg])
  have hkk : k' = k := by
    rw [smul_neg, univUnitBall_symm_neg, e, ← mul_neg] at e'
    have hw0 : -w ≠ 0 := neg_ne_zero.2 fun h => by rw [h] at him; simp at him
    exact_mod_cast (mul_right_cancel₀ hw0 e').symm
  subst hkk
  simp only [discLog, e, e']
  apply Complex.ext
  · simp [Complex.log_re]
  · simp only [Complex.log_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
    rw [mul_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simpa using mul_neg_of_pos_of_neg hk him)]

/-- Towards the centre the real part of the logarithm goes to minus infinity. -/
theorem tendsto_re_discLog {w : ℝ → ℂ} {l : Filter ℝ} (h : Tendsto w l (𝓝 0))
    (h0 : ∀ᶠ t in l, w t ≠ 0) : Tendsto (fun t => (discLog (w t)).re) l atBot := by
  have hc : ContinuousAt (fun z : ℂ => ‖OpenPartialHomeomorph.univUnitBall.symm ((2 : ℝ)⁻¹ • z)‖) 0 :=
    (ContinuousAt.comp (g := OpenPartialHomeomorph.univUnitBall.symm)
      (OpenPartialHomeomorph.univUnitBall.continuousAt_symm
        (by rw [smul_zero]; exact mem_ball_zero_iff.2 (by simp)))
      (continuous_const_smul _).continuousAt).norm
  have h1 : Tendsto (fun t => ‖OpenPartialHomeomorph.univUnitBall.symm ((2 : ℝ)⁻¹ • w t)‖) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa [Function.comp_def] using hc.tendsto.comp h, ?_⟩
    filter_upwards [h0, h.eventually (Metric.ball_mem_nhds 0 two_pos)] with t ht hb
    obtain ⟨k, hk, e⟩ := exists_univUnitBall_symm_eq (mem_ball_zero_iff.1 hb)
    rw [e]
    exact norm_pos_iff.2 (mul_ne_zero (by exact_mod_cast hk.ne') ht)
  simpa [discLog, Complex.log_re, Function.comp_def] using Real.tendsto_log_nhdsGT_zero.comp h1

/-- The disc of radius `2` about `c` spread over the plane, read by `e`. -/
def discChart {Sbar : Type*} (e : ℂ → Sbar) (c z : ℂ) : Sbar :=
  e (c + (2 : ℝ) • OpenPartialHomeomorph.univUnitBall z)

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {e : ℂ → Sbar}

/-- The spread disc is an open embedding. -/
theorem isOpenEmbedding_discChart (he : IsOpenEmbedding e) (c : ℂ) :
    IsOpenEmbedding (discChart e c) :=
  he.comp ((((Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).trans
    (Homeomorph.addLeft c)).isOpenEmbedding).comp
      (OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl))

omit [TopologicalSpace S] [TopologicalSpace Sbar] in
/-- The punctured spread disc lies in the surface. -/
theorem discChart_exp_mem_range (hV : ∀ z, e z ∈ range ι ↔ z ≠ -1 ∧ z ≠ 1) {c : ℂ}
    (hc : c = 1 ∨ c = -1) (z : ℂ) : discChart e c (Complex.exp z) ∈ range ι := by
  have hn : ‖OpenPartialHomeomorph.univUnitBall (Complex.exp z)‖ < 1 :=
    mem_ball_zero_iff.1 ((OpenPartialHomeomorph.univUnitBall (E := ℂ)).map_source trivial)
  have h0 : OpenPartialHomeomorph.univUnitBall (Complex.exp z) ≠ 0 := fun h => by
    rw [← OpenPartialHomeomorph.univUnitBall_apply_zero] at h
    exact Complex.exp_ne_zero z
      ((OpenPartialHomeomorph.univUnitBall (E := ℂ)).injOn trivial trivial h)
  have hne : (2 : ℝ) • OpenPartialHomeomorph.univUnitBall (Complex.exp z) ≠ 0 :=
    smul_ne_zero two_ne_zero h0
  have hlt : ∀ d : ℂ, ‖d‖ = 2 → (2 : ℝ) • OpenPartialHomeomorph.univUnitBall (Complex.exp z) ≠ d :=
    fun d hd h => by
      rw [← h, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos] at hd
      linarith
  rw [discChart, hV]
  rcases hc with rfl | rfl
  · exact ⟨fun h => hlt (-2) (by simp) (by linear_combination h),
      fun h => hne (by linear_combination h)⟩
  · exact ⟨fun h => hne (by linear_combination h),
      fun h => hlt 2 (by simp) (by linear_combination h)⟩

omit [TopologicalSpace Sbar] in
/-- The disc read at a logarithm. -/
theorem discChart_exp_discLog (c : ℂ) {w : ℂ} (hw : ‖w‖ < 2) (h0 : w ≠ 0) :
    discChart e c (Complex.exp (discLog w)) = e (c + w) := by
  rw [discChart, exp_discLog hw h0]

/-- The lens over which the lifts of the two discs agree. -/
def lens : Set ℂ := Metric.ball 1 2 ∩ Metric.ball (-1) 2

/-- **The lifts of the loop and of the segment.**  The two discs lift with turns `γ₁`, `γ₂` so
that the loop has a lift moved forward by `γ₂ * γ₁` and the segment a lift which goes into the two
lifts of the discs at its ends. -/
theorem exists_lift_arcLoop {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} (hp : IsUniformization Δ p)
    (hι : IsOpenEmbedding ι) (he : IsOpenEmbedding e)
    (hV : ∀ z, e z ∈ range ι ↔ z ≠ -1 ∧ z ≠ 1) :
    ∃ (γ₁ γ₂ : SL(2, ℝ)) (Φ₁ Φ₂ : ℂ → ℍ) (l a : C(ℝ, ℍ)),
      IsEndLift Δ p ι (e 1) (discChart e 1) γ₁ Φ₁ ∧
      IsEndLift Δ p ι (e (-1)) (discChart e (-1)) γ₂ Φ₂ ∧
      (∀ t, ι (p (l t)) = arcLoop e t) ∧ (∀ t, l (t + 1) = (γ₂ * γ₁) • l t) ∧
      (∀ t, ι (p (a t)) = e (2 * Real.sigmoid t - 1 : ℝ)) ∧
      (∃ w : ℝ → ℂ, Tendsto (fun t => (w t).re) atBot atBot ∧ ∀ t, a t = Φ₂ (w t)) ∧
      ∃ w : ℝ → ℂ, Tendsto (fun t => (w t).re) atTop atBot ∧ ∀ t, a t = Φ₁ (w t) := by
  have hL : IsPreconnected lens :=
    ((convex_ball (1 : ℂ) 2).inter (convex_ball (-1 : ℂ) 2)).isPreconnected
  have h₁ : ∀ z ∈ lens, ‖1 - z‖ < 2 ∧ 1 - z ∈ Complex.slitPlane := fun z hz => by
    obtain ⟨hz₁, hz₂⟩ := hz
    rw [mem_ball_iff_norm] at hz₁ hz₂
    refine ⟨by rwa [norm_sub_rev], Complex.mem_slitPlane_iff.2 (Or.inl ?_)⟩
    have := (Complex.re_le_norm (z - -1)).trans_lt hz₂
    simp at this ⊢
    linarith
  have h₂ : ∀ z ∈ lens, ‖1 + z‖ < 2 ∧ 1 + z ∈ Complex.slitPlane := fun z hz => by
    obtain ⟨hz₁, hz₂⟩ := hz
    rw [mem_ball_iff_norm] at hz₁ hz₂
    refine ⟨by simpa [add_comm] using hz₂, Complex.mem_slitPlane_iff.2 (Or.inl ?_)⟩
    have := (Complex.abs_re_le_norm (z - 1)).trans_lt hz₁
    rw [abs_lt] at this
    simp at this ⊢
    linarith
  have hv₁ : e 1 ∉ range ι := fun h => ((hV 1).1 h).2 rfl
  have hv₂ : e (-1) ∉ range ι := fun h => ((hV (-1)).1 h).1 rfl
  have hc : ∀ c : ℂ, discChart e c 0 = e c := fun c => by simp [discChart]
  set w₁ : ℂ → ℂ := fun z => discLog (1 - z) + Real.pi * Complex.I
  set w₂ : ℂ → ℂ := fun z => discLog (1 + z)
  have hw₁ : ∀ z ∈ lens, discChart e 1 (Complex.exp (w₁ z)) = e z := fun z hz => by
    have h0 : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (h₁ z hz).2
    simp only [w₁, discChart, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, univUnitBall_neg, smul_neg,
      exp_discLog (h₁ z hz).1 h0]
    congr 1
    ring
  have hw₂ : ∀ z ∈ lens, discChart e (-1) (Complex.exp (w₂ z)) = e z := fun z hz => by
    rw [discChart_exp_discLog _ (h₂ z hz).1 (Complex.slitPlane_ne_zero (h₂ z hz).2)]
    congr 1
    ring
  have h0L : (0 : ℂ) ∈ lens := by simp [lens]
  obtain ⟨s₀, hs₀⟩ : e 0 ∈ range ι := (hV 0).2 (by norm_num)
  obtain ⟨u₀, rfl⟩ := hp.2.1.surjective s₀
  obtain ⟨γ₁, Φ₁, L₁, hu₁⟩ := hp.exists_isEndLift_of_chart hι hv₁ (isOpenEmbedding_discChart he 1)
    (hc 1) (discChart_exp_mem_range hV (Or.inl rfl)) (z₀ := w₁ 0) (u₀ := u₀)
    (hs₀.trans (hw₁ 0 h0L).symm)
  obtain ⟨γ₂, Φ₂, L₂, hu₂⟩ := hp.exists_isEndLift_of_chart hι hv₂
    (isOpenEmbedding_discChart he (-1)) (hc (-1)) (discChart_exp_mem_range hV (Or.inr rfl))
    (z₀ := w₂ 0) (u₀ := u₀) (hs₀.trans (hw₂ 0 h0L).symm)
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2
  have hc₁ : ContinuousOn (Φ₁ ∘ w₁) lens := fun z hz =>
    (L₁.continuous_lift.continuousAt.comp ((ContinuousAt.comp (g := discLog) (f := fun z => 1 - z)
      (continuousAt_discLog (h₁ z hz).1 (h₁ z hz).2) (continuousAt_const.sub continuousAt_id)).add
      continuousAt_const)).continuousWithinAt
  have hc₂ : ContinuousOn (Φ₂ ∘ w₂) lens := fun z hz =>
    (L₂.continuous_lift.continuousAt.comp (ContinuousAt.comp (g := discLog) (f := fun z => 1 + z)
      (continuousAt_discLog (h₂ z hz).1 (h₂ z hz).2)
      (continuousAt_const.add continuousAt_id))).continuousWithinAt
  have hagree : ∀ z ∈ lens, Φ₁ (w₁ z) = Φ₂ (w₂ z) := cov.eqOn_of_comp_eqOn hL hc₁ hc₂
    (fun z hz => hι.injective (by
      simp only [Function.comp_apply, L₁.proj_apply, L₂.proj_apply, hw₁ z hz, hw₂ z hz]))
    h0L (hu₁.trans hu₂.symm)
  -- the segment
  set x : ℝ → ℂ := fun t => ((2 * Real.sigmoid t - 1 : ℝ) : ℂ)
  have hxL : ∀ t, x t ∈ lens := fun t => by
    have h0 := Real.sigmoid_pos t
    have h1 := Real.sigmoid_lt_one t
    simp only [lens, mem_inter_iff, mem_ball_iff_norm, x]
    rw [show ((2 * Real.sigmoid t - 1 : ℝ) : ℂ) - 1 = ((2 * Real.sigmoid t - 2 : ℝ) : ℂ) by
        push_cast; ring,
      show ((2 * Real.sigmoid t - 1 : ℝ) : ℂ) - -1 = ((2 * Real.sigmoid t : ℝ) : ℂ) by
        push_cast; ring]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hxc : Continuous x := Complex.continuous_ofReal.comp
    ((continuous_const.mul continuous_sigmoid).sub continuous_const)
  let a : C(ℝ, ℍ) := ⟨fun t => Φ₁ (w₁ (x t)), hc₁.comp_continuous hxc hxL⟩
  -- the loop
  set π' : ℝ := 2 * Real.pi with hπ'
  set q : ℝ → ℂ := fun t => ellipsePoint (Circle.exp (π' * t))
  have hqc : Continuous q := continuous_ellipsePoint.comp (by fun_prop)
  have hmem : ∀ t, arcLoop e t ∈ range ι := fun t => (hV _).2 (ellipsePoint_ne _)
  choose ρ hρ using hmem
  have hρc : Continuous ρ := by
    rw [hι.isInducing.continuous_iff]
    exact (he.continuous.comp hqc).congr fun t => (hρ t).symm
  set v₁ : ℝ → ℂ := fun t => discLog (q t - 1)
  set v₂ : ℝ → ℂ := fun t => discLog (-q t - 1) + Real.pi * Complex.I
  have hre₁ : ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4), 0 ≤ ((Circle.exp (π' * t) : Circle) : ℂ).re :=
    fun t ht => by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [ht.1, Real.pi_pos],
        by nlinarith [ht.2, Real.pi_pos]⟩
  have hre₂ : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), ((Circle.exp (π' * t) : Circle) : ℂ).re ≤ 0 :=
    fun t ht => by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [ht.1, Real.pi_pos])
        (by nlinarith [ht.2, Real.pi_pos])
  have hv₁' : ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4), p (Φ₁ (v₁ t)) = ρ t ∧
      ContinuousAt (Φ₁ ∘ v₁) t := fun t ht => by
    obtain ⟨hs, hn⟩ := ellipsePoint_sub_one (hre₁ t ht)
    refine ⟨hι.injective ?_, L₁.continuous_lift.continuousAt.comp (ContinuousAt.comp (g := discLog)
      (f := fun t => q t - 1) (continuousAt_discLog hn hs)
      (hqc.continuousAt.sub continuousAt_const))⟩
    rw [L₁.proj_apply, hρ, discChart_exp_discLog _ hn (Complex.slitPlane_ne_zero hs)]
    simp [arcLoop, hπ']
  have hv₂' : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), p (Φ₂ (v₂ t)) = ρ t ∧
      ContinuousAt (Φ₂ ∘ v₂) t := fun t ht => by
    obtain ⟨hs, hn⟩ := neg_ellipsePoint_sub_one (hre₂ t ht)
    refine ⟨hι.injective ?_, L₂.continuous_lift.continuousAt.comp ((ContinuousAt.comp (g := discLog)
      (f := fun t => -q t - 1) (continuousAt_discLog hn hs)
      (hqc.continuousAt.neg.sub continuousAt_const)).add continuousAt_const)⟩
    simp only [v₂, L₂.proj_apply, hρ, discChart, Complex.exp_add, Complex.exp_pi_mul_I,
      mul_neg_one, univUnitBall_neg, smul_neg]
    rw [exp_discLog hn (Complex.slitPlane_ne_zero hs)]
    simp [arcLoop, hπ']
  obtain ⟨l, ⟨hl0, hl⟩, -⟩ := cov.existsUnique_continuousMap_lifts ⟨ρ, hρc⟩ (-1 / 4 : ℝ)
    (Φ₁ (v₁ (-1 / 4))) (hv₁' _ (left_mem_Icc.2 (by norm_num))).1
  have hl' : ∀ t, p (l t) = ρ t := fun t => congrFun hl t
  have hl₁ : ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4), l t = Φ₁ (v₁ t) := cov.eqOn_of_comp_eqOn
    isPreconnected_Icc l.continuous.continuousOn (fun t ht => (hv₁' t ht).2.continuousWithinAt)
    (fun t ht => (hl' t).trans (hv₁' t ht).1.symm) (left_mem_Icc.2 (by norm_num)) hl0
  have hI : ∀ {z : ℂ}, z.re = 0 → |z.im| ≤ 1 / 2 → z ∈ lens := fun {z} hr hi => by
    have hsq : z.im * z.im ≤ 1 / 4 := by nlinarith [abs_le.1 hi]
    constructor <;> rw [mem_ball_iff_norm, norm_lt_two_iff] <;> simp [hr] <;> nlinarith
  have hq : ∀ t θ : ℝ, π' * t = θ → q t = ⟨2 * Real.cos θ, Real.sin θ / 2⟩ := fun t θ hθ => by
    simp only [q, hθ, ellipsePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  have hq₁ : q (1 / 4) = ⟨0, 1 / 2⟩ := by rw [hq _ (Real.pi / 2) (by rw [hπ']; ring)]; simp
  have hq₂ : q (3 / 4) = ⟨0, -1 / 2⟩ := by
    rw [hq _ (Real.pi / 2 + Real.pi) (by rw [hπ']; ring)]
    simp [neg_div]
  have hq₀ : q (-1 / 4) = ⟨0, -1 / 2⟩ := by
    rw [hq _ (-(Real.pi / 2)) (by rw [hπ']; ring)]
    simp [neg_div]
  have hup : (⟨0, 1 / 2⟩ : ℂ) ∈ lens := hI rfl (by norm_num [abs_le])
  have hdown : (⟨0, -1 / 2⟩ : ℂ) ∈ lens := hI rfl (by norm_num [abs_le])
  -- over the crossing of the imaginary axis the coordinates differ by turns
  have htop₁ : v₁ (1 / 4) = w₁ ⟨0, 1 / 2⟩ := by
    simp only [v₁, w₁, hq₁]
    rw [← discLog_neg (h₁ _ hup).1 (by norm_num), neg_sub]
  have htop₂ : v₂ (1 / 4) = w₂ ⟨0, 1 / 2⟩ := by
    have h := discLog_neg (w := -((1 : ℂ) + ⟨0, 1 / 2⟩)) (by rw [norm_neg]; exact (h₂ _ hup).1)
      (by norm_num)
    rw [neg_neg] at h
    simp only [v₂, w₂, hq₁]
    rw [h, neg_add]
    ring_nf
  have hbot₁ : v₁ (-1 / 4) + 2 * Real.pi * Complex.I = w₁ ⟨0, -1 / 2⟩ := by
    have h := discLog_neg (w := (⟨0, -1 / 2⟩ : ℂ) - 1) (by rw [norm_sub_rev]; exact (h₁ _ hdown).1)
      (by norm_num)
    rw [neg_sub] at h
    simp only [v₁, w₁, hq₀, h]
    ring
  have hbot₂ : v₂ (3 / 4) = w₂ ⟨0, -1 / 2⟩ + 2 * Real.pi * Complex.I := by
    have h := discLog_neg (h₂ _ hdown).1 (by norm_num)
    simp only [v₂, w₂, hq₂]
    rw [show -(⟨0, -1 / 2⟩ : ℂ) - 1 = -(1 + ⟨0, -1 / 2⟩) by ring, h]
    ring
  have hl₂ : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), l t = Φ₂ (v₂ t) := cov.eqOn_of_comp_eqOn
    isPreconnected_Icc l.continuous.continuousOn (fun t ht => (hv₂' t ht).2.continuousWithinAt)
    (fun t ht => (hl' t).trans (hv₂' t ht).1.symm) (left_mem_Icc.2 (by norm_num)) (by
      rw [hl₁ _ (right_mem_Icc.2 (by norm_num)), htop₁, hagree _ hup, htop₂])
  have hM : γ₂ * γ₁ ∈ Δ := Δ.mul_mem L₂.mem L₁.mem
  have hstep : l (-1 / 4 + 1) = (γ₂ * γ₁) • l (-1 / 4) := by
    rw [show (-1 / 4 + 1 : ℝ) = 3 / 4 by norm_num, hl₂ _ (right_mem_Icc.2 (by norm_num)), hbot₂,
      L₂.apply_add, ← hagree _ hdown, ← hbot₁, L₁.apply_add,
      ← hl₁ _ (left_mem_Icc.2 (by norm_num)), mul_smul]
  have hρ1 : ∀ t, ρ (t + 1) = ρ t := fun t => hι.injective (by
    rw [hρ, hρ]
    simp [arcLoop, mul_add, Circle.exp_add])
  have hper : ∀ t, l (t + 1) = (γ₂ * γ₁) • l t := fun t =>
    congrFun (cov.eq_of_comp_eq (g₁ := fun t => l (t + 1)) (g₂ := fun t => (γ₂ * γ₁) • l t)
      (by fun_prop) ((continuous_const_smul _).comp l.continuous) (funext fun t => by
        simp only [Function.comp_apply]
        rw [hp.apply_smul hM, hl', hl', hρ1]) (-1 / 4) hstep) t
  refine ⟨γ₁, γ₂, Φ₁, Φ₂, l, a, L₁, L₂, fun t => by rw [hl', hρ], hper,
    fun t => (L₁.proj_apply _).trans (hw₁ _ (hxL t)), ⟨fun t => w₂ (x t), ?_, fun t => hagree _ (hxL t)⟩,
    ⟨fun t => w₁ (x t), ?_, fun t => rfl⟩⟩
  · refine tendsto_re_discLog ?_ (Eventually.of_forall fun t =>
      Complex.slitPlane_ne_zero (h₂ _ (hxL t)).2)
    simpa [x] using ((Complex.continuous_ofReal.tendsto _).comp
      (((Real.tendsto_sigmoid_atBot.const_mul 2).sub_const 1))).const_add (1 : ℂ)
  · simp only [w₁, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    refine tendsto_re_discLog ?_ (Eventually.of_forall fun t =>
      Complex.slitPlane_ne_zero (h₁ _ (hxL t)).2)
    have h := ((Complex.continuous_ofReal.tendsto _).comp
      (((Real.tendsto_sigmoid_atTop.const_mul 2).sub_const 1))).const_sub (1 : ℂ)
    norm_num at h ⊢
    simpa [x, Function.comp_def] using h

end Skein.RogerYang

end
