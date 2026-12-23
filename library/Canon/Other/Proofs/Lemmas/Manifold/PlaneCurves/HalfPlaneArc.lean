import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneChart
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.LongLine
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Arcs in the upper half plane

An arc in the closed upper half plane that meets the axis exactly at its ends, transversally, and
follows near them the semicircle on the ends, is carried onto the semicircle by a motion of the
plane with compact support in the open half plane. The open half plane is mapped onto the part
outside a semicircle by a diffeomorphism that is the identity outside a larger one.
-/

noncomputable section

open Complex Set Filter Function
open scoped Topology ContDiff Manifold

namespace Canon.PlaneCurves

/-- A smooth embedded arc in the closed upper half plane, parametrised by the unit interval, that
meets the real axis exactly at its ends and transversally. -/
structure IsHalfPlaneArc (u : ℝ → ℂ) : Prop where
  smooth : ∃ U, IsOpen U ∧ Icc (0 : ℝ) 1 ⊆ U ∧ ContDiffOn ℝ ∞ u U
  deriv_ne : ∀ t ∈ Icc (0 : ℝ) 1, deriv u t ≠ 0
  injOn : InjOn u (Icc 0 1)
  im_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (u t).im
  im_zero : (u 0).im = 0
  im_one : (u 1).im = 0
  transverse_zero : (deriv u 0).im ≠ 0
  transverse_one : (deriv u 1).im ≠ 0

namespace IsHalfPlaneArc

variable {u : ℝ → ℂ}

lemma contDiffAt (h : IsHalfPlaneArc u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ u t := by
  obtain ⟨U, hU, hsub, hu⟩ := h.smooth
  exact hu.contDiffAt (hU.mem_nhds (hsub ht))

lemma hasDerivAt (h : IsHalfPlaneArc u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt u (deriv u t) t :=
  ((h.contDiffAt ht).differentiableAt (by simp)).hasDerivAt

lemma continuousOn (h : IsHalfPlaneArc u) : ContinuousOn u (Icc 0 1) :=
  fun _ ht => (h.contDiffAt ht).continuousAt.continuousWithinAt

/-- The arc run backwards. -/
lemma reverse (h : IsHalfPlaneArc u) : IsHalfPlaneArc fun t => u (1 - t) := by
  obtain ⟨U, hU, hsub, hu⟩ := h.smooth
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hd : ∀ t, deriv (fun t => u (1 - t)) t = -deriv u (1 - t) := fun t =>
    deriv_comp_const_sub u 1 t
  refine ⟨⟨(fun t => 1 - t) ⁻¹' U, hU.preimage (by fun_prop), fun t ht => hsub (hmem t ht),
    hu.comp (contDiff_const.sub contDiff_id).contDiffOn fun t ht => ht⟩,
    fun t ht => by rw [hd]; exact neg_ne_zero.2 (h.deriv_ne _ (hmem t ht)),
    fun s hs t ht e => by linarith [h.injOn (hmem s hs) (hmem t ht) e],
    fun t ht => h.im_pos _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_, ?_, ?_, ?_⟩
  · simpa using h.im_one
  · simpa using h.im_zero
  · rw [hd]; simpa using h.transverse_one
  · rw [hd]; simpa using h.transverse_zero

/-- A diffeomorphism of the plane that keeps the open half plane and, near the axis, all heights
carries arcs to arcs. -/
lemma map (h : IsHalfPlaneArc u) {f g : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hgf : LeftInverse g f) (hpos : ∀ z : ℂ, 0 < z.im → 0 < (f z).im)
    (hreal : ∀ z : ℂ, z.im = 0 → ∀ᶠ w in 𝓝 z, (f w).im = w.im) : IsHalfPlaneArc (f ∘ u) := by
  obtain ⟨U, hU, hsub, hu⟩ := h.smooth
  have hfu : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (f ∘ u) (deriv (f ∘ u) t) t := fun t ht =>
    ((hf.contDiffAt.comp t (h.contDiffAt ht)).differentiableAt (by simp)).hasDerivAt
  have htr : ∀ t ∈ Icc (0 : ℝ) 1, (u t).im = 0 → (deriv (f ∘ u) t).im = (deriv u t).im :=
    fun t ht ht0 => by
    refine (imCLM.hasFDerivAt.comp_hasDerivAt t (hfu t ht)).unique
      ((imCLM.hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt ht)).congr_of_eventuallyEq ?_)
    exact (h.contDiffAt ht).continuousAt.eventually (hreal _ ht0)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨⟨U, hU, hsub, hf.comp_contDiffOn hu⟩, fun t ht e => ?_,
    fun s hs t ht e => h.injOn hs ht (hgf.injective e), fun t ht => hpos _ (h.im_pos t ht),
    (hreal _ h.im_zero).self_of_nhds.trans h.im_zero,
    (hreal _ h.im_one).self_of_nhds.trans h.im_one,
    by rw [htr 0 h0 h.im_zero]; exact h.transverse_zero,
    by rw [htr 1 h1 h.im_one]; exact h.transverse_one⟩
  have h2 := (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hfu t ht)
  rw [e, map_zero] at h2
  exact h.deriv_ne t ht ((h.hasDerivAt ht).unique
    (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => (hgf (u s)).symm)))

end IsHalfPlaneArc

/-- A motion with compact support in the open half plane keeps it. -/
lemma im_toFun_pos {T : LinkMotion 𝓘(ℝ, ℂ) ℂ} {K : Set ℂ} (hKH : K ⊆ upperHalfSet)
    (hfix : ∀ τ, ∀ x ∉ K, T.toFun τ x = x) (τ : ℝ) {z : ℂ} (hz : 0 < z.im) :
    0 < (T.toFun τ z).im := by
  by_contra hn
  have h : T.toFun τ z ∉ K := fun h => hn (hKH h)
  have := (LeftInverse.injective (T.left_inv τ)) (hfix τ _ h)
  rw [this] at hn
  exact hn hz

/-- A motion with compact support in the open half plane is still near the axis. -/
lemma eventually_toFun_eq {T : LinkMotion 𝓘(ℝ, ℂ) ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hKH : K ⊆ upperHalfSet) (hfix : ∀ τ, ∀ x ∉ K, T.toFun τ x = x) (τ : ℝ) {z : ℂ}
    (hz : z.im ≤ 0) : ∀ᶠ w in 𝓝 z, T.toFun τ w = w := by
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds
    (fun h => absurd (hKH h) (not_lt.2 hz) : z ∈ Kᶜ)] with w hw
  exact hfix τ w hw

lemma IsHalfPlaneArc.map_motion {u : ℝ → ℂ} (h : IsHalfPlaneArc u) {T : LinkMotion 𝓘(ℝ, ℂ) ℂ}
    {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ upperHalfSet)
    (hfix : ∀ τ, ∀ x ∉ K, T.toFun τ x = x) (τ : ℝ) : IsHalfPlaneArc (T.toFun τ ∘ u) :=
  h.map (T.contMDiff_toFun_apply τ).contDiff (T.contMDiff_invFun_apply τ).contDiff (T.left_inv τ)
    (fun _ hz => im_toFun_pos hKH hfix τ hz)
    fun z hz => (eventually_toFun_eq hK hKH hfix τ hz.le).mono fun w hw => by rw [hw]

/-- The closed semicircle of radius `c` about `m` in the upper half plane. -/
def semicircle (m c : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ ‖z - m‖ = c}

/-- In the upper half plane the semicircle is the image of the axis under the inverse chart. -/
lemma semicircle_eq {m c : ℝ} (hc : 0 < c) :
    semicircle m c = range (fun t : ℝ => semiChartInv m c t) ∪
      {((m - c : ℝ) : ℂ), ((m + c : ℝ) : ℂ)} := by
  ext z
  constructor
  · rintro ⟨hz0, hz⟩
    rcases hz0.eq_or_lt with h | h
    · right
      have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h.symm])
      rw [hz', ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hz
      rcases abs_choice (z.re - m) with e | e <;> rw [e] at hz
      · exact Or.inr (hz'.trans (by rw [show z.re = m + c by linarith]))
      · exact Or.inl (hz'.trans (by rw [show z.re = m - c by linarith]))
    · left
      refine ⟨(semiChart m c z).re, ?_⟩
      show semiChartInv m c ((semiChart m c z).re : ℂ) = z
      rw [show (((semiChart m c z).re : ℝ) : ℂ) = semiChart m c z from
        Complex.ext (by simp) (by simp [(semiChart_im_eq_zero_iff hc h).2 hz]),
        semiChartInv_semiChart hc h]
  · rintro (⟨t, rfl⟩ | rfl | rfl)
    · exact ⟨(semiChartInv_mem hc _).le, by simp [norm_semiChartInv_sub hc]⟩
    · exact ⟨by simp, by simp [abs_of_pos hc]⟩
    · exact ⟨by simp, by simp [abs_of_pos hc]⟩

/-- An arc that follows near its ends the semicircle on them is carried onto the semicircle by a
motion with compact support in the open half plane. -/
theorem IsHalfPlaneArc.exists_motion_semicircle {u : ℝ → ℂ} (hu : IsHalfPlaneArc u) {m c : ℝ}
    (hc : 0 < c) (h0 : u 0 = ((m - c : ℝ) : ℂ)) (h1 : u 1 = ((m + c : ℝ) : ℂ))
    (g0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖u t - m‖ = c) (g1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), ‖u t - m‖ = c) :
    ∃ (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) (K : Set ℂ), IsCompact K ∧ K ⊆ upperHalfSet ∧
      (∀ τ, ∀ x ∉ K, T.toFun τ x = x) ∧ T.toFun 1 '' (u '' Icc 0 1) = semicircle m c := by
  set p : ℝ → ℝ := fun s => 1 / 2 + Real.arctan s / Real.pi
  have hp : ContDiff ℝ ∞ p := contDiff_const.add (Real.contDiff_arctan.div_const _)
  have hpd : ∀ s, HasDerivAt p (1 / (1 + s ^ 2) / Real.pi) s := fun s =>
    ((Real.hasDerivAt_arctan s).div_const _).const_add _
  have hp01 : ∀ s, p s ∈ Ioo (0 : ℝ) 1 := fun s => by
    have h1' := Real.arctan_lt_pi_div_two s
    have h2' := Real.neg_pi_div_two_lt_arctan s
    have h3 : Real.arctan s / Real.pi < 1 / 2 := by rw [div_lt_iff₀ Real.pi_pos]; linarith
    have h4 : -(1 / 2) < Real.arctan s / Real.pi := by rw [lt_div_iff₀ Real.pi_pos]; linarith
    constructor <;> (simp only [p]; linarith)
  have hpinj : Injective p := fun a b e => Real.arctan_injective
    ((div_left_inj' Real.pi_ne_zero).1 (add_left_cancel e))
  have hsurj : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ s, p s = t := fun t ht => by
    refine ⟨Real.tan (Real.pi * (t - 1 / 2)), ?_⟩
    simp only [p]
    rw [Real.arctan_tan (by nlinarith [Real.pi_pos, ht.1]) (by nlinarith [Real.pi_pos, ht.2]),
      mul_div_cancel_left₀ _ Real.pi_ne_zero]
    ring
  have hH : ∀ s, u (p s) ∈ upperHalfSet := fun s => hu.im_pos _ (hp01 s)
  -- the arc seen in the chart
  set w : ℝ → ℂ := fun s => semiChart m c (u (p s))
  have hw : ContDiff ℝ ∞ w := contDiff_iff_contDiffAt.2 fun s =>
    ((contDiffOn_semiChart hc).contDiffAt (isOpen_upperHalfSet.mem_nhds (hH s))).comp s
      (f := fun s => u (p s)) ((hu.contDiffAt (Ioo_subset_Icc_self (hp01 s))).comp s hp.contDiffAt)
  have hwinj : Injective w := fun a b e => by
    have e' := congrArg (semiChartInv m c) e
    simp only [w, semiChartInv_semiChart hc (hH _)] at e'
    exact hpinj (hu.injOn (Ioo_subset_Icc_self (hp01 a)) (Ioo_subset_Icc_self (hp01 b)) e')
  have hwd : ∀ s, deriv w s ≠ 0 := fun s e => by
    have h2 := ((contDiff_semiChartInv (m := m) (c := c)).differentiable (by simp)
      (w s)).hasFDerivAt.comp_hasDerivAt s (hw.differentiable (by simp) s).hasDerivAt
    rw [e, map_zero] at h2
    have h3 : HasDerivAt (fun x => u (p x)) ((1 / (1 + s ^ 2) / Real.pi) • deriv u (p s)) s :=
      (hu.hasDerivAt (Ioo_subset_Icc_self (hp01 s))).scomp s (hpd s)
    have h4 : HasDerivAt (fun x => u (p x)) 0 s :=
      h2.congr_of_eventuallyEq (Eventually.of_forall fun x =>
        (semiChartInv_semiChart hc (hH x)).symm)
    exact smul_ne_zero (by positivity) (hu.deriv_ne _ (Ioo_subset_Icc_self (hp01 s)))
      (h3.unique h4)
  set R : ℝ → ℝ := fun s => (w s).re
  have hR : ContDiff ℝ ∞ R := reCLM.contDiff.comp hw
  have hRd : ∀ s, HasDerivAt R (deriv w s).re s := fun s =>
    reCLM.hasFDerivAt.comp_hasDerivAt s (hw.differentiable (by simp) s).hasDerivAt
  have hbot : Tendsto p atBot (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun s => (hp01 s).1⟩
    have := ((tendsto_nhdsWithin_iff.1 Real.tendsto_arctan_atBot).1.div_const Real.pi).const_add
      (1 / 2)
    rwa [neg_div, div_div, mul_comm 2 Real.pi, ← div_div, div_self Real.pi_ne_zero,
      ← sub_eq_add_neg, sub_self] at this
  have htop : Tendsto p atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun s => (hp01 s).2⟩
    have := ((tendsto_nhdsWithin_iff.1 Real.tendsto_arctan_atTop).1.div_const Real.pi).const_add
      (1 / 2)
    rwa [div_div, mul_comm 2 Real.pi, ← div_div, div_self Real.pi_ne_zero,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at this
  have hreal : ∀ᶠ s in atBot, (w s).im = 0 :=
    (hbot.eventually g0).mono fun s hs => (semiChart_im_eq_zero_iff hc (hH s)).2 hs
  have hreal' : ∀ᶠ s in atTop, (w s).im = 0 :=
    (htop.eventually g1).mono fun s hs => (semiChart_im_eq_zero_iff hc (hH s)).2 hs
  have hRbot : Tendsto R atBot atBot := by
    have hcont : Tendsto (fun t => (u t).re - m) (𝓝[>] (0 : ℝ)) (𝓝 (-c)) := by
      have : ContinuousAt (fun t => (u t).re - m) 0 := (continuous_re.continuousAt.comp
        (hu.contDiffAt (left_mem_Icc.2 zero_le_one)).continuousAt).sub continuousAt_const
      have h' := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [h0] using h'
    have him : Tendsto (fun t => (u t).im) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h' := (continuous_im.continuousAt.comp (hu.contDiffAt
          (left_mem_Icc.2 zero_le_one)).continuousAt).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa [hu.im_zero, comp_def] using h'
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using hu.im_pos t ht
    have := ((him.inv_tendsto_nhdsGT_zero).atTop_mul_neg (neg_lt_zero.2 hc) hcont).comp hbot
    refine this.congr fun s => ?_
    show (u (p s)).im⁻¹ * ((u (p s)).re - m) = (semiChart m c (u (p s))).re
    rw [semiChart, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, div_eq_inv_mul]
  have hRtop : Tendsto R atTop atTop := by
    have hcont : Tendsto (fun t => (u t).re - m) (𝓝[<] (1 : ℝ)) (𝓝 c) := by
      have : ContinuousAt (fun t => (u t).re - m) 1 := (continuous_re.continuousAt.comp
        (hu.contDiffAt (right_mem_Icc.2 zero_le_one)).continuousAt).sub continuousAt_const
      have h' := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      simpa [h1] using h'
    have him : Tendsto (fun t => (u t).im) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h' := (continuous_im.continuousAt.comp (hu.contDiffAt
          (right_mem_Icc.2 zero_le_one)).continuousAt).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
        simpa [hu.im_one, comp_def] using h'
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht using hu.im_pos t ht
    have := ((him.inv_tendsto_nhdsGT_zero).atTop_mul_pos hc hcont).comp htop
    refine this.congr fun s => ?_
    show (u (p s)).im⁻¹ * ((u (p s)).re - m) = (semiChart m c (u (p s))).re
    rw [semiChart, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, div_eq_inv_mul]
  obtain ⟨N, hN0, hNbot, hNtop⟩ : ∃ N : ℝ, 0 ≤ N ∧
      (∀ s < -N, (w s).im = 0 ∧ R s ≤ -2) ∧ ∀ s, N < s → (w s).im = 0 ∧ 2 ≤ R s := by
    obtain ⟨A, hA⟩ := eventually_atBot.1 (hreal.and (hRbot.eventually (eventually_le_atBot (-2))))
    obtain ⟨B, hB⟩ := eventually_atTop.1 (hreal'.and (hRtop.eventually (eventually_ge_atTop 2)))
    exact ⟨|A| + |B|, by positivity,
      fun s hs => hA s (by linarith [neg_abs_le A, abs_nonneg B]),
      fun s hs => hB s (by linarith [le_abs_self B, abs_nonneg A])⟩
  have hne : ∀ s, (∀ᶠ x in 𝓝 s, (w x).im = 0) → (deriv w s).re ≠ 0 := fun s hs hre => by
    refine hwd s (Complex.ext hre ?_)
    exact (imCLM.hasFDerivAt.comp_hasDerivAt s (hw.differentiable (by simp) s).hasDerivAt).unique
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hs)
  have hposbot : ∀ s < -N, 0 < (deriv w s).re := by
    intro s hs
    have hne' : ∀ x < -N, (deriv w x).re ≠ 0 := fun x hx => hne x
      (eventually_of_mem (Iio_mem_nhds hx) fun y hy => (hNbot y hy).1)
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Iio (-N))
      (fun x _ => (hRd x).hasDerivWithinAt) hne' with hneg | hpos
    · exfalso
      have hanti : StrictAntiOn R (Iio (-N)) := strictAntiOn_of_deriv_neg (convex_Iio _)
        hR.continuous.continuousOn fun x hx => by
          rw [interior_Iio] at hx; rw [(hRd x).deriv]; exact hneg x hx
      obtain ⟨x, hx, hxs⟩ := ((hRbot.eventually (eventually_le_atBot (R s))).and
        (eventually_lt_atBot s)).exists
      linarith [hanti (hxs.trans hs) hs hxs]
    · exact hpos s hs
  have hpostop : ∀ s, N < s → 0 < (deriv w s).re := by
    intro s hs
    have hne' : ∀ x ∈ Ioi N, (deriv w x).re ≠ 0 := fun x hx => hne x
      (eventually_of_mem (Ioi_mem_nhds (show N < x from hx)) fun y hy => (hNtop y hy).1)
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioi N)
      (fun x _ => (hRd x).hasDerivWithinAt) hne' with hneg | hpos
    · exfalso
      have hanti : StrictAntiOn R (Ioi N) := strictAntiOn_of_deriv_neg (convex_Ioi _)
        hR.continuous.continuousOn fun x hx => by
          rw [interior_Ioi] at hx; rw [(hRd x).deriv]; exact hneg x hx
      obtain ⟨x, hx, hxs⟩ := ((hRtop.eventually (eventually_ge_atTop (R s))).and
        (eventually_gt_atTop s)).exists
      linarith [hanti hs (hs.trans hxs) hxs]
    · exact hpos s hs
  -- a parameter that is the chart coordinate far out
  set β := Real.smoothTransition
  have hβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff
  have hβd : ∀ x, HasDerivAt β (deriv β x) x := fun x =>
    (hβ.differentiable (by simp) x).hasDerivAt
  have hβ0 : ∀ x ≤ 0, deriv β x = 0 := fun x hx => by
    refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => ?_)
    show β x ≤ β y
    simp only [β, Real.smoothTransition.zero_of_nonpos hx]
    exact Real.smoothTransition.nonneg _
  have hβm : ∀ x, 0 ≤ deriv β x := fun x => Real.smoothTransition.monotone.deriv_nonneg
  set η : ℝ → ℝ := fun s => β (s - N) + β (-s - N)
  set h : ℝ → ℝ := fun s => (1 - η s) * Real.arctan s + η s * R s
  have hh : ContDiff ℝ ∞ h := by
    have hη : ContDiff ℝ ∞ η := (hβ.comp (contDiff_id.sub contDiff_const)).add
      (hβ.comp (contDiff_id.neg.sub contDiff_const))
    exact ((contDiff_const.sub hη).mul Real.contDiff_arctan).add (hη.mul hR)
  have hhd : ∀ s, 0 < deriv h s := fun s => by
    have hηd : HasDerivAt η (deriv β (s - N) * 1 + deriv β (-s - N) * -1) s :=
      (((hβd _).comp s ((hasDerivAt_id s).sub_const N))).add
        ((hβd _).comp s ((hasDerivAt_id s).neg.sub_const N))
    have hd' := (((hasDerivAt_const s (1 : ℝ)).sub hηd).mul (Real.hasDerivAt_arctan s)).add
      (hηd.mul (hRd s))
    rw [show deriv h s = _ from hd'.deriv]
    have ha : 0 < 1 / (1 + s ^ 2) := by positivity
    have hab : |Real.arctan s| < 2 := abs_lt.2
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan s, Real.pi_le_four],
        by linarith [Real.arctan_lt_pi_div_two s, Real.pi_le_four]⟩
    obtain ⟨ha1, ha2⟩ := abs_lt.1 hab
    simp only [η, Pi.sub_apply]
    rcases lt_trichotomy s (-N) with hs | hs | hs
    · obtain ⟨-, hr⟩ := hNbot s hs
      rw [hβ0 (s - N) (by linarith), show β (s - N) = 0 from
        Real.smoothTransition.zero_of_nonpos (by linarith)]
      have e1 := hβm (-s - N)
      have e2 : 0 ≤ β (-s - N) := Real.smoothTransition.nonneg _
      have e3 : β (-s - N) ≤ 1 := Real.smoothTransition.le_one _
      have e4 := hposbot s hs
      rcases e2.eq_or_lt with e2' | e2'
      · rw [← e2']; nlinarith
      · nlinarith [mul_pos e2' e4]
    · rw [hβ0 (s - N) (by linarith), hβ0 (-s - N) (by linarith),
        show β (s - N) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith),
        show β (-s - N) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]
      linarith
    · rw [hβ0 (-s - N) (by linarith), show β (-s - N) = 0 from
        Real.smoothTransition.zero_of_nonpos (by linarith)]
      rcases le_or_gt s N with hs' | hs'
      · rw [hβ0 (s - N) (by linarith), show β (s - N) = 0 from
          Real.smoothTransition.zero_of_nonpos (by linarith)]
        linarith
      · obtain ⟨-, hr⟩ := hNtop s hs'
        have e1 := hβm (s - N)
        have e2 : 0 ≤ β (s - N) := Real.smoothTransition.nonneg _
        have e3 : β (s - N) ≤ 1 := Real.smoothTransition.le_one _
        have e4 := hpostop s hs'
        rcases e2.eq_or_lt with e2' | e2'
        · rw [← e2']; nlinarith
        · nlinarith [mul_pos e2' e4]
  have hheq : ∀ s, N + 1 ≤ |s| → h s = R s := fun s hs => by
    have : η s = 1 := by
      rcases le_abs'.1 hs with e | e
      · simp [η, β, Real.smoothTransition.zero_of_nonpos (show s - N ≤ 0 by linarith),
          Real.smoothTransition.one_of_one_le (show 1 ≤ -s - N by linarith)]
      · simp [η, β, Real.smoothTransition.zero_of_nonpos (show -s - N ≤ 0 by linarith),
          Real.smoothTransition.one_of_one_le (show 1 ≤ s - N by linarith)]
    simp [h, this]
  have hhtop : Tendsto h atTop atTop := hRtop.congr' (by
    filter_upwards [eventually_ge_atTop (N + 1)] with s hs
    exact (hheq s (hs.trans (le_abs_self s))).symm)
  have hhbot : Tendsto h atBot atBot := hRbot.congr' (by
    filter_upwards [eventually_le_atBot (-(N + 1))] with s hs
    exact (hheq s (by linarith [neg_le_abs s])).symm)
  obtain ⟨k, hk, hkh, hhk⟩ := exists_smooth_inverse hh hhd hhtop hhbot
  set g : ℝ → ℂ := fun t => w (k t)
  have hkd : ∀ t, deriv k t ≠ 0 := fun t e => by
    have h2 := (hh.differentiable (by simp) (k t)).hasDerivAt.comp t
      (hk.differentiable (by simp) t).hasDerivAt
    rw [e, mul_zero] at h2
    exact zero_ne_one ((h2.congr_of_eventuallyEq
      (Eventually.of_forall fun x => (hhk x).symm)).unique (hasDerivAt_id t))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -(N + 1)) (b := N + 1)).exists_bound_of_continuousOn
    hh.continuous.continuousOn
  obtain ⟨T, ⟨K, hK, hKfix⟩, hT⟩ := exists_motion_line (g := g) (hw.comp hk)
    (hwinj.comp hhk.injective)
    (fun t => by
      rw [show g = w ∘ k from rfl, ((hw.differentiable (by simp) (k t)).hasDerivAt.scomp t
        (hk.differentiable (by simp) t).hasDerivAt).deriv]
      exact smul_ne_zero (hkd t) (hwd _)) (R := B + 1) fun t ht => by
      have hkt : N + 1 < |k t| := by
        by_contra hn
        have := hB (k t) (abs_le.1 (not_lt.1 hn))
        rw [hhk t, Real.norm_eq_abs] at this
        linarith
      have him : (w (k t)).im = 0 := by
        rcases lt_abs.1 hkt with e | e
        · exact (hNtop _ (by linarith)).1
        · exact (hNbot _ (by linarith)).1
      have hre : (w (k t)).re = t := (hheq _ hkt.le).symm.trans (hhk t)
      exact Complex.ext (by simpa [g] using hre) (by simpa [g] using him)
  have hKfix' : ∀ τ, ∀ x ∉ K, T.symm.toFun τ x = x := fun τ x hx => by
    show T.invFun τ x = x
    conv_lhs => rw [← hKfix τ x hx]
    exact T.left_inv τ x
  obtain ⟨T', hT'fix, hT'⟩ := exists_motion_conj isOpen_univ isOpen_upperHalfSet
    (e := semiChartInv m c) (e' := semiChart m c) contDiff_semiChartInv.contDiffOn
    (contDiffOn_semiChart hc) (fun x _ => semiChartInv_mem hc x) (fun _ _ => mem_univ _)
    (fun x _ => semiChart_semiChartInv hc x) (fun y hy => semiChartInv_semiChart hc hy) T.symm
    hK (subset_univ _) hKfix'
  have hK'sub : semiChartInv m c '' K ⊆ upperHalfSet :=
    image_subset_iff.2 fun x _ => semiChartInv_mem hc x
  refine ⟨T', semiChartInv m c '' K, hK.image contDiff_semiChartInv.continuous, hK'sub, hT'fix, ?_⟩
  have hend : ∀ x : ℝ, T'.toFun 1 (x : ℂ) = x := fun x => hT'fix 1 _ fun hx => by
    have h' : (0 : ℝ) < (x : ℂ).im := hK'sub hx
    rw [ofReal_im] at h'
    exact lt_irrefl _ h'
  have key : ∀ t, T'.toFun 1 (u (p (k t))) = semiChartInv m c t := fun t => by
    rw [← semiChartInv_semiChart hc (hH (k t)), hT' 1 _ (mem_univ _)]
    congr 1
    show T.invFun 1 (g t) = t
    rw [← hT t, T.left_inv]
  rw [semicircle_eq hc]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rcases ht.1.eq_or_lt with e | e
    · exact .inr (.inl (by rw [← e, h0]; exact hend _))
    rcases ht.2.eq_or_lt with e' | e'
    · exact .inr (.inr (by rw [e', h1]; exact hend _))
    obtain ⟨s, rfl⟩ := hsurj t ⟨e, e'⟩
    exact .inl ⟨h s, by show semiChartInv m c (h s : ℝ) = _; rw [← key, hkh s]⟩
  · rintro _ (⟨t, rfl⟩ | rfl | rfl)
    · exact ⟨_, ⟨_, Ioo_subset_Icc_self (hp01 (k t)), rfl⟩, key t⟩
    · exact ⟨_, ⟨0, left_mem_Icc.2 zero_le_one, h0⟩, hend _⟩
    · exact ⟨_, ⟨1, right_mem_Icc.2 zero_le_one, h1⟩, hend _⟩

/-- The open half plane is carried onto its part outside a semicircle by a diffeomorphism that is
the identity outside a larger semicircle. -/
theorem exists_embedding_outside {m c ρ : ℝ} (hc : 0 < c) (hcρ : c < ρ) :
    ∃ e e' : ℂ → ℂ, ContDiffOn ℝ ∞ e upperHalfSet ∧
      ContDiffOn ℝ ∞ e' (upperHalfSet ∩ {z | c < ‖z - m‖}) ∧
      MapsTo e upperHalfSet (upperHalfSet ∩ {z | c < ‖z - m‖}) ∧
      MapsTo e' (upperHalfSet ∩ {z | c < ‖z - m‖}) upperHalfSet ∧
      (∀ x ∈ upperHalfSet, e' (e x) = x) ∧
      (∀ y ∈ upperHalfSet ∩ {z | c < ‖z - m‖}, e (e' y) = y) ∧
      ∀ x ∈ upperHalfSet, ρ ≤ ‖x - m‖ → e x = x := by
  set B := Real.log (ρ / c)
  have hB : 0 < B := Real.log_pos ((one_lt_div hc).2 hcρ)
  set M := B - Real.log (B / 2)
  set β : ℝ → ℝ := fun b => Real.smoothTransition ((b - B / 2) / (B / 2))
  have hβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  set f : ℝ → ℝ := fun b => (1 - β b) * Real.exp (b - M) + β b * b
  have hf : ContDiff ℝ ∞ f := ((contDiff_const.sub hβ).mul
    (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const))).add (hβ.mul contDiff_id)
  have hβ0 : ∀ b ≤ B / 2, β b = 0 := fun b hb =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))
  have hβ1 : ∀ b, B ≤ b → β b = 1 := fun b hb =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hfpos : ∀ b, 0 < f b := fun b => by
    rcases le_or_gt b (B / 2) with hb | hb
    · simp only [f, hβ0 b hb, sub_zero, one_mul, zero_mul, add_zero]; exact Real.exp_pos _
    · have e1 : 0 ≤ β b := Real.smoothTransition.nonneg _
      have e2 : β b ≤ 1 := Real.smoothTransition.le_one _
      rcases e1.eq_or_lt with e1' | e1'
      · simp only [f, ← e1', sub_zero, one_mul, zero_mul, add_zero]; exact Real.exp_pos _
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (Real.exp_pos _).le)
          (mul_pos e1' (by linarith))
  have hfd : ∀ b, 0 < deriv f b := fun b => by
    have hd' := (((hasDerivAt_const b (1 : ℝ)).sub
      (hβ.differentiable (by simp) b).hasDerivAt).mul
        ((Real.hasDerivAt_exp (b - M)).comp b ((hasDerivAt_id b).sub_const M))).add
      ((hβ.differentiable (by simp) b).hasDerivAt.mul (hasDerivAt_id b))
    rw [show deriv f b = _ from hd'.deriv]
    have e1 : 0 ≤ β b := Real.smoothTransition.nonneg _
    have e2 : β b ≤ 1 := Real.smoothTransition.le_one _
    have e3 := Real.exp_pos (b - M)
    have e4 : 0 ≤ deriv β b * (b - Real.exp (b - M)) := by
      rcases le_or_gt b (B / 2) with hb | hb
      · rw [show deriv β b = 0 from IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => by
          show β b ≤ β y
          rw [hβ0 b hb]; exact Real.smoothTransition.nonneg _), zero_mul]
      rcases le_or_gt B b with hb' | hb'
      · rw [show deriv β b = 0 from IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => by
          show β y ≤ β b
          rw [hβ1 b hb']; exact Real.smoothTransition.le_one _), zero_mul]
      refine mul_nonneg (Monotone.deriv_nonneg fun x y hxy => Real.smoothTransition.monotone
        (div_le_div_of_nonneg_right (by linarith) (by linarith))) ?_
      have : Real.exp (b - M) ≤ B / 2 := by
        rw [← Real.exp_log (show 0 < B / 2 by linarith)]
        exact Real.exp_le_exp.2 (by simp only [M]; linarith)
      linarith
    simp only [Pi.sub_apply, comp_apply, id_eq, mul_one]
    rcases e1.eq_or_lt with e1' | e1'
    · rw [← e1']; nlinarith
    · nlinarith
  have hlf : ContDiff ℝ ∞ fun b => Real.log (f b) := hf.log fun b => (hfpos b).ne'
  obtain ⟨k, hk, hkl, hlk⟩ := exists_smooth_inverse hlf (fun b => by
    rw [((hf.differentiable (by simp) b).hasDerivAt.log (hfpos b).ne').deriv]
    exact div_pos (hfd b) (hfpos b))
    (Real.tendsto_log_atTop.congr' (by
      filter_upwards [eventually_ge_atTop B] with b hb
      simp [f, hβ1 b hb]))
    ((tendsto_atBot_add_const_right _ (-M) tendsto_id).congr' (by
      filter_upwards [eventually_le_atBot (B / 2)] with b hb
      simp [f, hβ0 b hb, Real.log_exp, sub_eq_add_neg]))
  set F : ℂ → ℂ := fun w => (w.re : ℂ) + (f w.im : ℝ) * I
  set F' : ℂ → ℂ := fun w => (w.re : ℂ) + (k (Real.log w.im) : ℝ) * I
  have hF : ContDiff ℝ ∞ F := (ofRealCLM.contDiff.comp reCLM.contDiff).add
    ((ofRealCLM.contDiff.comp (hf.comp imCLM.contDiff)).mul contDiff_const)
  have hlogpos : ∀ z ∈ upperHalfSet ∩ {z : ℂ | c < ‖z - m‖}, 0 < (semiChart m c z).im := by
    rintro z ⟨-, hz⟩
    have : (semiChart m c z).im = Real.log (‖z - m‖ / c) := by simp [semiChart]
    rw [this]
    exact Real.log_pos ((one_lt_div hc).2 hz)
  refine ⟨fun z => semiChartInv m c (F (semiChart m c z)),
    fun z => semiChartInv m c (F' (semiChart m c z)),
    contDiff_semiChartInv.comp_contDiffOn (hF.comp_contDiffOn (contDiffOn_semiChart hc)),
    ?_, fun z hz => ⟨semiChartInv_mem hc _, ?_⟩, fun z hz => semiChartInv_mem hc _,
    fun z hz => ?_, fun z hz => ?_, fun z hz hzρ => ?_⟩
  · intro z hz
    have hat := (contDiffOn_semiChart (m := m) hc).contDiffAt (isOpen_upperHalfSet.mem_nhds hz.1)
    exact (contDiff_semiChartInv.contDiffAt.comp z
      (((ofRealCLM.contDiff.comp reCLM.contDiff).contDiffAt.comp z hat).add
        ((ofRealCLM.contDiff.contDiffAt.comp z (hk.contDiffAt.comp z
          ((imCLM.contDiff.contDiffAt.comp z hat).log (hlogpos z hz).ne'))).mul
            contDiffAt_const))).contDiffWithinAt
  · show c < ‖semiChartInv m c (F _) - m‖
    rw [norm_semiChartInv_sub hc]
    simpa [F] using lt_mul_of_one_lt_right hc (Real.one_lt_exp_iff.2 (hfpos _))
  · show semiChartInv m c (F' (semiChart m c (semiChartInv m c (F _)))) = z
    rw [semiChart_semiChartInv hc, show F' (F (semiChart m c z)) = semiChart m c z from
      Complex.ext (by simp [F, F']) (by simpa [F, F'] using hkl (semiChart m c z).im),
      semiChartInv_semiChart hc hz]
  · show semiChartInv m c (F (semiChart m c (semiChartInv m c (F' _)))) = z
    have hfk : f (k (Real.log (semiChart m c z).im)) = (semiChart m c z).im := by
      rw [← Real.exp_log (hfpos _)]
      exact (congrArg Real.exp (hlk _)).trans (Real.exp_log (hlogpos z hz))
    rw [semiChart_semiChartInv hc, show F (F' (semiChart m c z)) = semiChart m c z from
      Complex.ext (by simp [F, F']) (by simpa [F, F'] using hfk),
      semiChartInv_semiChart hc hz.1]
  · show semiChartInv m c (F (semiChart m c z)) = z
    have hb : B ≤ (semiChart m c z).im := by
      rw [show (semiChart m c z).im = Real.log (‖z - m‖ / c) by simp [semiChart]]
      exact Real.log_le_log (div_pos (hc.trans hcρ) hc) (div_le_div_of_nonneg_right hzρ hc.le)
    rw [show F (semiChart m c z) = semiChart m c z from
      Complex.ext (by simp [F]) (by simp [F, f, hβ1 _ hb]), semiChartInv_semiChart hc hz]

end Canon.PlaneCurves

end
