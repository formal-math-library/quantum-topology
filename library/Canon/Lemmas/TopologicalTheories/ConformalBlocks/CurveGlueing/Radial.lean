/-
A radial squash of a closed ball onto its centre.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Squashing a closed ball onto its centre

A radial diffeomorphism of the outside of the closed unit ball onto the punctured space which is
the logarithm of the radius near the unit sphere and the identity far from it.

## Main results

* `FarTopology.ConformalBlocks.CurveGlueing.exists_radial_squash`: the squash.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FarTopology.ConformalBlocks.CurveGlueing

/-- A profile on radii above one: the logarithm up to `a`, the identity from `b` on, with positive
derivative. -/
theorem exists_log_profile {a b : ℝ} (hab : a < b) :
    ∃ κ : ℝ → ℝ, ContDiffOn ℝ ∞ κ (Ioi 1) ∧ (∀ s ∈ Ioi (1 : ℝ), 0 < deriv κ s) ∧
      (∀ s, s ≤ a → κ s = Real.log s) ∧ ∀ s, b ≤ s → κ s = s := by
  set β : ℝ → ℝ := fun s => Real.smoothTransition ((s - a) / (b - a))
  have hβ : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hβm : Monotone β := fun x y hxy => Real.smoothTransition.monotone
    ((div_le_div_iff_of_pos_right (sub_pos.2 hab)).2 (by linarith))
  refine ⟨fun s => (1 - β s) * Real.log s + β s * s, ?_, fun s hs => ?_, fun s hs => ?_,
    fun s hs => ?_⟩
  · refine ((contDiffOn_const.sub hβ.contDiffOn).mul (Real.contDiffOn_log.mono ?_)).add
      (hβ.contDiffOn.mul contDiffOn_id)
    exact fun x hx => (zero_lt_one.trans hx).ne'
  · have hs0 : (0 : ℝ) < s := zero_lt_one.trans hs
    have hd := (((hasDerivAt_const s (1 : ℝ)).sub (hβ.differentiable (by simp) s).hasDerivAt).mul
      (Real.hasDerivAt_log hs0.ne')).add
      ((hβ.differentiable (by simp) s).hasDerivAt.mul (hasDerivAt_id s))
    have h1 : 0 ≤ deriv β s := hβm.deriv_nonneg
    have h2 := Real.log_le_sub_one_of_pos hs0
    have h3 : 0 ≤ β s := Real.smoothTransition.nonneg _
    have h4 : β s ≤ 1 := Real.smoothTransition.le_one _
    rw [show deriv (fun s => (1 - β s) * Real.log s + β s * s) s = _ from hd.deriv]
    have h5 : 0 < (1 - β s) * s⁻¹ + β s * 1 := by
      rcases h4.eq_or_lt with h | h
      · rw [h]; norm_num
      · have : 0 < (1 - β s) * s⁻¹ := mul_pos (sub_pos.2 h) (inv_pos.2 hs0)
        linarith [mul_one (β s)]
    simp only [Pi.sub_apply, zero_sub, id_eq] at *
    nlinarith [mul_nonneg h1 (by linarith : (0 : ℝ) ≤ s - Real.log s)]
  · have : β s = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 hab).le)
    simp [this]
  · have : β s = 1 := Real.smoothTransition.one_of_one_le
      (by rw [le_div_iff₀ (sub_pos.2 hab)]; linarith)
    simp [this]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The squash**: a diffeomorphism of the outside of the closed unit ball onto the complement of
the centre, the logarithm of the radius up to `a` and the identity from `b` on. -/
theorem exists_radial_squash {a b : ℝ} (ha : 1 < a) (hab : a < b) :
    ∃ K : E → E, (∀ x, 1 < ‖x‖ → IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ K x) ∧
      BijOn K {x | 1 < ‖x‖} {0}ᶜ ∧ (∀ x, 1 < ‖x‖ → ‖x‖ < b → ‖K x‖ < b) ∧
      (∀ x, b ≤ ‖x‖ → K x = x) ∧ ∀ x, ‖x‖ ≤ a → K x = (Real.log ‖x‖ / ‖x‖) • x := by
  obtain ⟨κ, hκ, hκd, hlog, hid⟩ := exists_log_profile hab
  have hb : 1 < b := ha.trans hab
  have hmono : StrictMonoOn κ (Ioi 1) := strictMonoOn_of_deriv_pos (convex_Ioi 1) hκ.continuousOn
    fun x hx => hκd x (interior_subset hx)
  have hpos : ∀ s, 1 < s → 0 < κ s := fun s hs => by
    obtain ⟨u, hu1, hu2⟩ := exists_between (lt_min hs ha)
    have h := hmono hu1 hs (hu2.trans_le (min_le_left _ _))
    rw [hlog u (hu2.le.trans (min_le_right _ _))] at h
    exact (Real.log_pos hu1).trans h
  set K : E → E := fun x => (κ ‖x‖ / ‖x‖) • x
  have hnorm : ∀ x, 1 < ‖x‖ → ‖K x‖ = κ ‖x‖ := fun x hx => by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hpos _ hx).le (norm_nonneg _)),
      div_mul_cancel₀ _ (zero_lt_one.trans hx).ne']
  have hU : IsOpen {x : E | 1 < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hKid : ∀ x, b ≤ ‖x‖ → K x = x := fun x hx => by
    simp only [K, hid _ hx, div_self ((zero_lt_one.trans (hb.trans_le hx)).ne'), one_smul]
  refine ⟨K, fun x hx => ?_, ⟨fun x hx => ?_, fun x hx y hy h => ?_, fun w hw => ?_⟩,
    fun x hx hxb => ?_, hKid, fun x hx => by simp only [K, hlog _ hx]⟩
  · -- the differential is injective
    have hcd : ∀ y ∈ {x : E | 1 < ‖x‖}, ContDiffAt ℝ ∞ K y := fun y hy => by
      have hy0 : y ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hy)
      exact (((hκ.contDiffAt (Ioi_mem_nhds hy)).comp y (contDiffAt_norm ℝ hy0)).div
        (contDiffAt_norm ℝ hy0) (norm_ne_zero_iff.2 hy0)).smul contDiffAt_id
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (by filter_upwards [hU.mem_nhds hx] with y hy using (hcd y hy).contMDiffAt) ?_
    rw [mfderiv_eq_fderiv]
    have hx0 : x ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hx)
    set s := ‖x‖ with hs
    have hspos : 0 < s := zero_lt_one.trans hx
    have hn : HasFDerivAt (fun y : E => ‖y‖) (s⁻¹ • innerSL ℝ x) x := by
      have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).sqrt (by positivity)
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun y => (Real.sqrt_sq (norm_nonneg y)).symm)
      ext v
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
        nsmul_eq_mul, ← hs]
      push_cast
      field_simp
      rw [Real.sqrt_sq hspos.le]
    have hκs : HasDerivAt κ (deriv κ s) s :=
      ((hκ.differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
    have hf : HasDerivAt (fun u => κ u / u) ((deriv κ s * s - κ s * 1) / s ^ 2) s :=
      hκs.div (hasDerivAt_id s) hspos.ne'
    have hd : HasFDerivAt K ((κ s / s) • ContinuousLinearMap.id ℝ E +
        (((deriv κ s * s - κ s * 1) / s ^ 2) • (s⁻¹ • innerSL ℝ x)).smulRight x) x :=
      (hf.comp_hasFDerivAt x hn).smul (hasFDerivAt_id x)
    rw [hd.fderiv]
    have hinj : ∀ v : E, (κ s / s) • v +
        ((deriv κ s * s - κ s) / s ^ 2 * (s⁻¹ * ⟪x, v⟫)) • x = 0 → v = 0 := fun v hv => by
      have h := congrArg (fun w => ⟪x, w⟫) hv
      simp only [inner_add_right, inner_smul_right, inner_zero_right,
        real_inner_self_eq_norm_sq] at h
      have hxv : deriv κ s * ⟪x, v⟫ = 0 := by
        rw [← hs] at h
        field_simp at h
        rw [mul_zero, add_sub_cancel, mul_left_comm, mul_eq_zero] at h
        exact (mul_comm _ _).trans (h.resolve_left hspos.ne')
      rcases mul_eq_zero.1 hxv with h0 | h0
      · exact absurd h0 (hκd s hx).ne'
      · rw [h0, mul_zero, mul_zero, zero_smul, add_zero, smul_eq_zero] at hv
        exact hv.resolve_left (div_pos (hpos s hx) hspos).ne'
    have hinj' : Injective ((κ s / s) • ContinuousLinearMap.id ℝ E +
        (((deriv κ s * s - κ s * 1) / s ^ 2) • (s⁻¹ • innerSL ℝ x)).smulRight x) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => hinj v ?_
      simpa [mul_one, smul_smul, mul_assoc] using hv
    exact ⟨hinj', LinearMap.surjective_of_injective
      (f := ((κ s / s) • ContinuousLinearMap.id ℝ E +
        (((deriv κ s * s - κ s * 1) / s ^ 2) • (s⁻¹ • innerSL ℝ x)).smulRight x).toLinearMap)
      hinj'⟩
  · have h := hnorm x hx
    intro h0
    rw [mem_singleton_iff.1 h0, norm_zero] at h
    exact (hpos _ hx).ne h
  · have hn : ‖x‖ = ‖y‖ := hmono.injOn hx hy (by rw [← hnorm x hx, ← hnorm y hy, h])
    simp only [K, hn] at h
    exact smul_right_injective E (div_pos (hpos _ hy) (zero_lt_one.trans hy)).ne' h
  · have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
    obtain ⟨u, hu1, hu⟩ : ∃ u, 1 < u ∧ κ u = ‖w‖ := by
      rcases le_or_gt b ‖w‖ with hwb | hwb
      · exact ⟨_, hb.trans_le hwb, hid _ hwb⟩
      · obtain ⟨u₀, hu₀, hu₀'⟩ := exists_between
          (lt_min ha (Real.one_lt_exp_iff.2 hw0) : (1 : ℝ) < min a (Real.exp ‖w‖))
        have hlow : κ u₀ ≤ ‖w‖ := by
          rw [hlog _ (hu₀'.le.trans (min_le_left _ _))]
          exact (Real.log_le_iff_le_exp (zero_lt_one.trans hu₀)).2
            (hu₀'.le.trans (min_le_right _ _))
        have hub : u₀ ≤ b := (hu₀'.le.trans (min_le_left _ _)).trans hab.le
        obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hub
          (hκ.continuousOn.mono fun z hz => hu₀.trans_le hz.1)
          ⟨hlow, by rw [hid b le_rfl]; exact hwb.le⟩
        exact ⟨u, hu₀.trans_le hu.1, hue⟩
    have hu0 : 0 < u := zero_lt_one.trans hu1
    have hn : ‖(u / ‖w‖) • w‖ = u := by
      rw [norm_smul, Real.norm_of_nonneg (div_pos hu0 hw0).le, div_mul_cancel₀ _ hw0.ne']
    refine ⟨(u / ‖w‖) • w, by simpa [hn] using hu1, ?_⟩
    simp only [K, hn, hu, smul_smul, one_smul,
      div_mul_div_cancel₀ hu0.ne', div_self hw0.ne']
  · rw [hnorm x hx]
    calc κ ‖x‖ < κ b := hmono hx hb hxb
      _ = b := hid b le_rfl

end FarTopology.ConformalBlocks.CurveGlueing

end
