/-
The coordinate of the page of an ellipsoid.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Chart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CutInverse

/-!
# The coordinate of the page

The lines of an ellipsoid off the short orbit meet a disc, the page, once in each turn. There is a
diffeomorphism of the disc onto the plane for which the almost complex structure is a product.

## Main definition

* `SeibergWitten.HeegaardPlug.spreadPage`: the map of the disc onto the plane.

## Main result

* `SeibergWitten.HeegaardPlug.exists_pageCoord`: this is a diffeomorphism.
-/

open Complex Filter Manifold Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {T x : ℝ} {p : ℂ}

/-- The logarithm of the scale of the page map. -/
def pageExp (T x : ℝ) : ℝ := -(T * cutLog (1 - x) + cutPrim x) / 2

/-- Its derivative. -/
def pageSlope (T x : ℝ) : ℝ := (T * ((1 - x)⁻¹ - cutInv (1 - x)) - cutInv x) / 2

private theorem hasDerivAt_pageExp (T : ℝ) (hx : x < 1) :
    HasDerivAt (pageExp T) (pageSlope T x) x := by
  have h := (hasDerivAt_cutLog (sub_pos.2 hx).ne').comp_const_sub 1 x
  refine ((((h.const_mul T).add (hasDerivAt_cutPrim x)).neg).div_const 2).congr_deriv ?_
  rw [pageSlope]
  ring

theorem one_add_pageSlope (T : ℝ) (hx : x < 1) :
    1 + 2 * x * pageSlope T x = frameArea T x (1 - x) / (1 - x) := by
  have h := cutInv_mul_add (add_sub_cancel x 1)
  have h1 : 1 - x ≠ 0 := (sub_pos.2 hx).ne'
  rw [pageSlope, frameArea]
  field_simp
  linear_combination -(x * T + 1 - x) * h

/-- The map of the page onto the plane. -/
def spreadPage (T : ℝ) (p : ℂ) : ℂ := Real.exp (pageExp T (‖p‖ ^ 2 / 4)) * p

theorem spreadPage_of_lt (T : ℝ) (hp : ‖p‖ < 1) : spreadPage T p = p := by
  have h1 : ‖p‖ ^ 2 / 4 < 1 / 4 := by nlinarith [norm_nonneg p]
  rw [spreadPage, pageExp, cutPrim_of_le (by linarith), cutLog_of_ge (by linarith)]
  simp

theorem spreadPage_mul (T : ℝ) {c : ℂ} (hc : ‖c‖ = 1) (p : ℂ) :
    spreadPage T (c * p) = c * spreadPage T p := by
  rw [spreadPage, spreadPage, norm_mul, hc, one_mul]
  ring

/-- The radius in the plane of the points of the page at the distance `r` from the long orbit. -/
private def pageRadius (T r : ℝ) : ℝ := Real.exp (pageExp T (r ^ 2 / 4)) * r

private theorem norm_spreadPage (T : ℝ) (p : ℂ) : ‖spreadPage T p‖ = pageRadius T ‖p‖ := by
  rw [spreadPage, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), pageRadius]

private theorem hasDerivAt_pageRadius (T : ℝ) {r : ℝ} (h0 : 0 ≤ r) (hr : r < 2) :
    HasDerivAt (pageRadius T) (Real.exp (pageExp T (r ^ 2 / 4)) *
      (frameArea T (r ^ 2 / 4) (1 - r ^ 2 / 4) / (1 - r ^ 2 / 4))) r := by
  have h1 : r ^ 2 / 4 < 1 := by nlinarith
  have h2 := ((hasDerivAt_pageExp T h1).comp r ((hasDerivAt_pow 2 r).div_const 4)).exp.mul
    (hasDerivAt_id r)
  refine h2.congr_deriv ?_
  rw [← one_add_pageSlope T h1]
  simp
  ring

private theorem strictMonoOn_pageRadius (hT : 0 < T) : StrictMonoOn (pageRadius T) (Ico 0 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 2) (fun r hr =>
    (hasDerivAt_pageRadius T hr.1 hr.2).continuousAt.continuousWithinAt) fun r hr => ?_
  rw [interior_Ico] at hr
  have h1 : r ^ 2 / 4 < 1 := by nlinarith [hr.1, hr.2]
  rw [(hasDerivAt_pageRadius T hr.1.le hr.2).deriv]
  have h2 := frameArea_pos hT (by positivity) (sub_pos.2 h1).le (add_sub_cancel (r ^ 2 / 4) 1)
  have h3 := sub_pos.2 h1
  positivity

private theorem tendsto_pageRadius (hT : 0 < T) : Tendsto (pageRadius T) (𝓝[<] 2) atTop := by
  have h1 : Tendsto cutLog (𝓝[>] 0) atBot :=
    (tendsto_atBot_add_const_right _ _ Real.tendsto_log_nhdsGT_zero).atBot_add
      ((contDiff_cutPrim.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).neg
  have h2 : Tendsto (fun r : ℝ => 1 - r ^ 2 / 4) (𝓝[<] 2) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun r : ℝ => 1 - r ^ 2 / 4 := by fun_prop
      exact ((h.tendsto 2).mono_left nhdsWithin_le_nhds).trans_eq (by norm_num)
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 2 by norm_num)] with r hr
      exact sub_pos.2 (by nlinarith [hr.1, hr.2] : r ^ 2 / 4 < 1)
  have h3 : Tendsto (fun r : ℝ => cutPrim (r ^ 2 / 4)) (𝓝[<] 2) (𝓝 (cutPrim (2 ^ 2 / 4))) :=
    ((contDiff_cutPrim.continuous.comp (by fun_prop : Continuous fun r : ℝ => r ^ 2 / 4)).tendsto
      2).mono_left nhdsWithin_le_nhds
  have h4 := (((h1.comp h2).const_mul_atBot hT).atBot_add h3)
  have h5 : Tendsto (fun r : ℝ => pageExp T (r ^ 2 / 4)) (𝓝[<] 2) atTop :=
    (tendsto_neg_atBot_atTop.comp h4).atTop_div_const two_pos
  exact (Real.tendsto_exp_atTop.comp h5).atTop_mul_pos two_pos
    (tendsto_id.mono_left nhdsWithin_le_nhds)

private theorem exists_pageRadius_eq (hT : 0 < T) {s : ℝ} (hs : 0 ≤ s) :
    ∃ r ∈ Ico (0 : ℝ) 2, pageRadius T r = s := by
  obtain ⟨b, hb, hb'⟩ := ((tendsto_pageRadius hT).eventually_ge_atTop s |>.and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 2 by norm_num))).exists
  have h1 : ContinuousOn (pageRadius T) (Icc 0 b) := fun r hr =>
    (hasDerivAt_pageRadius T hr.1 (hr.2.trans_lt hb'.2)).continuousAt.continuousWithinAt
  obtain ⟨r, hr, h⟩ := intermediate_value_Icc hb'.1.le h1 ⟨by simpa [pageRadius], hb⟩
  exact ⟨r, ⟨hr.1, hr.2.trans_lt hb'.2⟩, h⟩

theorem sq_div_four_lt_one (hp : ‖p‖ < 2) : ‖p‖ ^ 2 / 4 < 1 := by nlinarith [norm_nonneg p]

/-- The derivative of the map of the page. -/
theorem exists_hasFDerivAt_spreadPage (T : ℝ) (hp : ‖p‖ < 2) : ∃ L : ℂ →L[ℝ] ℂ,
    HasFDerivAt (spreadPage T) L p ∧ ∀ v, L v = Real.exp (pageExp T (‖p‖ ^ 2 / 4)) *
      (v + (pageSlope T (‖p‖ ^ 2 / 4) / 2 * (conj p * v).re : ℝ) * p) := by
  have h1 := ((hasDerivAt_pageExp T (sq_div_four_lt_one hp)).comp_hasFDerivAt p
    ((hasFDerivAt_id (𝕜 := ℝ) p).norm_sq.mul_const (4⁻¹ : ℝ))).exp
  have h2 := (ofRealCLM.hasFDerivAt.comp p h1).mul (hasFDerivAt_id (𝕜 := ℝ) p)
  refine ⟨_, h2, fun v => ?_⟩
  simp [div_eq_mul_inv]
  ring

theorem re_conj_mul_add (p v : ℂ) (s : ℝ) :
    (conj p * (v + (s / 2 * (conj p * v).re : ℝ) * p)).re =
      (1 + 2 * (‖p‖ ^ 2 / 4) * s) * (conj p * v).re := by
  simp [Complex.sq_norm, normSq_apply]
  ring

private theorem contDiffAt_spreadPage (T : ℝ) (hp : ‖p‖ < 2) : ContDiffAt ℝ ∞ (spreadPage T) p := by
  have h0 : ContDiff ℝ ∞ fun p : ℂ => ‖p‖ ^ 2 / 4 := (contDiff_norm_sq ℝ).div_const 4
  have h1 : ContDiff ℝ ∞ fun p : ℂ => 1 - ‖p‖ ^ 2 / 4 := contDiff_const.sub h0
  have h2 := (contDiffAt_cutLog (sub_pos.2 (sq_div_four_lt_one hp)).ne').comp p h1.contDiffAt
  have h3 := (((contDiffAt_const (c := T)).mul h2).add (contDiff_cutPrim.comp h0).contDiffAt).neg
  exact (ofRealCLM.contDiff.contDiffAt.comp p (h3.div_const 2).exp).mul contDiffAt_id

/-- **The coordinate of the page.** The map of the page onto the plane has a smooth inverse. -/
theorem exists_pageCoord (hT : 0 < T) : ∃ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ ∧ (∀ q, ‖ψ q‖ < 2) ∧
    (∀ q, spreadPage T (ψ q) = q) ∧ ∀ p, ‖p‖ < 2 → ψ (spreadPage T p) = p := by
  have h1 : InjOn (spreadPage T) (ball 0 2) := by
    intro p hp q hq h
    rw [mem_ball_zero_iff] at hp hq
    have h2 : ‖p‖ = ‖q‖ := (strictMonoOn_pageRadius hT).injOn ⟨norm_nonneg p, hp⟩
      ⟨norm_nonneg q, hq⟩ (by rw [← norm_spreadPage, h, norm_spreadPage])
    rw [spreadPage, spreadPage, h2] at h
    exact mul_left_cancel₀ (ofReal_ne_zero.2 (Real.exp_ne_zero _)) h
  have h2 (p : ℂ) (hp : p ∈ ball 0 2) :
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (spreadPage T) p := by
    rw [mem_ball_zero_iff] at hp
    obtain ⟨L, hL, hL'⟩ := exists_hasFDerivAt_spreadPage T hp
    have h3 : Function.Injective L := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [hL', mul_eq_zero_iff_left (ofReal_ne_zero.2 (Real.exp_ne_zero _))] at hv
      have h4 := re_conj_mul_add p v (pageSlope T (‖p‖ ^ 2 / 4))
      have h5 := sub_pos.2 (sq_div_four_lt_one hp)
      have h6 := frameArea_pos hT (by positivity) h5.le (add_sub_cancel _ 1)
      rw [hv, mul_zero, zero_re, one_add_pageSlope T (sq_div_four_lt_one hp), eq_comm,
        mul_eq_zero_iff_left (div_pos h6 h5).ne'] at h4
      simpa [h4] using hv
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      ?_ ?_
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hp)] with q hq
      exact (contDiffAt_spreadPage T (mem_ball_zero_iff.1 hq)).contMDiffAt
    · rw [mfderiv_eq_fderiv, hL.fderiv]
      exact ⟨h3, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 h3⟩
  obtain ⟨g, hg, hs, h⟩ := exists_isSmoothChart isOpen_ball h1 h2
  have ht : g.target = univ := by
    refine eq_univ_of_forall fun q => ?_
    obtain ⟨r, hr, hq⟩ := exists_pageRadius_eq hT (norm_nonneg q)
    have h3 := norm_exp_ofReal_mul_I (arg q)
    have h4 : exp (arg q * I) * r ∈ g.source := by
      rw [hs, mem_ball_zero_iff, norm_mul, h3, one_mul, norm_real, Real.norm_of_nonneg hr.1]
      exact hr.2
    have h5 : g (exp (arg q * I) * r) = q := by
      refine (congrFun h _).trans ((spreadPage_mul T h3 r).trans (Eq.trans ?_
        (norm_mul_exp_arg_mul_I q)))
      rw [← hq, mul_comm, spreadPage, pageRadius, norm_real, Real.norm_eq_abs, sq_abs, ofReal_mul]
    exact h5 ▸ g.map_source h4
  refine ⟨g.symm, ?_, fun q => ?_, fun q => ?_, fun p hp => ?_⟩
  · have := hg.contMDiffOn_symm
    rw [ht] at this
    exact (contMDiffOn_univ.1 this).contDiff
  · exact mem_ball_zero_iff.1 (hs ▸ g.map_target (ht ▸ mem_univ q))
  · exact (congrFun h _).symm.trans (g.right_inv (ht ▸ mem_univ q))
  · rw [← h]
    exact g.left_inv (hs ▸ mem_ball_zero_iff.2 hp)

end SeibergWitten.HeegaardPlug
