import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.CylinderFilling
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Straightening levels in a product

Over a compact set of the plane a function vanishes at finitely many heights inside an interval and
at each of them increases, or decreases. Coordinates that keep the plane, agree with the height at
its ends and at these heights, and are monotone in it make the function a multiple of the new height
near them, so that nearby its zeros are levels.

## Main results

* `Canon.exists_levelStraightening_prod`
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff Manifold

namespace Canon

/-- The cutoff of a window of half width `w`. -/
private def window (w u : ℝ) : ℝ := Real.smoothTransition (4 - 4 * (u / w) ^ 2)

private theorem contDiff_window (w : ℝ) : ContDiff ℝ ∞ (window w) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul ((contDiff_id.div_const w).pow 2)))

private theorem window_eq_one {w u : ℝ} (hw : 0 < w) (hu : |u| ≤ 3 / 4 * w) : window w u = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : |u / w| ≤ 3 / 4 := by rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]; linarith
  nlinarith [sq_abs (u / w), abs_nonneg (u / w)]

private theorem window_eq_zero {w u : ℝ} (hw : 0 < w) (hu : w ≤ |u|) : window w u = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 1 ≤ |u / w| := by rw [abs_div, abs_of_pos hw, le_div_iff₀ hw]; linarith
  nlinarith [sq_abs (u / w)]

private theorem deriv_window_mul_nonpos {w : ℝ} (u : ℝ) : deriv (window w) u * u ≤ 0 := by
  have h1 : HasDerivAt (fun u => 4 - 4 * (u / w) ^ 2) (-(8 * u / w ^ 2)) u := by
    refine ((((hasDerivAt_id' u).div_const w).fun_pow 2).const_mul (4 : ℝ) |>.const_sub
      (4 : ℝ)).congr_deriv ?_
    push_cast
    ring
  have h2 : HasDerivAt (window w)
      (deriv Real.smoothTransition (4 - 4 * (u / w) ^ 2) * -(8 * u / w ^ 2)) u :=
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) _).hasDerivAt.comp
      u h1
  rw [h2.deriv, mul_assoc]
  refine mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg ?_
  rw [neg_mul, div_mul_eq_mul_div, neg_nonpos]
  exact div_nonneg (by nlinarith [sq_nonneg u]) (sq_nonneg w)

private theorem deriv_window_eq_zero {w u : ℝ} (hw : 0 < w) (hu : |u| < 3 / 4 * w) :
    deriv (window w) u = 0 := by
  have : window w =ᶠ[𝓝 u] fun _ => 1 :=
    (continuous_abs.tendsto u |>.eventually (Iio_mem_nhds hu)).mono fun v hv =>
      window_eq_one hw hv.le
  rw [this.deriv_eq, deriv_const]

/-- Windows about finitely many heights in an interval are narrow, disjoint and inside, and where
a condition holds uniformly near each height, it holds on them. -/
private theorem exists_windows {D : Set ℂ} (hD : IsCompact D) {η : ℝ} {L : Finset ℝ}
    (hL : (L : Set ℝ) ⊆ Ioo 0 η) {F : ℝ → ℂ × ℝ → ℝ} (hF : ∀ ℓ, Continuous (F ℓ))
    (hpos : ∀ z ∈ D, ∀ ℓ ∈ L, 0 < F ℓ (z, ℓ)) :
    ∃ w > 0, ∀ ℓ ∈ L, w < ℓ ∧ ℓ + w < η ∧ (∀ ℓ' ∈ L, ℓ' ≠ ℓ → 2 * w < |ℓ' - ℓ|) ∧
      ∀ z ∈ D, ∀ t, |t - ℓ| ≤ w → 0 < F ℓ (z, t) := by
  have hev : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ ℓ ∈ L, w < ℓ ∧ ℓ + w < η ∧
      (∀ ℓ' ∈ L, ℓ' ≠ ℓ → 2 * w < |ℓ' - ℓ|) ∧ ∀ z ∈ D, ∀ t, |t - ℓ| ≤ w → 0 < F ℓ (z, t) := by
    refine (L.eventually_all).2 fun ℓ hℓ => ?_
    obtain ⟨h1, h2⟩ := hL hℓ
    refine ((eventually_lt_nhds h1).filter_mono nhdsWithin_le_nhds).and
      ((((eventually_lt_nhds (show (0 : ℝ) < η - ℓ by linarith)).mono fun w hw =>
        show ℓ + w < η by linarith).filter_mono nhdsWithin_le_nhds).and
      (((L.eventually_all).2 fun ℓ' _ => eventually_imp_distrib_left.2 fun hne => ?_).and ?_))
    · refine nhdsWithin_le_nhds ((eventually_lt_nhds (show (0 : ℝ) < |ℓ' - ℓ| / 2 by
        simpa [sub_eq_zero] using hne)).mono fun w hw => ?_)
      linarith
    · obtain ⟨r, hr, hrF⟩ := Metric.eventually_nhds_iff.1
        (hD.eventually_forall_of_forall_eventually (P := fun t z => 0 < F ℓ (z, t)) (x₀ := ℓ)
          fun z hz =>
            (((hF ℓ).comp continuous_swap).tendsto (ℓ, z)).eventually_const_lt (hpos z hz ℓ hℓ))
      refine nhdsWithin_le_nhds ((eventually_lt_nhds hr).mono fun w hw z hz t ht => ?_)
      exact hrF (show dist t ℓ < r by rw [Real.dist_eq]; linarith) z hz
  obtain ⟨w, hw, hw0⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨w, hw0, hw⟩

/-- **Straightening levels.** -/
theorem exists_levelStraightening_prod {f : ℂ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {D : Set ℂ}
    (hD : IsCompact D) {η : ℝ} (hη : 0 < η) {s : ℝ → ℝ} {L : Finset ℝ}
    (hL : (L : Set ℝ) ⊆ Ioo 0 η) (h0 : ∀ z ∈ D, ∀ ℓ ∈ L, f (z, ℓ) = 0)
    (hd : ∀ z ∈ D, ∀ ℓ ∈ L, 0 < s ℓ * fderiv ℝ f (z, ℓ) (0, 1)) :
    ∃ (H : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ)) (c : ℝ), 0 < c ∧ D ×ˢ Icc 0 η ⊆ H.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ H H.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ H.symm H.target ∧
      (∀ p, (H p).1 = p.1) ∧
      (∀ z ∈ D, ∀ y ∈ Icc 0 η, ∃ t ∈ Icc 0 η, H (z, t) = (z, y) ∧ (y ∈ L ↔ t ∈ L)) ∧
      (∀ z ∈ D, ∀ t ∈ Icc 0 η, t = 0 ∨ t ∈ L → H (z, t) = (z, t)) ∧
      (∀ z ∈ D, ∀ᶠ p in 𝓝 (z, (0 : ℝ)), (H p).2 = p.2) ∧
      ∀ z ∈ D, ∀ ℓ ∈ L, ∀ᶠ p in 𝓝 (z, ℓ), s ℓ * f p = c * ((H p).2 - ℓ) := by
  have hft : ∀ ℓ, Continuous fun p : ℂ × ℝ => s ℓ * fderiv ℝ f p (0, 1) := fun ℓ =>
    continuous_const.mul ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
  obtain ⟨w, hw, hwin⟩ := exists_windows hD hL hft hd
  obtain ⟨B, hB⟩ := (hD.prod (isCompact_Icc (a := (0 : ℝ)) (b := η))).exists_bound_of_continuousOn
    (f := fun p => ∑ ℓ ∈ L, |s ℓ * f p|)
    (continuous_finsetSum _ fun ℓ _ => (continuous_const.mul hf.continuous).abs).continuousOn
  set κ : ℝ := w / (2 * (|B| + 1))
  have hκ : 0 < κ := by positivity
  set term : ℝ → ℂ × ℝ → ℝ := fun ℓ p => window w (p.2 - ℓ) * (κ * (s ℓ * f p) - (p.2 - ℓ))
  set G : ℂ × ℝ → ℝ := fun p => p.2 + ∑ ℓ ∈ L, term ℓ p
  have hG : ContDiff ℝ ∞ G := contDiff_snd.add <| ContDiff.sum fun ℓ _ =>
    ((contDiff_window w).comp (contDiff_snd.sub contDiff_const)).mul
      ((contDiff_const.mul (contDiff_const.mul hf)).sub (contDiff_snd.sub contDiff_const))
  have hfar : ∀ ℓ ∈ L, ∀ p : ℂ × ℝ, w ≤ |p.2 - ℓ| → term ℓ p = 0 := fun ℓ _ p hp =>
    mul_eq_zero_of_left (window_eq_zero hw hp) _
  -- near a height only its own term is left, off the heights none
  have hone : ∀ ℓ ∈ L, ∀ p : ℂ × ℝ, |p.2 - ℓ| ≤ w → G p = p.2 + term ℓ p := fun ℓ hℓ p hp =>
    congrArg (p.2 + ·) <| Finset.sum_eq_single ℓ (fun ℓ' hℓ' hne => hfar ℓ' hℓ' p (by
      have h3 := (hwin ℓ hℓ).2.2.1 ℓ' hℓ' hne
      have h4 := abs_sub_le ℓ' p.2 ℓ
      rw [abs_sub_comm ℓ' p.2] at h4
      linarith)) (fun h => absurd hℓ h)
  have hnone : ∀ p : ℂ × ℝ, (∀ ℓ ∈ L, w ≤ |p.2 - ℓ|) → G p = p.2 := fun p hp => by
    simp only [G, Finset.sum_eq_zero fun ℓ hℓ => hfar ℓ hℓ p (hp ℓ hℓ), add_zero]
  have hline : ∀ (z : ℂ) t, HasDerivAt (fun v => G (z, v)) (fderiv ℝ G (z, t) (0, 1)) t :=
    fun z t => (hG.differentiable (by simp) (z, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t z).prodMk (hasDerivAt_id' t))
  have hslope : ∀ z ∈ D, ∀ t ∈ Icc 0 η, 0 < fderiv ℝ G (z, t) (0, 1) := fun z hz t ht => by
    by_cases hnear : ∀ ℓ ∈ L, w < |t - ℓ|
    · have heq : (fun v => G (z, v)) =ᶠ[𝓝 t] fun v => v := by
        filter_upwards [(L.eventually_all).2 fun ℓ hℓ =>
          ((continuous_sub_right ℓ).abs.tendsto t).eventually_const_lt (hnear ℓ hℓ)] with v hv
        exact hnone (z, v) fun ℓ hℓ => (hv ℓ hℓ).le
      rw [((hline z t).congr_of_eventuallyEq heq.symm).unique (hasDerivAt_id' t)]
      exact one_pos
    push Not at hnear
    obtain ⟨ℓ, hℓ, hu⟩ := hnear
    have hterm : ∀ ℓ' ∈ L, ℓ' ≠ ℓ → ∀ᶠ v in 𝓝 t, term ℓ' (z, v) = 0 := fun ℓ' hℓ' hne => by
      have h3 := (hwin ℓ hℓ).2.2.1 ℓ' hℓ' hne
      have h4 := abs_sub_le ℓ' t ℓ
      rw [abs_sub_comm ℓ' t] at h4
      filter_upwards [((continuous_sub_right ℓ').abs.tendsto t).eventually_const_lt
        (show w < |t - ℓ'| by linarith)] with v hv
      exact hfar ℓ' hℓ' (z, v) hv.le
    have heq : (fun v => G (z, v)) =ᶠ[𝓝 t] fun v => v + term ℓ (z, v) := by
      filter_upwards [(L.eventually_all).2 fun ℓ' hℓ' =>
        eventually_imp_distrib_left.2 (hterm ℓ' hℓ')] with v hv
      exact congrArg (v + ·) (Finset.sum_eq_single ℓ hv fun h => absurd hℓ h)
    have hfd : HasDerivAt (fun v => f (z, v)) (fderiv ℝ f (z, t) (0, 1)) t :=
      (hf.differentiable (by simp) (z, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t z).prodMk (hasDerivAt_id' t))
    have hwd : HasDerivAt (fun v => window w (v - ℓ)) (deriv (window w) (t - ℓ)) t :=
      (((contDiff_window w).differentiable (by simp) _).hasDerivAt.comp t
        ((hasDerivAt_id' t).sub_const ℓ)).congr_deriv (mul_one _)
    rw [((hline z t).congr_of_eventuallyEq heq.symm).unique ((hasDerivAt_id' t).fun_add
      (hwd.fun_mul ((((hfd.const_mul (s ℓ)).const_mul κ)).fun_sub
        ((hasDerivAt_id' t).sub_const ℓ))))]
    set u := t - ℓ
    have hft0 : 0 < κ * (s ℓ * fderiv ℝ f (z, t) (0, 1)) :=
      mul_pos hκ ((hwin ℓ hℓ).2.2.2 z hz t hu)
    have hcross : 0 ≤ deriv (window w) u * (κ * (s ℓ * f (z, t)) - u) := by
      rcases lt_or_ge |u| (3 / 4 * w) with h | h
      · rw [deriv_window_eq_zero hw h, zero_mul]
      have hsmall : |κ * (s ℓ * f (z, t))| ≤ w / 2 := by
        rw [abs_mul, abs_of_pos hκ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have : |s ℓ * f (z, t)| ≤ |B| := ((Finset.single_le_sum (fun i _ => abs_nonneg _) hℓ).trans
          (le_abs_self _)).trans ((hB (z, t) ⟨hz, ht⟩).trans (le_abs_self B))
        nlinarith
      have hsign := deriv_window_mul_nonpos (w := w) u
      rcases abs_cases u with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h5 : deriv (window w) u ≤ 0 := nonpos_of_mul_nonpos_left hsign (by linarith)
        exact mul_nonneg_of_nonpos_of_nonpos h5 (by linarith [(abs_le.1 hsmall).2])
      · have h5 : 0 ≤ deriv (window w) u := by nlinarith
        exact mul_nonneg h5 (by linarith [(abs_le.1 hsmall).1])
    have hb1 : window w u ≤ 1 := Real.smoothTransition.le_one _
    have hb0 : 0 ≤ window w u := Real.smoothTransition.nonneg _
    rcases hb1.lt_or_eq with h | h
    · nlinarith [mul_nonneg hb0 hft0.le]
    · rw [h]
      linarith
  have hmono : ∀ z ∈ D, StrictMonoOn (fun v => G (z, v)) (Icc 0 η) := fun z hz =>
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 η)
      (fun v _ => (hline z v).continuousAt.continuousWithinAt)
      (fun v _ => (hline z v).hasDerivWithinAt) fun v hv => hslope z hz v (interior_subset hv)
  have hend : ∀ z, G (z, 0) = 0 ∧ G (z, η) = η := fun z => ⟨hnone (z, 0) fun ℓ hℓ => by
      rw [zero_sub, abs_neg, abs_of_pos (hL hℓ).1]; exact (hwin ℓ hℓ).1.le,
    hnone (z, η) fun ℓ hℓ => by
      rw [abs_of_pos (show 0 < η - ℓ by linarith [(hL hℓ).2])]; linarith [(hwin ℓ hℓ).2.1]⟩
  have hfixL : ∀ z ∈ D, ∀ ℓ ∈ L, G (z, ℓ) = ℓ := fun z hz ℓ hℓ => by
    rw [hone ℓ hℓ (z, ℓ) (by simpa using hw.le)]
    simp [term, h0 z hz ℓ hℓ]
  set Hf : ℂ × ℝ → ℂ × ℝ := fun p => (p.1, G p)
  have hHf : ContDiff ℝ ∞ Hf := contDiff_fst.prodMk hG
  have hinj : ∀ z ∈ D, ∀ t ∈ Icc 0 η, Injective (fderiv ℝ Hf (z, t)) := fun z hz t ht => by
    rw [(hasFDerivAt_fst.prodMk ((hG.differentiable (by simp) (z, t)).hasFDerivAt)).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ : v.1 = 0 ∧ fderiv ℝ G (z, t) v = 0 := Prod.mk.inj hv
    have hv2 : v = v.2 • ((0, 1) : ℂ × ℝ) := Prod.ext (by simp [h1]) (by simp)
    rw [hv2, map_smul, smul_eq_mul] at h2
    rw [hv2, (mul_eq_zero.1 h2).resolve_right (hslope z hz t ht).ne', zero_smul]
  obtain ⟨H, hKH, -, hHf', hHs, hHs'⟩ := exists_openPartialHomeomorph_of_leftInverse
    (I := 𝓘(ℝ, ℂ × ℝ)) (J := 𝓘(ℝ, ℂ × ℝ)) rfl (f := Hf) (hD.prod isCompact_Icc) isOpen_univ
    (subset_univ _) hHf.contMDiff.contMDiffOn (fun p hp q hq hpq => by
      obtain ⟨h1, h2⟩ : p.1 = q.1 ∧ G p = G q := Prod.mk.inj hpq
      refine Prod.ext h1 ((hmono p.1 hp.1).injOn hp.2 hq.2 ?_)
      show G (p.1, p.2) = G (p.1, q.2)
      conv_rhs => rw [h1]
      exact h2) fun p hp => by
        obtain ⟨L', hL', hev⟩ := Chartwise.exists_contDiffAt_leftInverse hHf.contDiffAt
          (hinj p.1 hp.1 p.2 hp.2)
        exact ⟨L', hL'.contMDiffAt, hev⟩
  refine ⟨H, κ⁻¹, inv_pos.2 hκ, hKH, hHs, hHs', fun p => by rw [hHf'], fun z hz y hy => ?_,
    fun z hz t ht h => ?_, fun z hz => ?_, fun z hz ℓ hℓ => ?_⟩
  · obtain ⟨t, ht, hty⟩ := intermediate_value_Icc hη.le
      (fun v _ => (hline z v).continuousAt.continuousWithinAt) (show y ∈ Icc (G (z, 0)) (G (z, η))
        by rw [(hend z).1, (hend z).2]; exact hy)
    refine ⟨t, ht, by rw [hHf']; exact Prod.ext rfl hty, fun hyL => ?_, fun htL => ?_⟩
    · rwa [(hmono z hz).injOn ht (Ioo_subset_Icc_self (hL hyL)) (hty.trans (hfixL z hz y hyL).symm)]
    · have h : G (z, t) = y := hty
      rwa [← h, hfixL z hz t htL]
  · rw [hHf']
    refine Prod.ext rfl ?_
    rcases h with rfl | h
    exacts [(hend z).1, hfixL z hz t h]
  · filter_upwards [(L.eventually_all).2 fun ℓ hℓ =>
      ((continuous_snd.sub continuous_const).abs.tendsto (z, (0 : ℝ))).eventually_const_lt
        (show w < |(0 : ℝ) - ℓ| by
          rw [zero_sub, abs_neg, abs_of_pos (hL hℓ).1]; exact (hwin ℓ hℓ).1)] with p hp
    rw [hHf']
    exact hnone p fun ℓ hℓ => (hp ℓ hℓ).le
  · filter_upwards [((continuous_snd.sub continuous_const).abs.tendsto (z, ℓ)).eventually
      (Iio_mem_nhds (show |ℓ - ℓ| < 3 / 4 * w by rw [sub_self, abs_zero]; positivity))] with p hp
    rw [hHf']
    show s ℓ * f p = κ⁻¹ * (G p - ℓ)
    rw [hone ℓ hℓ p ((hp.le : |p.2 - ℓ| ≤ _).trans (by linarith)),
      show term ℓ p = 1 * (κ * (s ℓ * f p) - (p.2 - ℓ)) from
        congrArg (· * (κ * (s ℓ * f p) - (p.2 - ℓ))) (window_eq_one hw hp.le)]
    field_simp
    ring

end Canon

end
