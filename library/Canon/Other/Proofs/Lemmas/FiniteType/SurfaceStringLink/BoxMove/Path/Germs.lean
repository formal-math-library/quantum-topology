import Canon.Other.Proofs.Lemmas.Analysis.PartialDeriv
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Path.Loops

/-!
# Germs of curves are straightened

Moving germs of curves through fixed points of space, all equal to the germs of parallel lines
before the time `0` and after the time `1`, are the images of those lines under a motion that
rests at those times: the directions are turned first, and what is left is a small displacement in
thin blocks about the points.

## Main results

* `Canon.exists_motion_straighten`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {ι : Type*} [Fintype ι]

/-- A smooth family of curves that vanishes to first order at `z₀` is small to second order
there, uniformly in the time. -/
private theorem exists_quadratic_bound {d : ℝ × ℝ → V} (hd : ContDiff ℝ ∞ d) {z₀ : ℝ}
    (h0 : ∀ s, d (s, z₀) = 0) (h1 : ∀ s, partialParam d (s, z₀) = 0) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, |z - z₀| ≤ 1 →
      ‖partialParam d (s, z)‖ ≤ C * |z - z₀| ∧ ‖d (s, z)‖ ≤ C * |z - z₀| ^ 2 := by
  have hd' := contDiff_partialParam hd
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := z₀ - 1) (b := z₀ + 1)) |>.exists_bound_of_continuousOn
      (contDiff_partialParam hd').continuous.continuousOn
  refine ⟨max C₀ 0, le_max_right _ _, fun s hs z hz => ?_⟩
  have hseg : ∀ t, |t - z₀| ≤ |z - z₀| → t ∈ Icc (z₀ - 1) (z₀ + 1) := fun t ht => by
    obtain ⟨a, b⟩ := abs_le.1 (ht.trans hz)
    constructor <;> linarith
  have hb : ∀ t, |t - z₀| ≤ |z - z₀| → ‖partialParam d (s, t)‖ ≤ max C₀ 0 * |t - z₀| := by
    intro t ht
    have := (convex_uIcc z₀ t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => partialParam d (s, t)) (C := max C₀ 0)
      (fun u _ => (hasDerivAt_param (hd'.differentiable (by simp) _)).hasDerivWithinAt)
      (fun u hu => ((hC₀ (s, u) ⟨hs, hseg u ?_⟩).trans (le_max_left _ _)))
      left_mem_uIcc right_mem_uIcc
    · simpa [h1, ← Real.norm_eq_abs] using this
    · exact (abs_sub_left_of_mem_uIcc hu).trans ht
  refine ⟨hb z le_rfl, ?_⟩
  have := (convex_uIcc z₀ z).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => d (s, t)) (C := max C₀ 0 * |z - z₀|)
    (fun u _ => (hasDerivAt_param (hd.differentiable (by simp) _)).hasDerivWithinAt)
    (fun u hu => (hb u (abs_sub_left_of_mem_uIcc hu)).trans
      (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hu) (le_max_right _ _)))
    left_mem_uIcc right_mem_uIcc
  simpa [h0, ← Real.norm_eq_abs, pow_two, mul_assoc] using this

/-- Moving germs of curves through fixed points, equal to those of lines of direction `v` outside
the times `(0, 1)`, are the images of the lines under a motion fixed outside small balls about the
points that rests outside those times. -/
theorem exists_motion_straighten {m : ι → V} {ρ : ℝ} (hρ : 0 < ρ)
    (hm : ∀ i j, i ≠ j → 2 * ρ < ‖m i - m j‖) {v : V} (hv : v ≠ 0) {z₀ : ℝ}
    {c : ι → ℝ × ℝ → V} (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hc0 : ∀ i s, c i (s, z₀) = m i)
    (hc1 : ∀ i s, partialParam (c i) (s, z₀) ≠ 0)
    (hout : ∃ ε > 0, ∀ i, ∀ s ∉ Ioo (0 : ℝ) 1, ∀ z, |z - z₀| < ε →
      c i (s, z) = m i + (z - z₀) • v) :
    ∃ T : LinkMotion (𝓡 3) V,
      (∀ s x, (∀ i, ρ < dist x (m i)) → T.toFun s x = x) ∧
      (∃ ε > 0, ∀ i s z, |z - z₀| < ε → T.toFun s (m i + (z - z₀) • v) = c i (s, z)) ∧
      ∀ s ∉ Ioo (0 : ℝ) 1, ∀ x, T.toFun s x = x := by
  classical
  obtain ⟨ε₀, hε₀, hout⟩ := hout
  have hline : ∀ i, HasDerivAt (fun z => m i + (z - z₀) • v) v z₀ := fun i => by
    simpa using (((hasDerivAt_id z₀).sub_const z₀).smul_const v).const_add (m i)
  have hder : ∀ i, ∀ s ∉ Ioo (0 : ℝ) 1, partialParam (c i) (s, z₀) = v := fun i s hs =>
    (hasDerivAt_param ((hc i).differentiable (by simp) _)).unique
      ((hline i).congr_of_eventuallyEq (by
        filter_upwards [Metric.ball_mem_nhds z₀ hε₀] with z hz
        exact hout i s hs z (by simpa [Real.dist_eq] using hz)))
  obtain ⟨T₁, hT₁, hT₁m, hT₁d, hT₁r⟩ := exists_motion_turn_loop hρ hm
    (f := fun _ _ => v) (g := fun i s => partialParam (c i) (s, z₀))
    (fun _ => contDiff_const)
    (fun i => (contDiff_partialParam (hc i)).comp (contDiff_id.prodMk contDiff_const))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun i s hs => (hder i s hs).symm)
    (fun _ _ => hv) hc1
  -- the curves seen before the turn
  set d : ι → ℝ × ℝ → V := fun i q => T₁.invFun q.1 (c i q) - (m i + (q.2 - z₀) • v) with hdd
  have hinv : ContDiff ℝ ∞ fun p : ℝ × V => T₁.invFun p.1 p.2 := T₁.symm.contDiff_space
  have hd : ∀ i, ContDiff ℝ ∞ (d i) := fun i => (hinv.comp (contDiff_fst.prodMk (hc i))).sub
    (contDiff_const.add ((contDiff_snd.sub contDiff_const).smul contDiff_const))
  have hd0 : ∀ i s, d i (s, z₀) = 0 := fun i s => by
    have : T₁.invFun s (m i) = m i := by
      conv_lhs => rw [← hT₁m i s]
      exact T₁.left_inv s _
    simp [d, hc0, this]
  have hd1 : ∀ i s, partialParam (d i) (s, z₀) = 0 := fun i s => by
    have hD := ((hinv.comp (contDiff_const (c := s).prodMk contDiff_id)).differentiable (by simp)
      (m i)).hasFDerivAt
    have h1 : HasDerivAt (fun z => T₁.toFun s (m i + (z - z₀) • v)) _ z₀ :=
      hT₁d i s _ z₀ (by simp) (hline i)
    have h2 := hD.comp_hasDerivAt_of_eq z₀ h1 (by simp [hT₁m])
    have h3 := hD.comp_hasDerivAt_of_eq z₀
      (hasDerivAt_param ((hc i).differentiable (by simp) (s, z₀))) (hc0 i s).symm
    have h2' : HasDerivAt (fun z => m i + (z - z₀) • v) _ z₀ :=
      h2.congr_of_eventuallyEq (.of_forall fun z => by simp [comp_def, T₁.left_inv])
    refine (hasDerivAt_param ((hd i).differentiable (by simp) (s, z₀))).unique ?_
    refine ((h3.sub (hline i)).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun z => by simp [d, comp_def])
    rw [(hline i).unique h2', sub_self]
  choose C hC hCb using fun i => exists_quadratic_bound (hd i) (hd0 i) (hd1 i)
  -- the thin blocks
  let χ : ContDiffBump (0 : V) := ⟨1 / 2, 1, one_half_pos, one_half_lt_one⟩
  have hχs : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨B, hB⟩ := (hχs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (χ.hasCompactSupport.fderiv ℝ)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨w, hw, hwρ, hw1, hwε, hwK⟩ : ∃ w > 0, w < ρ ∧ w ≤ ‖v‖ ∧ w < ε₀ * ‖v‖ ∧
      w * ∑ i, (B + 1) * C i / ‖v‖ ^ 2 ≤ 1 / 2 := by
    have hev : ∀ᶠ w in 𝓝 (0 : ℝ), w < ρ ∧ w ≤ ‖v‖ ∧ w < ε₀ * ‖v‖ ∧
        w * ∑ i, (B + 1) * C i / ‖v‖ ^ 2 ≤ 1 / 2 :=
      (eventually_lt_nhds hρ).and ((eventually_le_nhds hv').and
        ((eventually_lt_nhds (mul_pos hε₀ hv')).and
          (((continuous_id.mul continuous_const).tendsto' (0 : ℝ) 0 (zero_mul _)).eventually
            (eventually_le_nhds one_half_pos))))
    obtain ⟨w, h, hw⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
      eventually_mem_nhdsWithin).exists
    exact ⟨w, hw, h⟩
  set ζ : ι → V → ℝ := fun i x => z₀ + (‖v‖ ^ 2)⁻¹ * ⟪v, x - m i⟫
  have hζ : ∀ i x, |ζ i x - z₀| ≤ ‖x - m i‖ / ‖v‖ := fun i x => by
    simp only [ζ, add_sub_cancel_left, abs_mul, abs_inv, abs_pow, abs_norm]
    rw [inv_mul_le_iff₀ (by positivity)]
    calc |⟪v, x - m i⟫| ≤ ‖v‖ * ‖x - m i‖ := abs_real_inner_le_norm _ _
      _ = ‖v‖ ^ 2 * (‖x - m i‖ / ‖v‖) := by field_simp
  set X : ℝ × V → V := fun q =>
    ∑ i, χ (w⁻¹ • (q.2 - m i)) • d i (q.1, ζ i q.2) with hXdef
  have hζs : ∀ i, ContDiff ℝ ∞ (ζ i) := fun i =>
    contDiff_const.add (contDiff_const.mul (contDiff_const.inner ℝ
      (contDiff_id.sub contDiff_const)))
  have hfar : ∀ i x, w < ‖x - m i‖ → χ (w⁻¹ • (x - m i)) = 0 := fun i x h => χ.zero_of_le_dist (by
    show (1 : ℝ) ≤ _
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hw.le, le_inv_mul_iff₀ hw,
      mul_one]
    exact h.le)
  have hzero : ∀ i, ∀ s ∉ Ioo (0 : ℝ) 1, ∀ x, ‖x - m i‖ ≤ w → d i (s, ζ i x) = 0 :=
    fun i s hs x hx => by
      have hz : |ζ i x - z₀| < ε₀ := (hζ i x).trans_lt <| (div_lt_iff₀ hv').2 (by linarith)
      have hT : ∀ y, T₁.invFun s y = y := fun y => by
        conv_lhs => rw [← hT₁r s hs y]
        exact T₁.left_inv s y
      simp [d, hT, hout i s hs _ hz]
  have hrest : ∀ s ∉ Ioo (0 : ℝ) 1, ∀ x, X (s, x) = 0 := fun s hs x =>
    Finset.sum_eq_zero fun i _ => by
      rcases le_or_gt ‖x - m i‖ w with h | h
      · rw [hzero i s hs x h, smul_zero]
      · rw [hfar i x h, zero_smul]
  obtain ⟨S, hS⟩ := exists_motion_of_displacement (X := X)
    (ContDiff.sum fun i _ => (hχs.comp ((contDiff_snd.sub contDiff_const).const_smul w⁻¹)).smul
      ((hd i).comp (contDiff_fst.prodMk ((hζs i).comp contDiff_snd))))
    (fun s x => by
      by_cases hs : s ∈ Ioo (0 : ℝ) 1
      swap
      · simp [show (fun y => X (s, y)) = fun _ => 0 from funext (hrest s hs)]
      set D : ι → V →L[ℝ] V := fun i =>
        χ (w⁻¹ • (x - m i)) • (((‖v‖ ^ 2)⁻¹ • innerSL ℝ v).smulRight
            (partialParam (d i) (s, ζ i x))) +
          ((fderiv ℝ χ (w⁻¹ • (x - m i))).comp (w⁻¹ • ContinuousLinearMap.id ℝ V)).smulRight
            (d i (s, ζ i x))
      have hdX : HasFDerivAt (fun y => X (s, y)) (∑ i, D i) x := by
        refine HasFDerivAt.fun_sum fun i _ => ?_
        refine HasFDerivAt.fun_smul ?_ ?_
        · exact (hχs.differentiable (by simp) _).hasFDerivAt.comp x
            (((hasFDerivAt_id x).sub_const (m i)).const_smul w⁻¹)
        · have hζd : HasFDerivAt (ζ i) ((‖v‖ ^ 2)⁻¹ • innerSL ℝ v) x := by
            have := (((innerSL ℝ v).hasFDerivAt.comp x
              ((hasFDerivAt_id x).sub_const (m i))).const_mul (‖v‖ ^ 2)⁻¹).const_add z₀
            simpa [ζ, comp_def] using this
          refine ((hasDerivAt_param (τ := s) (t := ζ i x)
            ((hd i).differentiable (by simp) _)).hasFDerivAt.comp x hζd).congr_fderiv ?_
          ext y
          simp [mul_assoc]
      rw [hdX.fderiv]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
        (g := fun i => w * ((B + 1) * C i / ‖v‖ ^ 2)) fun i _ => ?_).trans
          (by rw [← Finset.mul_sum]; exact hwK))
      rcases lt_or_ge w ‖x - m i‖ with h | h
      · have hχ0 : fderiv ℝ χ (w⁻¹ • (x - m i)) = 0 := by
          refine HasFDerivAt.fderiv (IsLocalMin.hasFDerivAt_eq_zero ?_
            (hχs.differentiable (by simp) _).hasFDerivAt ▸
              (hχs.differentiable (by simp) _).hasFDerivAt)
          exact .of_forall fun y => (hfar i x h).le.trans χ.nonneg
        simp only [D, hfar i x h, hχ0, zero_smul, zero_add, ContinuousLinearMap.zero_comp]
        rw [ContinuousLinearMap.norm_smulRight_apply, norm_zero, zero_mul]
        have := hC i
        positivity
      · obtain ⟨hb₁, hb₂⟩ := hCb i s (Ioo_subset_Icc_self hs) (ζ i x)
          ((hζ i x).trans ((div_le_one hv').2 (h.trans hw1)))
        have hz : |ζ i x - z₀| ≤ w / ‖v‖ :=
          (hζ i x).trans (div_le_div_of_nonneg_right h hv'.le)
        have h1 : |χ (w⁻¹ • (x - m i))| ≤ 1 := abs_le.2
          ⟨by linarith [χ.nonneg (x := w⁻¹ • (x - m i))], χ.le_one⟩
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply,
          ContinuousLinearMap.norm_smulRight_apply, norm_smul, innerSL_apply_norm, norm_inv,
          norm_pow, norm_norm]
        calc _ ≤ 1 * ((‖v‖ ^ 2)⁻¹ * ‖v‖ * (C i * (w / ‖v‖))) +
              B * w⁻¹ * (C i * (w / ‖v‖) ^ 2) := by
              refine add_le_add (mul_le_mul h1 (mul_le_mul_of_nonneg_left (hb₁.trans
                (mul_le_mul_of_nonneg_left hz (hC i))) (by positivity)) (by positivity)
                zero_le_one) (mul_le_mul ?_ (hb₂.trans (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (abs_nonneg _) hz 2) (hC i))) (norm_nonneg _) (by positivity))
              refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul (hB _) ?_ (norm_nonneg _) hB0)
              rw [norm_smul, norm_inv, Real.norm_of_nonneg hw.le]
              exact mul_le_of_le_one_right (inv_nonneg.2 hw.le) ContinuousLinearMap.norm_id_le
          _ = w * ((B + 1) * C i / ‖v‖ ^ 2) := by field_simp; ring)
    fun x => hrest 0 (by simp) x
  refine ⟨S.trans T₁, fun s x hx => ?_, ⟨w / (2 * ‖v‖), by positivity, fun i s z hz => ?_⟩,
    fun s hs x => ?_⟩
  · show T₁.toFun s (S.toFun s x) = x
    rw [hS, show X (s, x) = 0 from Finset.sum_eq_zero fun i _ => by
      rw [hfar i x (hwρ.trans (by rw [← dist_eq_norm]; exact hx i)), zero_smul], add_zero,
      hT₁ s x hx]
  · show T₁.toFun s (S.toFun s _) = _
    have hn : ‖(z - z₀) • v‖ ≤ w / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      rw [lt_div_iff₀ (by positivity)] at hz
      linarith
    have hX : X (s, m i + (z - z₀) • v) = d i (s, z) := by
      simp only [hXdef]
      rw [Finset.sum_eq_single i (fun j _ hji => ?_) (by simp), χ.one_of_mem_closedBall, one_smul]
      · congr 2
        simp [ζ, inner_smul_right]
        field_simp
        ring
      · rw [mem_closedBall, dist_zero_right, add_sub_cancel_left, norm_smul, norm_inv,
          Real.norm_of_nonneg hw.le, inv_mul_le_iff₀ hw]
        show _ ≤ w * (1 / 2)
        linarith
      · rw [hfar j _ ?_, zero_smul]
        have := hm i j hji.symm
        have h' := norm_sub_le_norm_sub_add_norm_sub (m i) (m i + (z - z₀) • v) (m j)
        rw [sub_add_cancel_left, norm_neg] at h'
        linarith
    rw [hS, hX]
    simp [d, T₁.right_inv]
  · show T₁.toFun s (S.toFun s x) = x
    rw [hS, hrest s hs x, add_zero, hT₁r s hs]

end Canon
