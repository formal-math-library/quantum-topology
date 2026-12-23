/-
The framing that a field gives to the attaching circle of a critical point of index two.
-/
import Canon.Lemmas.Published5.SaddleOrbits
import Canon.Lemmas.Published5.SolidTorus

/-!
# The framing of an attaching circle

Two charts at a critical point of index two give solid tori about the attaching circle.  They do not
differ by a full twist.

## Main results

* `Published5.Saddle.twist_eq_zero`: the number of twists is zero.
-/

open Filter Set Metric Export.Manifold Export.Manifold.DiagQuadratic Manifold Manifold.HandleModels
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published5.Saddle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {X : ∀ x : M, TangentSpace (𝓡 4) x} {f : M → ℝ} {p : M} {γ : ℝ → M}

/-- A function does not decrease along the integral curves of its pseudo-gradient. -/
theorem monotone_comp (hpg : IsPseudoGradient 4 f X) (hγ : IsMIntegralCurve γ X) :
    Monotone (f ∘ γ) := by
  have h := fun t => hasDerivAt_comp_integralCurve hγ t
    (hpg.isMorseFunction.contMDiff.mdifferentiableAt (by simp))
  refine monotone_of_deriv_nonneg (fun t => (h t).differentiableAt) fun t => ?_
  rw [(h t).deriv]
  by_cases hc : IsCriticalPoint (𝓡 4) f (γ t)
  · rw [hpg.eq_zero _ hc, map_zero]
    exact le_rfl
  · exact (hpg.pos _ hc).le

/-- On an orbit that tends to a point the function is at most its value there. -/
theorem apply_le_of_tendsto (hpg : IsPseudoGradient 4 f X) (hγ : IsMIntegralCurve γ X)
    (hlim : Tendsto γ atTop (𝓝 p)) (t : ℝ) : f (γ t) ≤ f p :=
  (monotone_comp hpg hγ).ge_of_tendsto
    ((hpg.isMorseFunction.contMDiff.continuous.tendsto p).comp hlim) t

/-- The solid torus of a saddle in the coordinates of a chart. -/
theorem low_point (δ t : ℝ) (w : ℂ) : low (SolidTorus.point δ t w) = δ ^ 2 * (2 + ‖w‖ ^ 2) := by
  have h : √(2 + ‖w‖ ^ 2) ^ 2 = 2 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
  simp only [low, SolidTorus.point, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination δ ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) * h +
    δ ^ 2 * (2 + ‖w‖ ^ 2) * Real.cos_sq_add_sin_sq t

theorem high_point (δ t : ℝ) (w : ℂ) : high (SolidTorus.point δ t w) = δ ^ 2 * ‖w‖ ^ 2 := by
  have hw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [high, SolidTorus.point, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
  rw [hw]
  ring

/-- The point of the expanding plane that the orbits close to the attaching circle approach. -/
theorem sign_of_twist [T2Space M] (hpg : IsPseudoGradient 4 f X) {e e' : OpenPartialHomeomorph M E4}
    (h : IsSaddleChart f X p e) (h' : IsSaddleChart f X p e') {δ δ' c t ε : ℝ} (hδ : 0 < δ)
    (hδ' : 0 < δ') (hball : closedBall 0 (2 * δ) ⊆ e.target)
    (hball' : closedBall 0 (2 * δ') ⊆ e'.target) (hc : 0 < c) (hcδ : c ≤ δ) (hcδ' : c ≤ δ' / 2)
    (hq : e.symm !₂[0, 0, c, 0] ∈ e'.source) (hε : ε ^ 2 = 1)
    (H : ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ γ : ℝ → M, IsMIntegralCurve γ X ∧
      e.symm (SolidTorus.point δ t r) ∈ range γ ∧
      e'.symm (SolidTorus.point δ' t (ε * r : ℝ)) ∈ range γ) :
    e' (e.symm !₂[0, 0, c, 0]) 3 = 0 ∧ 0 ≤ ε * e' (e.symm !₂[0, 0, c, 0]) 2 := by
  set a : ℝ → E4 := fun r => !₂[δ ^ 2 * r / c * (√(2 + r ^ 2) * Real.cos t),
    δ ^ 2 * r / c * (√(2 + r ^ 2) * Real.sin t), c, 0] with ha
  have hac : Continuous a := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have ha0 : a 0 = !₂[0, 0, c, 0] := by simp [ha]
  have hmem0 : a 0 ∈ e.target := hball (by
    rw [ha0, mem_closedBall, dist_zero_right]
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [norm_sq_eq]
    simp only [low, high, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith)
  have hfc : Continuous f := hpg.isMorseFunction.contMDiff.continuous
  have hsymm : Tendsto (fun r => e.symm (a r)) (𝓝[>] 0) (𝓝 (e.symm (a 0))) :=
    ((e.continuousAt_symm hmem0).tendsto.comp (hac.tendsto 0)).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun r => e' (e.symm (a r))) (𝓝[>] 0) (𝓝 (e' (e.symm (a 0)))) :=
    (e'.continuousAt (ha0 ▸ hq)).tendsto.comp hsymm
  have hf0 : f (e.symm (a 0)) = f p + c ^ 2 := by
    rw [h.apply_symm hmem0, ha0]
    simp [low, high]
  have hF := (hfc.tendsto _).comp hsymm
  rw [hf0] at hF
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), e' (e.symm (a r)) 3 = 0 ∧ 0 ≤ ε * e' (e.symm (a r)) 2 := by
    have hsmall : 0 < min (1 / 2) (c / δ) := by positivity
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hsmall),
      hF.eventually (lt_mem_nhds (show f p - 2 * δ' ^ 2 < f p + c ^ 2 by nlinarith)),
      hF.eventually (gt_mem_nhds (show f p + c ^ 2 < f p + 7 / 16 * δ' ^ 2 by nlinarith))]
      with r hr hr' hF1 hF2
    have hr0 : 0 < r := hr
    have hr1 : r < 1 / 2 := lt_of_lt_of_le hr' (min_le_left _ _)
    have hrc : r < c / δ := lt_of_lt_of_le hr' (min_le_right _ _)
    rw [lt_div_iff₀ hδ] at hrc
    have hr4 : r ^ 2 ≤ 1 / 4 := by nlinarith
    obtain ⟨γ, hγ, ⟨u, hu⟩, ⟨v, hv⟩⟩ := H r hr0 (by linarith)
    -- the orbit in the first chart
    set s := Real.log (c / (δ * r)) / 2 with hs
    have hexp : Real.exp (2 * s) = c / (δ * r) := by
      rw [hs, mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by positivity)]
    have hflow : quadFlow sgn s (SolidTorus.point δ t r) = a r := by
      rw [quadFlow_sgn, Real.exp_neg, hexp]
      ext i
      fin_cases i <;> simp [SolidTorus.point, ha] <;> field_simp
    have hnr : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnr' : ‖((ε * r : ℝ) : ℂ)‖ ^ 2 = r ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, hε, one_mul]
    have hs0 : 0 ≤ s := by
      refine div_nonneg (Real.log_nonneg ?_) two_pos.le
      rw [one_le_div (by positivity)]
      linarith
    have hexp4 : Real.exp (4 * s) * high (SolidTorus.point δ t r) = c ^ 2 := by
      rw [← high_quadFlow, hflow]
      simp [ha, high]
    have h1 : γ (u + s) = e.symm (a r) := by
      rw [← hflow]
      refine apply_add_eq h.1 h.mfderiv_eq hpg.contMDiff_field hγ hu fun z hz =>
        hball (quadFlow_mem_closedBall (by linarith) ?_ hz)
      rw [hexp4, max_eq_left (mul_le_of_le_one_left (low_nonneg _)
        (Real.exp_le_one_iff.2 (by linarith))), low_point, high_point, hnr]
      have h2 : max (δ ^ 2 * r ^ 2) (c ^ 2) ≤ δ ^ 2 :=
        max_le (mul_le_of_le_one_right (sq_nonneg δ) (by linarith)) (by nlinarith)
      have h3 : δ ^ 2 * r ^ 2 ≤ δ ^ 2 := mul_le_of_le_one_right (sq_nonneg δ) (by linarith)
      linarith
    -- the orbit in the second chart
    set S := -(Real.log r / 2) with hS
    have hexpS : Real.exp (4 * S) = (r ^ 2)⁻¹ := by
      rw [hS, show 4 * -(Real.log r / 2) = -(2 * Real.log r) by ring, Real.exp_neg, two_mul,
        Real.exp_add, Real.exp_log hr0, sq]
    have hS0 : 0 ≤ S := by
      have := Real.log_nonpos hr0.le (by linarith)
      rw [hS]
      linarith
    have hseg : ∀ z ∈ uIcc 0 S, quadFlow sgn z (SolidTorus.point δ' t (ε * r : ℝ)) ∈
        closedBall 0 (2 * δ') := fun z hz => by
      refine quadFlow_mem_closedBall (by linarith) ?_ hz
      rw [max_eq_left (mul_le_of_le_one_left (low_nonneg _)
        (Real.exp_le_one_iff.2 (by linarith))), hexpS, low_point, high_point, hnr']
      have h2 : (r ^ 2)⁻¹ * (δ' ^ 2 * r ^ 2) = δ' ^ 2 := by field_simp
      have h3 : δ' ^ 2 * r ^ 2 ≤ δ' ^ 2 := mul_le_of_le_one_right (sq_nonneg δ') (by linarith)
      have h4 : max (δ' ^ 2 * r ^ 2) ((r ^ 2)⁻¹ * (δ' ^ 2 * r ^ 2)) ≤ δ' ^ 2 := max_le h3 h2.le
      linarith
    have h2 : ∀ z ∈ Icc 0 S, γ (v + z) =
        e'.symm (quadFlow sgn z (SolidTorus.point δ' t (ε * r : ℝ))) := fun z hz =>
      apply_add_eq h'.1 h'.mfderiv_eq hpg.contMDiff_field hγ hv fun y hy => hball' (hseg y
        (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hS0]) hy))
    have hmono := monotone_comp hpg hγ
    have hfv : f (γ v) = f p - 2 * δ' ^ 2 := by
      have h3 := hball' (hseg 0 left_mem_uIcc)
      rw [quadFlow_zero] at h3
      rw [hv, h'.apply_symm h3, low_point, high_point]
      ring
    have hfS : f p + 7 / 16 * δ' ^ 2 ≤ f (γ (v + S)) := by
      rw [h2 S (right_mem_Icc.2 hS0), h'.apply_symm (hball' (hseg S right_mem_uIcc)),
        low_quadFlow, high_quadFlow, Real.exp_neg, hexpS, low_point, high_point, hnr', inv_inv]
      have h3 : (r ^ 2)⁻¹ * (δ' ^ 2 * r ^ 2) = δ' ^ 2 := by field_simp
      rw [h3]
      have h5 : r ^ 2 * (2 + r ^ 2) ≤ 9 / 16 := by nlinarith [sq_nonneg r]
      nlinarith [sq_nonneg δ']
    have hfu : f (γ (u + s)) = f (e.symm (a r)) := by rw [h1]
    have hle1 : v ≤ u + s := by
      by_contra hlt
      have h3 : f (γ (u + s)) ≤ f (γ v) := hmono (not_le.1 hlt).le
      have h4 : f p - 2 * δ' ^ 2 < f (e.symm (a r)) := hF1
      linarith
    have hle2 : u + s ≤ v + S := by
      by_contra hlt
      have h3 : f (γ (v + S)) ≤ f (γ (u + s)) := hmono (not_le.1 hlt).le
      have h4 : f (e.symm (a r)) < f p + 7 / 16 * δ' ^ 2 := hF2
      linarith
    have hz : u + s - v ∈ Icc 0 S := ⟨by linarith, by linarith⟩
    have h3 := h2 _ hz
    rw [add_sub_cancel, h1] at h3
    have h4 : e' (e.symm (a r)) = quadFlow sgn (u + s - v) (SolidTorus.point δ' t (ε * r : ℝ)) := by
      rw [h3, e'.right_inv (hball' (hseg _ (by rwa [uIcc_of_le hS0])))]
    rw [h4, quadFlow_sgn]
    refine ⟨by simp [SolidTorus.point], ?_⟩
    have h5 : 0 ≤ Real.exp (2 * (u + s - v)) * (δ' * r) := by positivity
    have h6 : ε * (Real.exp (2 * (u + s - v)) * (δ' * (ε * r))) =
        Real.exp (2 * (u + s - v)) * (δ' * r) := by
      linear_combination Real.exp (2 * (u + s - v)) * (δ' * r) * hε
    simpa [SolidTorus.point, h6] using h5
  rw [← ha0]
  have hcont : ∀ i, Tendsto (fun r => e' (e.symm (a r)) i) (𝓝[>] 0) (𝓝 (e' (e.symm (a 0)) i)) :=
    fun i => ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto _).comp hlim
  exact ⟨tendsto_nhds_unique (hcont 3) (tendsto_const_nhds.congr'
    (hev.mono fun r hr => hr.1.symm)), ge_of_tendsto ((hcont 2).const_mul ε)
      (hev.mono fun r hr => hr.2)⟩

/-- If the solid tori of two charts at a saddle are joined by orbits, after one of them is twisted
`k` times about its core, then `k` is zero. -/
theorem twist_eq_zero [T2Space M] (hpg : IsPseudoGradient 4 f X) {e e' : OpenPartialHomeomorph M E4}
    (h : IsSaddleChart f X p e) (h' : IsSaddleChart f X p e') {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    (hball : closedBall 0 (2 * δ) ⊆ e.target) (hball' : closedBall 0 (2 * δ') ⊆ e'.target) {k : ℤ}
    (H : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → ∃ γ : ℝ → M, IsMIntegralCurve γ X ∧
      e.symm (SolidTorus.point δ t (Complex.exp (k * t * Complex.I) * w)) ∈ range γ ∧
      e'.symm (SolidTorus.point δ' t w) ∈ range γ) : k = 0 := by
  by_contra hk
  obtain ⟨c, hc, hcδ, hcδ', hq⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ δ ∧ c ≤ δ' / 2 ∧
      e.symm !₂[0, 0, c, 0] ∈ e'.source := by
    have h0 : (0 : E4) ∈ e.target := hball (mem_closedBall_self (by linarith))
    have h1 : Tendsto (fun c : ℝ => e.symm !₂[0, 0, c, 0]) (𝓝[>] 0) (𝓝 (e.symm 0)) := by
      refine (e.continuousAt_symm h0).tendsto.comp (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
      have h2 : Continuous fun c : ℝ => (!₂[0, 0, c, 0] : E4) := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i <;> simp <;> fun_prop
      simpa [show (!₂[0, 0, 0, 0] : E4) = 0 by ext i; fin_cases i <;> rfl] using h2.tendsto 0
    rw [h.symm_zero] at h1
    have hsmall : 0 < min δ (δ' / 2) := by positivity
    have h6 : ∀ᶠ c in 𝓝[>] (0 : ℝ), c < min δ (δ' / 2) :=
      nhdsWithin_le_nhds (Iio_mem_nhds hsmall)
    have h7 : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c := self_mem_nhdsWithin
    obtain ⟨c, h3, h4, h5⟩ := ((h1.eventually (e'.open_source.mem_nhds h'.2.1)).and
      (h6.and h7)).exists
    exact ⟨c, h5, h4.le.trans (min_le_left _ _), h4.le.trans (min_le_right _ _), h3⟩
  have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk
  have h1 := sign_of_twist hpg h h' hδ hδ' hball hball' hc hcδ hcδ' hq (t := 0) (ε := 1)
    (by norm_num) fun r hr hr1 => by
      have h2 := H 0 r (by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr])
      simpa using h2
  have h2 := sign_of_twist hpg h h' hδ hδ' hball hball' hc hcδ hcδ' hq (t := Real.pi / k) (ε := -1)
    (by norm_num) fun r hr hr1 => by
      have h3 := H (Real.pi / k) (-r) (by
        rwa [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr])
      have h4 : (k : ℂ) * ((Real.pi / k : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
        push_cast
        field_simp
      rw [h4, Complex.exp_pi_mul_I] at h3
      simpa using h3
  have h3 : high (e' (e.symm !₂[0, 0, c, 0])) = 0 := by
    have : e' (e.symm !₂[0, 0, c, 0]) 2 = 0 := by linarith [h1.2, h2.2]
    rw [high, this, h1.1]
    norm_num
  have h4 : f (e.symm !₂[0, 0, c, 0]) = f p + c ^ 2 := by
    rw [h.apply_symm (hball ?_)]
    · simp [low, high]
    · rw [mem_closedBall, dist_zero_right]
      refine le_of_sq_le_sq ?_ (by linarith)
      rw [norm_sq_eq]
      simp only [low, high, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith
  have h5 := h'.apply_symm (e'.map_source hq)
  rw [e'.left_inv hq, h3, h4] at h5
  nlinarith [low_nonneg (e' (e.symm !₂[0, 0, c, 0]))]

end Published5.Saddle
