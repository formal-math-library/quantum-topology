import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Standard

/-!
# The tube about a knot next to an extremum of the height

Where the height is critical along lines parallel to the core of a tube, near a non-degenerate
critical point on the core, it differs from the critical value by its linear part in the normal
disc up to a small multiple of the radius. So where it is moreover critical along the circle about
the core it rises radially exactly when it exceeds the value. A slide of the normal discs along
the core keeps the slope of the rays at a critical point.

## Main results

* `Canon.ThinPosition.exists_eventually_ray_pos`, `Canon.ThinPosition.eventually_radial_sub_pos`
* `Canon.ThinPosition.eventually_abs_sub_le`, `Canon.ThinPosition.eventually_radial_pos`
* `Canon.ThinPosition.fderiv_tubeHeight_eq_of_slide`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.ThinPosition

variable {f : Circle × ℂ → SphereThree}

/-- The derivative along a line parallel to the core. -/
theorem deriv_tubeHeight_line (hf : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) (s : ℝ) (w : ℂ) :
    deriv (fun u => tubeHeight f (u, w)) s = fderiv ℝ (tubeHeight f) (s, w) (1, 0) :=
  ((((contDiff_tubeHeight hf).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s w))).deriv

/-- The height in the tube and its differential return after a turn of the core. -/
theorem tubeHeight_periodic (s : ℝ) (w : ℂ) :
    ∃ s' ∈ Icc (0 : ℝ) (2 * Real.pi), Circle.exp s' = Circle.exp s ∧
      tubeHeight f (s', w) = tubeHeight f (s, w) ∧
        fderiv ℝ (tubeHeight f) (s', w) = fderiv ℝ (tubeHeight f) (s, w) := by
  have hp : Periodic (fun u => (Circle.exp u, tubeHeight f (u, w),
      fderiv ℝ (tubeHeight f) (u, w))) (2 * Real.pi) := fun u => by
    have e : ((u + 2 * Real.pi, w) : ℝ × ℂ) = (u, w) + (2 * Real.pi, 0) := by simp
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Circle.exp_add]
    · show tubeHeight f _ = _
      rw [e, tubeHeight_add_two_pi]
    · show fderiv ℝ (tubeHeight f) _ = _
      rw [e, ← fderiv_comp_add_right (f := tubeHeight f)]
      simp only [tubeHeight_add_two_pi]
  obtain ⟨s', hs', h⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos s
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₂
  exact ⟨s', ⟨hs'.1, hs'.2.le⟩, h₁.symm, h₂.symm, h₃.symm⟩

section Critical

variable (hf : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) {θ : ℝ}
  (hd : deriv (fun u => tubeHeight f (u, 0)) θ = 0)
  (hdd : deriv (deriv fun u => tubeHeight f (u, 0)) θ ≠ 0)

include hf hd hdd

/-- Near a non-degenerate critical point on the core, where the height is critical along the core
it is affine in the normal disc up to a small multiple of the radius. -/
theorem eventually_abs_sub_le {e : ℝ} (he : 0 < e) :
    ∀ᶠ q : ℝ × ℂ in 𝓝 (θ, 0), fderiv ℝ (tubeHeight f) q (1, 0) = 0 →
      |tubeHeight f q - tubeHeight f (θ, 0) - fderiv ℝ (tubeHeight f) (θ, 0) (0, q.2)| ≤
        e * ‖q.2‖ := by
  have hG := contDiff_tubeHeight hf
  set z := tubeHeight f
  set g : ℝ × ℂ → ℝ := fun q => fderiv ℝ z q (1, 0)
  have hg : ContDiff ℝ ∞ g := (hG.fderiv_right (by simp)).clm_apply contDiff_const
  have hg0 : g (θ, 0) = 0 := (deriv_tubeHeight_line hf θ 0).symm.trans hd
  set M := fderiv ℝ g (θ, 0)
  set A := M (1, 0)
  have hA : A ≠ 0 := by
    have hD : deriv (fun u => z (u, 0)) = fun u => g (u, 0) :=
      funext fun u => deriv_tubeHeight_line hf u 0
    rw [hD] at hdd
    rwa [show A = deriv (fun u => g (u, 0)) θ from
      ((((hg.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt θ
        ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ (0 : ℂ)))).deriv).symm]
  have hA' : 0 < |A| / 2 := half_pos (abs_pos.2 hA)
  set C := max 1 ((‖M‖ + |A| / 2) / (|A| / 2))
  have hC : 0 < C := one_pos.trans_le (le_max_left _ _)
  have h1 := ((hg.differentiable (by simp) (θ, (0 : ℂ))).hasFDerivAt.isLittleO).def hA'
  have h2 := ((hG.differentiable (by simp) (θ, (0 : ℂ))).hasFDerivAt.isLittleO).def
    (show 0 < e / C by positivity)
  filter_upwards [h1, h2] with q hq hq' hq0
  obtain ⟨t, w⟩ := q
  have hsub : ((t, w) : ℝ × ℂ) - (θ, 0) = (t - θ) • ((1, 0) : ℝ × ℂ) + (0, w) := by simp
  have hnorm : ‖((t, w) : ℝ × ℂ) - (θ, 0)‖ = max |t - θ| ‖w‖ := by simp [Prod.norm_def]
  rw [Real.norm_eq_abs, hnorm, hg0, sub_zero, show g (t, w) = 0 from hq0, zero_sub, abs_neg,
    hsub, map_add, map_smul, smul_eq_mul] at hq
  have hB : |M (0, w)| ≤ ‖M‖ * ‖w‖ := by
    simpa [Prod.norm_def] using M.le_opNorm (0, w)
  have hAt : |(t - θ) * A + M (0, w)| ≥ |A| * |t - θ| - |M (0, w)| := by
    have := abs_sub_abs_le_abs_sub ((t - θ) * A) (-M (0, w))
    rw [abs_neg, sub_neg_eq_add, abs_mul, mul_comm] at this
    exact this
  have hmax : max |t - θ| ‖w‖ ≤ |t - θ| + ‖w‖ :=
    max_le_add_of_nonneg (abs_nonneg _) (norm_nonneg _)
  have ht : |t - θ| ≤ C * ‖w‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg w))
    rw [div_mul_eq_mul_div, le_div_iff₀ hA']
    nlinarith [mul_le_mul_of_nonneg_left hmax hA'.le]
  have hb : max |t - θ| ‖w‖ ≤ C * ‖w‖ :=
    max_le ht (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
  rw [Real.norm_eq_abs, hnorm, hsub, map_add, map_smul,
    show fderiv ℝ z (θ, 0) (1, 0) = 0 from hg0, smul_zero, zero_add] at hq'
  refine hq'.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_)
  field_simp

/-- Near a non-degenerate critical point on the core, where the height is critical along the core
and along the circle about it, it rises radially exactly when it exceeds the critical value. -/
theorem eventually_radial_pos (hne : ∃ v : ℂ, fderiv ℝ (tubeHeight f) (θ, 0) (0, v) ≠ 0) :
    ∀ᶠ q : ℝ × ℂ in 𝓝 (θ, 0), fderiv ℝ (tubeHeight f) q (1, 0) = 0 → q.2 ≠ 0 →
      fderiv ℝ (tubeHeight f) q (0, Complex.I * q.2) = 0 →
        0 < (tubeHeight f q - tubeHeight f (θ, 0)) * fderiv ℝ (tubeHeight f) q (0, q.2) := by
  have hG := contDiff_tubeHeight hf
  set z := tubeHeight f
  set L := (fderiv ℝ z (θ, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
  have hL : ∀ v : ℂ, L v = v.re * L 1 + v.im * L Complex.I := fun v => by
    conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by
      simp [Complex.re_add_im]]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  set G := √(L 1 ^ 2 + L Complex.I ^ 2)
  have hG0 : 0 < G := Real.sqrt_pos.2 <| by
    by_contra! h
    obtain ⟨v, hv⟩ := hne
    have h1 : L 1 = 0 := by nlinarith [sq_nonneg (L 1), sq_nonneg (L Complex.I)]
    have h2 : L Complex.I = 0 := by nlinarith [sq_nonneg (L 1), sq_nonneg (L Complex.I)]
    exact hv (show L v = 0 by rw [hL, h1, h2]; ring)
  have hpyth : ∀ v : ℂ, L v ^ 2 + L (Complex.I * v) ^ 2 = (G * ‖v‖) ^ 2 := fun v => by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      hL v, hL (Complex.I * v)]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, zero_add]
    ring
  set e := G / 4
  have he : 0 < e := by positivity
  have hclose : ∀ᶠ q in 𝓝 (θ, (0 : ℂ)), ‖fderiv ℝ z q - fderiv ℝ z (θ, 0)‖ < e :=
    ((hG.continuous_fderiv (by simp)).sub continuous_const).norm.continuousAt.eventually_lt
      continuousAt_const (by simpa using he)
  filter_upwards [eventually_abs_sub_le hf hd hdd he, hclose] with q hz hq h1 hw hI
  have hdiff : ∀ v : ℂ, ‖v‖ ≤ ‖q.2‖ → |fderiv ℝ z q (0, v) - L v| ≤ e * ‖q.2‖ := fun v hv => by
    refine ((fderiv ℝ z q - fderiv ℝ z (θ, 0)).le_opNorm ((0 : ℝ), v)).trans ?_
    refine mul_le_mul hq.le ?_ (norm_nonneg _) he.le
    simpa [Prod.norm_def] using hv
  have hI' := hdiff (Complex.I * q.2) (by simp)
  rw [hI, zero_sub, abs_neg] at hI'
  have hn : 0 < ‖q.2‖ := norm_pos_iff.2 hw
  have hbig : 3 * (e * ‖q.2‖) ≤ |L q.2| := by
    have h' : L (Complex.I * q.2) ^ 2 ≤ (e * ‖q.2‖) ^ 2 :=
      sq_le_sq' (abs_le.1 hI').1 (abs_le.1 hI').2
    have h'' : (3 * (e * ‖q.2‖)) ^ 2 ≤ L q.2 ^ 2 := by
      have hp : L q.2 ^ 2 + L (Complex.I * q.2) ^ 2 = 16 * (e * ‖q.2‖) ^ 2 := by
        rw [hpyth]; ring
      nlinarith [sq_nonneg (e * ‖q.2‖)]
    exact (le_abs_self _).trans (sq_le_sq.1 h'')
  have h2 := abs_le.1 (hz h1)
  have h3 := abs_le.1 (hdiff q.2 le_rfl)
  have hpos : 0 < e * ‖q.2‖ := mul_pos he hn
  change -_ ≤ _ - L q.2 ∧ _ - L q.2 ≤ _ at h2
  rcases le_abs.1 hbig with h | h
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

omit hdd in
/-- A slide of the normal discs along the core, fixing the core, keeps the slope of the rays at a
critical point on the core. -/
theorem fderiv_tubeHeight_eq_of_slide (hfo : IsOpenEmbedding f)
    (hfl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    {A : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}
    (hA : ∀ z w, ∃ y, A (f (z, w)) = f (y, w)) (hA0 : ∀ z, A (f (z, 0)) = f (z, 0)) (v : ℂ) :
    fderiv ℝ (tubeHeight (A ∘ f)) (θ, 0) (0, v) = fderiv ℝ (tubeHeight f) (θ, 0) (0, v) := by
  set U : ℝ × ℂ → SphereThree := fun q => f (Circle.exp q.1, q.2)
  have hU : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ U (θ, 0) := by
    have h := ((TQFT.isLocalDiffeomorph_circleExp.prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) (θ, (0 : ℂ))).comp (g := f) _ _ (hfl _)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  set g : ℝ × ℂ → ℝ × ℂ := fun q => hU.localInverse (A (U q))
  have hbase : A (U (θ, 0)) = U (θ, 0) := hA0 _
  have hg0 : g (θ, 0) = (θ, 0) := by
    simp only [g, hbase]
    exact hU.localInverse_left_inv hU.localInverse_mem_target
  have hgd : DifferentiableAt ℝ g (θ, 0) := by
    refine (ContMDiffAt.comp (θ, (0 : ℂ)) (g := hU.localInverse) (n := ∞) ?_
      (A.contMDiff.contMDiffAt.comp _ hU.contMDiffAt)).contDiffAt.differentiableAt (by simp)
    rw [comp_apply, hbase]
    exact hU.localInverse_contMDiffAt
  have hUg : ∀ᶠ q in 𝓝 (θ, (0 : ℂ)), U (g q) = A (U q) := by
    have hc : Tendsto (fun q => A (U q)) (𝓝 (θ, (0 : ℂ))) (𝓝 (U (θ, 0))) := by
      have h : ContinuousAt (fun q => A (U q)) (θ, (0 : ℂ)) :=
        A.continuous.continuousAt.comp hU.contMDiffAt.continuousAt
      simpa only [hbase] using h.tendsto
    exact hc.eventually hU.localInverse_eventuallyEq_right
  have hsnd : (fun q => (g q).2) =ᶠ[𝓝 (θ, (0 : ℂ))] Prod.snd := by
    filter_upwards [hUg] with q hq
    obtain ⟨y, hy⟩ := hA (Circle.exp q.1) q.2
    exact (congrArg Prod.snd (hfo.injective (hq.trans hy)) :)
  have heq : tubeHeight (A ∘ f) =ᶠ[𝓝 (θ, (0 : ℂ))] tubeHeight f ∘ g := by
    filter_upwards [hUg] with q hq
    show (A (U q)).1 3 = (U (g q)).1 3
    rw [hq]
  rw [heq.fderiv_eq, fderiv_comp (θ, (0 : ℂ))
    ((contDiff_tubeHeight hf).differentiable (by simp) _) hgd, hg0]
  have h2 : (fderiv ℝ g (θ, 0) (0, v)).2 = v := by
    have h : fderiv ℝ (fun q => (g q).2) (θ, 0) =
        (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (fderiv ℝ g (θ, 0)) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp _ hgd.hasFDerivAt).fderiv
    rw [hsnd.fderiv_eq, fderiv_snd] at h
    exact (DFunLike.congr_fun h.symm ((0 : ℝ), v))
  set u := fderiv ℝ g (θ, 0) (0, v)
  show fderiv ℝ (tubeHeight f) (θ, 0) u = _
  rw [show u = u.1 • ((1, 0) : ℝ × ℂ) + (0, v) by
    refine Prod.ext ?_ ?_ <;> simp [h2], map_add, map_smul,
    ← deriv_tubeHeight_line hf, hd, smul_zero, zero_add]

end Critical

/-- Next to the core, rays near the real one move the height as that one does at the critical
points of the core. -/
theorem exists_eventually_ray_pos (hf : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) {σ a b : ℝ}
    (h : ∀ s, tubeHeight f (s, 0) ∈ Icc a b → deriv (fun u => tubeHeight f (u, 0)) s = 0 →
      0 < σ * fderiv ℝ (tubeHeight f) (s, 0) (0, 1)) :
    ∃ δ > (0 : ℝ), ∀ᶠ w in 𝓝 (0 : ℂ), ∀ s, tubeHeight f (s, w) ∈ Icc a b →
      deriv (fun u => tubeHeight f (u, w)) s = 0 → ‖w - (‖w‖ : ℂ)‖ < δ * ‖w‖ →
        0 < σ * fderiv ℝ (tubeHeight f) (s, w) (0, w) := by
  have hG := contDiff_tubeHeight hf
  have hD := hG.continuous_fderiv (by simp)
  have key : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 1), ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      tubeHeight f (s, p.1) ∈ Icc a b → fderiv ℝ (tubeHeight f) (s, p.1) (1, 0) = 0 →
        0 < σ * fderiv ℝ (tubeHeight f) (s, p.1) (0, p.2) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have hq : Continuous fun p : (ℂ × ℂ) × ℝ => (p.2, p.1.1) := by fun_prop
    by_cases hs : tubeHeight f (s, 0) ∈ Icc a b
    · by_cases h0 : fderiv ℝ (tubeHeight f) (s, 0) (1, 0) = 0
      · have hc : Continuous fun p : (ℂ × ℂ) × ℝ =>
            σ * fderiv ℝ (tubeHeight f) (p.2, p.1.1) (0, p.1.2) :=
          continuous_const.mul ((hD.comp hq).clm_apply (by fun_prop))
        exact (hc.continuousAt.eventually (lt_mem_nhds
          (h s hs ((deriv_tubeHeight_line hf s 0).trans h0)))).mono fun p hp _ _ => hp
      · filter_upwards [(((hD.comp hq).clm_apply continuous_const).continuousAt (x := ((0, 1), s))
          ).eventually_ne h0] with p hp _ hp'
        exact absurd hp' hp
    · filter_upwards [((hG.continuous.comp hq).continuousAt (x := ((0, 1), s))).eventually
        (isClosed_Icc.isOpen_compl.mem_nhds hs)] with p hp hp'
      exact absurd hp' hp
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with w hw s hs hd hwd
  have hn : 0 < ‖w‖ := (norm_nonneg w).lt_of_ne' fun h0 => by
    rw [norm_eq_zero.1 h0] at hwd
    simp at hwd
  set u : ℂ := ((‖w‖⁻¹ : ℝ) : ℂ) * w
  have hu : ‖u - 1‖ < δ := by
    have h1 : u - 1 = ((‖w‖⁻¹ : ℝ) : ℂ) * (w - (‖w‖ : ℂ)) := by
      rw [mul_sub, ← Complex.ofReal_mul, inv_mul_cancel₀ hn.ne', Complex.ofReal_one]
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hn]
    linarith [hwd, mul_comm δ ‖w‖]
  obtain ⟨s', hs', -, hz, hDs⟩ := tubeHeight_periodic (f := f) s w
  have := hball (y := (w, u)) (by
    rw [dist_eq_norm, Prod.norm_def]
    exact max_lt (by simpa using hw) (by simpa using hu)) s' hs' (hz ▸ hs)
    (by rw [hDs, ← deriv_tubeHeight_line hf]; exact hd)
  rw [hDs] at this
  rw [show ((0 : ℝ), w) = ‖w‖ • ((0 : ℝ), u) by
    refine Prod.ext (by simp) ?_
    show w = ‖w‖ • u
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne',
      Complex.ofReal_one, one_mul], map_smul, smul_eq_mul, mul_left_comm]
  exact mul_pos hn this

/-- Next to the core, over an interval in which all critical heights of the core are one value,
non-degenerate and not level in the normal disc, where the height is critical along the core and
along the circle about it, it moves radially away from that value. -/
theorem eventually_radial_sub_pos (hf : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) {a b c : ℝ}
    (h : ∀ s, tubeHeight f (s, 0) ∈ Icc a b → deriv (fun u => tubeHeight f (u, 0)) s = 0 →
      tubeHeight f (s, 0) = c ∧ deriv (deriv fun u => tubeHeight f (u, 0)) s ≠ 0 ∧
        ∃ v : ℂ, fderiv ℝ (tubeHeight f) (s, 0) (0, v) ≠ 0) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ s, tubeHeight f (s, w) ∈ Icc a b →
      deriv (fun u => tubeHeight f (u, w)) s = 0 → w ≠ 0 →
        fderiv ℝ (tubeHeight f) (s, w) (0, Complex.I * w) = 0 →
          0 < (tubeHeight f (s, w) - c) * fderiv ℝ (tubeHeight f) (s, w) (0, w) := by
  have hG := contDiff_tubeHeight hf
  have key : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      tubeHeight f (s, w) ∈ Icc a b → fderiv ℝ (tubeHeight f) (s, w) (1, 0) = 0 → w ≠ 0 →
        fderiv ℝ (tubeHeight f) (s, w) (0, Complex.I * w) = 0 →
          0 < (tubeHeight f (s, w) - c) * fderiv ℝ (tubeHeight f) (s, w) (0, w) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    refine (continuous_swap.tendsto ((0 : ℂ), s)).eventually (p := fun q : ℝ × ℂ =>
      tubeHeight f q ∈ Icc a b → fderiv ℝ (tubeHeight f) q (1, 0) = 0 → q.2 ≠ 0 →
        fderiv ℝ (tubeHeight f) q (0, Complex.I * q.2) = 0 →
          0 < (tubeHeight f q - c) * fderiv ℝ (tubeHeight f) q (0, q.2)) ?_
    by_cases hs : tubeHeight f (s, 0) ∈ Icc a b
    · by_cases h0 : fderiv ℝ (tubeHeight f) (s, 0) (1, 0) = 0
      · have hd := (deriv_tubeHeight_line hf s 0).trans h0
        obtain ⟨rfl, hdd, hne⟩ := h s hs hd
        exact (eventually_radial_pos hf hd hdd hne).mono fun q hq _ h1 => hq h1
      · filter_upwards [((hG.continuous_fderiv (by simp)).clm_apply
          continuous_const).continuousAt.eventually_ne h0] with q hq _ hq'
        exact absurd hq' hq
    · filter_upwards [hG.continuous.continuousAt.eventually
        (isClosed_Icc.isOpen_compl.mem_nhds hs)] with q hq hq'
      exact absurd hq' hq
  filter_upwards [key] with w hw s hs hd hw0 hI
  obtain ⟨s', hs', -, hz, hD⟩ := tubeHeight_periodic (f := f) s w
  rw [← hz, ← hD]
  exact hw s' hs' (hz ▸ hs) (by rw [hD, ← deriv_tubeHeight_line hf]; exact hd) hw0
    (by rw [hD]; exact hI)

end Canon.ThinPosition

end
