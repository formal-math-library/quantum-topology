import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.GermStraightening
import Canon.Other.Proofs.Lemmas.Manifold.SliceNormalForm.PlaneIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.SliceNormalForm.Turns
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Displacement

/-!
# A straight end of an arc in the slice

Near a point where the frontier of a region is a sphere about a point of the first axis, an arc
of the slice that crosses the sphere is turned about that point, level by level, until it runs
along the radius; near a point inside the region an arc that is not horizontal is sheared along
the horizontal lines until it is vertical. Both are slice motions supported near the point.

## Main results

* `Canon.exists_straighten_sphereEnd`, `Canon.exists_straighten_port`.
-/

noncomputable section

open Set Function Topology Metric Filter
open scoped Manifold ContDiff ComplexConjugate RealInnerProductSpace

namespace Canon

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {D : Set E3}

/-- An arc of the slice that crosses a round part of the frontier, centred on the first axis, is
made radial near the crossing by a slice motion supported near it. -/
theorem exists_straighten_sphereEnd (hD : IsClosed D) {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) {b : ℝ}
    (him : 0 < (γ b).im) {c : ℝ} {r : ℝ} (hr : 0 < r)
    (hsph : frontier D ∩ ball (slicePoint (γ b)) r ⊆
      sphere (slicePoint (c : ℂ)) ‖γ b - c‖)
    {v : ℂ} {a : ℝ} (hva : v = a • (γ b - c))
    (hd : 0 < a * (deriv γ b * conj (γ b - c)).re) :
    ∃ h : E3 → E3, IsSliceMotion D h ∧ (∀ q, q ∉ ball (γ b) r → sliceMap h q = q) ∧
      sliceMap h (γ b) = γ b ∧ ∃ φ : ℝ → ℝ, (∀ᶠ t in 𝓝 b, ContDiffAt ℝ ∞ φ t) ∧ φ b = 0 ∧
        0 < deriv φ b ∧ ∀ᶠ t in 𝓝 b, sliceMap h (γ t) = γ b + φ t • v := by
  set w : ℝ → ℂ := fun t ↦ γ t - c
  set w₀ : ℂ := γ b - c
  set d : ℂ := deriv γ b
  have hin : ⟪w₀, d⟫ = (d * conj w₀).re := Complex.inner _ _
  have hw₀ : w₀ ≠ 0 := fun h ↦ by simp [h] at hd
  have ha : a ≠ 0 := fun h ↦ by simp [h] at hd
  set R := ‖w₀‖
  have hR : 0 < R := norm_pos_iff.2 hw₀
  have hw : ∀ t, HasDerivAt w (deriv γ t) t := fun t ↦
    ((hγ.differentiable (by simp) t).hasDerivAt).sub_const _
  -- the arc as a graph over the distance from the centre
  set u : ℝ → ℝ := fun t ↦ ‖w t‖ ^ 2 - R ^ 2
  have hu : ContDiff ℝ ∞ u := ((hγ.sub contDiff_const).norm_sq ℝ).sub contDiff_const
  have hub : u b = 0 := by simp [u, w, R, w₀]
  have hud : HasDerivAt u (2 * ⟪w₀, d⟫) b := ((hw b).norm_sq).sub_const _
  obtain ⟨τ, W, hW, hW0, hτ, hev⟩ := PlaneCurves.exists_localInverse_contDiffOn isOpen_univ
    (mem_univ b) hu.contDiffOn (by
      rw [hud.deriv, hin]
      exact mul_ne_zero two_ne_zero fun h ↦ by simp [h] at hd)
  rw [hub] at hW0
  have hτ0 : τ 0 = b := hub ▸ hev.self_of_nhds
  let z : ℝ → ℂ := fun y ↦ (γ (τ y) - c) / w₀
  have hz : ContDiffOn ℝ ∞ z W :=
    ((hγ.comp_contDiffOn hτ).sub contDiffOn_const).div_const _
  set W' := W ∩ z ⁻¹' Complex.slitPlane
  have hW' : IsOpen W' := hz.continuousOn.isOpen_inter_preimage hW Complex.isOpen_slitPlane
  have hz0 : z 0 = 1 := by simp [z, hτ0, w₀, div_self hw₀]
  have h0W' : (0 : ℝ) ∈ W' := ⟨hW0, by simp [hz0]⟩
  let f : ℝ → ℝ := fun y ↦ (Complex.log (z y)).im
  have hf : ContDiffOn ℝ ∞ f W' := fun y hy ↦
    (Complex.imCLM.contDiff.contDiffAt.comp y
      (((Complex.contDiffAt_log hy.2).restrict_scalars ℝ).comp y
        (hz.contDiffAt (hW.mem_nhds hy.1)))).contDiffWithinAt
  have hf0 : f 0 = 0 := by simp [f, hz0]
  obtain ⟨η₀, hη₀, hηW⟩ := Metric.isOpen_iff.1 hW' 0 h0W'
  let η : ContDiffBump (0 : ℝ) := ⟨η₀ / 4, η₀ / 2, by positivity, by linarith⟩
  have hcut : ContDiff ℝ ∞ fun y ↦ η y • f y :=
    contDiff_bump_smul η.contDiff hW' hf (by
      rw [η.tsupport_eq]
      exact (closedBall_subset_ball (half_lt_self hη₀)).trans hηW)
  -- the angle
  set P := slicePoint (γ b)
  set C := slicePoint (c : ℂ)
  set ρ := min r (γ b).im
  have hρ : 0 < ρ := lt_min hr him
  let χ : ContDiffBump P := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  let g : E3 → ℝ := fun p ↦ -(η (‖p - C‖ ^ 2 - R ^ 2) • f (‖p - C‖ ^ 2 - R ^ 2)) * χ p
  have hg : ContDiff ℝ ∞ g :=
    (hcut.comp (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const)).neg.mul
      χ.contDiff
  have hgsupp : tsupport g ⊆ closedBall P (ρ / 2) := by
    refine (closure_mono (support_mul_subset_right _ _)).trans ?_
    exact χ.tsupport_eq.subset
  have hgpos : tsupport g ⊆ {p | 0 < p 2} := fun p hp ↦ by
    have h1 := hgsupp hp
    rw [mem_closedBall, dist_eq_norm] at h1
    have h2 := PiLp.norm_apply_le (p - P) 2
    simp only [P, PiLp.sub_apply, slicePoint_two, Real.norm_eq_abs] at h1 h2
    show 0 < p 2
    linarith [abs_le.1 (h2.trans h1), min_le_right r (γ b).im]
  have hfr : ∀ x ∈ frontier D, g x = 0 := fun x hx ↦ by
    by_cases hxr : x ∈ ball P r
    · have he : ‖x - C‖ ^ 2 - R ^ 2 = 0 := by
        have := hsph ⟨hx, hxr⟩
        rw [mem_sphere, dist_eq_norm] at this
        rw [this, sub_self]
      simp [g, he, hf0]
    · rw [mem_ball, not_lt] at hxr
      simp [g, χ.zero_of_le_dist (show χ.rOut ≤ dist x P by
        show ρ / 2 ≤ dist x P
        linarith [min_le_left r (γ b).im])]
  obtain ⟨h, hh, hfix, hval⟩ := exists_sliceMotion_turn hD (c : ℂ) hg
    ((isCompact_closedBall P _).of_isClosed_subset (isClosed_tsupport g) hgsupp) hgpos hfr
  have hout : ∀ q, q ∉ ball (γ b) r → sliceMap h q = q := fun q hq ↦ by
    rw [sliceMap, hfix (slicePoint q) ?_, sliceCoord_slicePoint]
    rw [mem_ball, not_lt, dist_eq_norm] at hq
    refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
    have := hgsupp hm
    rw [mem_closedBall, dist_eq_norm, ← map_sub, norm_slicePoint] at this
    linarith [min_le_left r (γ b).im]
  have hA : sliceMap h (γ b) = γ b := by
    rw [sliceMap, hfix _ ?_, sliceCoord_slicePoint]
    show -(η _ • f _) * _ = 0
    simp only [C, R, w₀, ← map_sub, norm_slicePoint, sub_self, hf0, smul_zero, neg_zero, zero_mul]
  -- where the turn is exact
  have hclose : ∀ᶠ t in 𝓝 b, |f (u t)| * ‖w t‖ + ‖γ t - γ b‖ ≤ ρ / 4 := by
    have hcf : ContinuousAt (fun t ↦ f (u t)) b :=
      ContinuousAt.comp (g := f) (f := u)
        (by rw [hub]; exact hf.continuousOn.continuousAt (hW'.mem_nhds h0W'))
        hu.continuous.continuousAt
    have hc : ContinuousAt (fun t ↦ |f (u t)| * ‖w t‖ + ‖γ t - γ b‖) b :=
      (hcf.abs.mul (hγ.continuous.sub continuous_const).norm.continuousAt).add
        (hγ.continuous.sub continuous_const).norm.continuousAt
    refine hc.eventually_mem (Iic_mem_nhds ?_)
    simp [hub, hf0]
    positivity
  have hηev : ∀ᶠ t in 𝓝 b, η (u t) = 1 :=
    (hu.continuous.continuousAt (x := b)).eventually
      (show ∀ᶠ y in 𝓝 (u b), η y = 1 by rw [hub]; exact η.eventuallyEq_one)
  have hwev : ∀ᶠ t in 𝓝 b, w t ≠ 0 :=
    ((hγ.continuous.sub continuous_const).continuousAt).eventually_ne hw₀
  have hline : ∀ᶠ t in 𝓝 b, sliceMap h (γ t) = c + (‖w t‖ / R) • w₀ := by
    filter_upwards [hev, hclose, hηev, hwev] with t ht hcl hη1 hwt
    set G := -f (u t)
    have hsub : ∀ e : ℂ, ‖slicePoint (c + e) - C‖ = ‖e‖ := fun e ↦ by
      simp only [C, ← map_sub, norm_slicePoint, add_sub_cancel_left]
    have hgval : ∀ e : ℂ, ‖e‖ = ‖w t‖ → ‖c + e - γ b‖ ≤ ρ / 4 →
        g (slicePoint (c + e)) = G := fun e he hle ↦ by
      have h1 : χ (slicePoint (c + e)) = 1 := χ.one_of_mem_closedBall (by
        rw [mem_closedBall, dist_eq_norm, ← map_sub, norm_slicePoint]
        exact hle)
      show -(η _ • f _) * _ = _
      rw [hsub, he, h1, mul_one, show ‖w t‖ ^ 2 - R ^ 2 = u t from rfl, hη1, one_smul]
    have hpt : γ t = c + w t := by simp [w]
    have hgt : g (slicePoint (γ t)) = G := by
      rw [hpt]
      refine hgval _ rfl ?_
      rw [← hpt]
      linarith [mul_nonneg (abs_nonneg (f (u t))) (norm_nonneg (w t))]
    have key := hval (slicePoint (γ t)) fun θ hθ ↦ by
      rw [hgt, ← map_sub, sliceTurn_slicePoint, ← map_add]
      refine hgval _ (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]) ?_
      have hexp : ‖Complex.exp ((θ * G : ℝ) * Complex.I) - 1‖ ≤ |f (u t)| := by
        refine (by simpa [mul_comm] using
          Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ * G) : _ ≤ |θ * G|).trans ?_
        rw [abs_mul, abs_neg]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith [hθ.1], hθ.2⟩)
      calc ‖(c : ℂ) + Complex.exp ((θ * G : ℝ) * Complex.I) * (γ t - c) - γ b‖
          = ‖(Complex.exp ((θ * G : ℝ) * Complex.I) - 1) * w t + (γ t - γ b)‖ := by
            congr 1; simp only [w]; ring
        _ ≤ |f (u t)| * ‖w t‖ + ‖γ t - γ b‖ := (norm_add_le _ _).trans (by
            rw [norm_mul]; gcongr)
        _ ≤ ρ / 4 := hcl
    rw [sliceMap, key, hgt, ← map_sub, sliceTurn_slicePoint, ← map_add, sliceCoord_slicePoint]
    congr 1
    have hzt : z (u t) = w t / w₀ := by simp [z, ht, w]
    have hne : w t / w₀ ≠ 0 := div_ne_zero hwt hw₀
    have hexp : Complex.exp (G * Complex.I) * (w t / w₀) = ((‖w t‖ / R : ℝ) : ℂ) := by
      conv_lhs => rw [← Complex.exp_log hne]
      rw [← Complex.exp_add, show (G : ℂ) * Complex.I + Complex.log (w t / w₀) =
          ((Complex.log (w t / w₀)).re : ℂ) by
        conv_lhs => rw [← Complex.re_add_im (Complex.log (w t / w₀))]
        simp only [G, f, hzt, Complex.ofReal_neg]
        ring, ← Complex.ofReal_exp, Complex.log_re, norm_div,
        Real.exp_log (div_pos (norm_pos_iff.2 hwt) hR)]
    rw [Complex.real_smul, ← hexp, mul_assoc, div_mul_cancel₀ _ hw₀]
  refine ⟨h, hh, hout, hA, fun t ↦ (‖w t‖ / R - 1) / a, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hwev] with t ht
    exact ((((hγ.sub contDiff_const).contDiffAt (x := t)).norm ℝ ht).div_const R
      |>.sub contDiffAt_const).div_const a
  · simp [w, R, w₀, div_self (norm_ne_zero_iff.2 hw₀)]
  · have h1 : HasDerivAt (fun t ↦ ‖w t‖) (⟪w₀, d⟫ / R) b := by
      have h2 := ((hw b).norm_sq).sqrt (by simp only [w]; positivity)
      simp only [Real.sqrt_sq (norm_nonneg _)] at h2
      refine h2.congr_deriv ?_
      show 2 * ⟪w₀, d⟫ / (2 * ‖w₀‖) = _
      exact mul_div_mul_left _ _ two_ne_zero
    rw [(((h1.div_const R).sub_const 1).div_const a).deriv, hin,
      show (d * conj w₀).re / R / R / a = a * (d * conj w₀).re / (R ^ 2 * a ^ 2) by field_simp]
    positivity
  · filter_upwards [hline] with t ht
    rw [ht, hva]
    simp only [w₀, smul_smul, div_mul_cancel₀ _ ha]
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring

/-- An arc of the slice that passes a point inside the region, not horizontally, is made vertical
near it by a slice motion supported near the point that keeps every height. -/
theorem exists_straighten_port (hD : IsClosed D) {U : Set ℂ}
    (hUD : ∀ q ∈ U, slicePoint q ∈ interior D ∧ 0 < q.im) {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    {b : ℝ} {r : ℝ} (hr : 0 < r) (hrU : closedBall (γ b) r ⊆ U) {v : ℂ} (hv : v.re = 0)
    (hd : 0 < v.im * (deriv γ b).im) :
    ∃ h : E3 → E3, IsSliceMotion D h ∧ (∀ q, q ∉ ball (γ b) r → sliceMap h q = q) ∧
      sliceMap h (γ b) = γ b ∧ Bijective (sliceMap h) ∧ (∀ q, (sliceMap h q).im = q.im) ∧
      ∃ φ : ℝ → ℝ, (∀ᶠ t in 𝓝 b, ContDiffAt ℝ ∞ φ t) ∧ φ b = 0 ∧
        0 < deriv φ b ∧ ∀ᶠ t in 𝓝 b, sliceMap h (γ t) = γ b + φ t • v := by
  set A := γ b
  have hdim : (deriv γ b).im ≠ 0 := fun h ↦ by simp [h] at hd
  have hvim : v.im ≠ 0 := fun h ↦ by simp [h] at hd
  have hder : ∀ t, HasDerivAt (fun t ↦ γ t - A) (deriv γ t) t := fun t ↦
    ((hγ.differentiable (by simp) t).hasDerivAt).sub_const _
  obtain ⟨g, W, hW, hW0, hg, hg0, hev⟩ := PlaneCurves.exists_graph_of_transverse isOpen_univ
    (mem_univ b) (hγ.sub contDiff_const (g := fun _ ↦ A)).contDiffOn (by simp [A])
    (by rw [(hder b).deriv]; exact hdim)
  have hg0' : g 0 = 0 := by rw [hg0]; simp [A]
  let χ : ContDiffBump (0 : ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  obtain ⟨M, hM⟩ := χ.hasCompactSupport.deriv.exists_bound_of_continuous
    ((χ.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hsmall : ∀ᶠ y in 𝓝 (0 : ℝ), y ∈ W ∧ M * |g y| ≤ 1 / 2 :=
    Filter.Eventually.and (hW.mem_nhds hW0)
      ((continuousAt_const.mul (hg.continuousOn.continuousAt (hW.mem_nhds hW0)).abs).eventually
        (ge_mem_nhds (by simp [hg0'])))
  obtain ⟨δ₀, hδ₀, hδsub⟩ := nhds_basis_closedBall.eventually_iff.1 hsmall
  set δ := min δ₀ (r / 2)
  have hδ : 0 < δ := lt_min hδ₀ (half_pos hr)
  let η : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  set e : ℝ → ℝ := fun y ↦ η y • g y
  have he : ContDiff ℝ ∞ e := contDiff_bump_smul η.contDiff hW hg (by
    rw [η.tsupport_eq]
    exact fun y hy ↦ (hδsub (closedBall_subset_closedBall (min_le_left _ _) hy)).1)
  have heM : ∀ y, M * |e y| ≤ 1 / 2 := fun y ↦ by
    by_cases hy : y ∈ closedBall (0 : ℝ) δ
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ hM0)
        (hδsub (closedBall_subset_closedBall (min_le_left _ _) hy)).2
      rw [show |e y| = |η y| * |g y| from abs_mul _ _, abs_of_nonneg η.nonneg]
      exact mul_le_of_le_one_left (abs_nonneg _) η.le_one
    · simp [e, η.zero_of_le_dist (not_le.1 hy).le]
  -- the shears
  let V : ℝ × ℝ → ℝ := fun p ↦ -(e (p.1 - A.im) * χ (p.2 - A.re))
  have hV : ContDiff ℝ ∞ V := ((he.comp (contDiff_fst.sub contDiff_const)).mul
    (χ.contDiff.comp (contDiff_snd.sub contDiff_const))).neg
  let L : ℂ ≃L[ℝ] ℝ × ℝ :=
    Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
  set κ := Real.smoothTransition
  let S : ℝ → ℂ → ℂ := fun s q ↦ q + ((κ s * V (q.im, q.re) : ℝ) : ℂ)
  have hcoord : ContDiff ℝ ∞ fun p : ℝ × ℂ ↦ (p.2.im, p.2.re) :=
    (Complex.imCLM.contDiff.comp contDiff_snd).prodMk (Complex.reCLM.contDiff.comp contDiff_snd)
  have hS : ContDiff ℝ ∞ (uncurry S) := contDiff_snd.add (Complex.ofRealCLM.contDiff.comp
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (hV.comp hcoord)))
  have hdiff : ∀ s, ∃ Ψ : ℂ ≃ₘ[ℝ] ℂ, ⇑Ψ = S s := fun s ↦ by
    obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_fibre (v := fun p ↦ κ s * V p)
      (contDiff_const.mul hV) fun p x ↦ by
        have h1 : HasFDerivAt (fun p ↦ κ s * V p) (κ s • fderiv ℝ V p) p :=
          (hV.differentiable (by simp) p).hasFDerivAt.const_mul _
        have h2 : fderiv ℝ V p (0, x) = -(e (p.1 - A.im) * (deriv χ (p.2 - A.re) * x)) := by
          have hp : HasDerivAt (fun u : ℝ ↦ (p.1, p.2 + u * x)) (0, x) 0 := by
            simpa using (hasDerivAt_const (0 : ℝ) p.1).prodMk
              (((hasDerivAt_id (0 : ℝ)).mul_const x).const_add p.2)
          have d1 : HasDerivAt (fun u : ℝ ↦ V (p.1, p.2 + u * x)) (fderiv ℝ V p (0, x)) 0 :=
            HasFDerivAt.comp_hasDerivAt (l := V) (f := fun u : ℝ ↦ (p.1, p.2 + u * x)) (0 : ℝ)
              (by simpa using (hV.differentiable (by simp) p).hasFDerivAt) hp
          have d2 : HasDerivAt (fun u : ℝ ↦ V (p.1, p.2 + u * x))
              (-(e (p.1 - A.im) * (deriv χ (p.2 - A.re) * x))) 0 := by
            have hc : HasDerivAt (fun u : ℝ ↦ p.2 + u * x - A.re) x 0 := by
              simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const x).const_add p.2).sub_const A.re)
            have hχ := ((χ.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
              (p.2 - A.re)).hasDerivAt
            rw [show p.2 - A.re = p.2 + 0 * x - A.re by ring] at hχ
            exact ((HasDerivAt.comp (h₂ := χ) (h := fun u ↦ p.2 + u * x - A.re) (0 : ℝ)
              hχ hc).const_mul (e (p.1 - A.im))).neg.congr_deriv (by simp)
          exact d1.unique d2
        rw [h1.fderiv, smul_apply, smul_eq_mul, h2, norm_mul,
          norm_neg, norm_mul, norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        have h3 : ‖e (p.1 - A.im)‖ * ‖deriv χ (p.2 - A.re)‖ ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)).trans
            (by rw [mul_comm, Real.norm_eq_abs]; exact heM _)
        calc κ s * (‖e (p.1 - A.im)‖ * (‖deriv χ (p.2 - A.re)‖ * ‖x‖))
            ≤ 1 * (‖e (p.1 - A.im)‖ * (‖deriv χ (p.2 - A.re)‖ * ‖x‖)) :=
              mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (by positivity)
          _ = ‖e (p.1 - A.im)‖ * ‖deriv χ (p.2 - A.re)‖ * ‖x‖ := by ring
          _ ≤ 1 / 2 * ‖x‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    refine ⟨L.toDiffeomorph.trans (Φ.trans L.toDiffeomorph.symm), funext fun q ↦ ?_⟩
    show L.symm (Φ (L q)) = _
    rw [hΦ]
    refine Complex.ext ?_ ?_ <;> simp [L, S]
  have hSd : ∀ s q, Injective (fderiv ℝ (S s) q) := fun s q ↦ by
    obtain ⟨Ψ, hΨ⟩ := hdiff s
    have hb := (Ψ.mfderivToContinuousLinearEquiv (by simp) q).bijective
    have hb' : Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ q) := hb
    rw [mfderiv_eq_fderiv, hΨ] at hb'
    exact hb'.1
  obtain ⟨T, hT, hTS, hST⟩ := exists_inverse_family hS
    (fun s ↦ by obtain ⟨Ψ, hΨ⟩ := hdiff s; exact hΨ ▸ Ψ.bijective) hSd
  set K := closedBall A r ∩ {q : ℂ | |q.im - A.im| ≤ r / 2 ∧ |q.re - A.re| ≤ r / 2}
  have hzero : ∀ q : ℂ, r / 2 ≤ |q.im - A.im| ∨ r / 2 ≤ |q.re - A.re| → V (q.im, q.re) = 0 := by
    rintro q (hq | hq)
    · simp [V, e, η.zero_of_le_dist (show η.rOut ≤ dist (q.im - A.im) 0 by
        rw [Real.dist_0_eq_abs]; exact (min_le_right _ _).trans hq)]
    · simp [V, χ.zero_of_le_dist (show χ.rOut ≤ dist (q.re - A.re) 0 by
        rwa [Real.dist_0_eq_abs])]
  have hball : ∀ q : ℂ, |q.im - A.im| < r / 2 → |q.re - A.re| < r / 2 → q ∈ ball A r :=
    fun q h1 h2 ↦ by
      rw [mem_ball, dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      simp only [Complex.sub_re, Complex.sub_im]
      linarith
  have hfix : ∀ s, ∀ q ∉ closedBall A r, S s q = q := fun s q hq ↦ by
    have : V (q.im, q.re) = 0 := hzero q (by
      by_contra hcon
      rw [not_or, not_le, not_le] at hcon
      exact hq (ball_subset_closedBall (hball q hcon.1 hcon.2)))
    simp [S, this]
  have hiso := isIsotopicToIdIn_of_family (isCompact_closedBall A r) hrU hS hT hTS hST
    (fun q ↦ by simp [S, κ]) hfix
  obtain ⟨h, hh, hmap⟩ := exists_sliceMotion_of_isotopy hD hUD hiso
  have hS1 : ∀ q, sliceMap h q = q + ((V (q.im, q.re) : ℝ) : ℂ) := fun q ↦ by
    rw [hmap]
    simp [S, κ]
  have hline : ∀ᶠ t in 𝓝 b, sliceMap h (γ t) = A + ((γ t).im - A.im : ℝ) * Complex.I := by
    have hc : Tendsto (fun t ↦ γ t - A) (𝓝 b) (𝓝 0) :=
      (hγ.continuous.sub continuous_const).tendsto' _ _ (sub_self A)
    filter_upwards [hev,
      ((Complex.imCLM.continuous.tendsto' 0 0 (by simp)).comp hc).eventually η.eventuallyEq_one,
      ((Complex.reCLM.continuous.tendsto' 0 0 (by simp)).comp hc).eventually χ.eventuallyEq_one]
      with t ht h1 h2
    simp only [comp_apply, Complex.imCLM_apply, Complex.reCLM_apply, Pi.one_apply,
      Complex.sub_im, Complex.sub_re] at h1 h2
    have ht' := congrArg Complex.re ht
    simp only [Complex.sub_im, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im] at ht'
    rw [hS1]
    refine Complex.ext ?_ ?_ <;> simp [V, e, h1, h2]
    linarith
  refine ⟨h, hh, fun q hq ↦ ?_, ?_, hmap ▸ hiso.bijective, fun q ↦ by simp [hS1],
    fun t ↦ ((γ t).im - A.im) / v.im, ?_, ?_, ?_, ?_⟩
  · rw [hS1, hzero q (by
      by_contra hcon
      rw [not_or, not_le, not_le] at hcon
      exact hq (hball q hcon.1 hcon.2)), Complex.ofReal_zero, add_zero]
  · rw [hS1]
    simp [V, e, hg0']
  · exact .of_forall fun t ↦
      (((Complex.imCLM.contDiff.comp hγ).sub contDiff_const).div_const _).contDiffAt
  · simp [A]
  · have hφd : HasDerivAt (fun t ↦ ((γ t).im - A.im) / v.im)
        (Complex.imCLM (deriv γ b) / v.im) b :=
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt b
        (hγ.differentiable (by simp) b).hasDerivAt).sub_const _).div_const _
    rw [hφd.deriv]
    rw [Complex.imCLM_apply, show (deriv γ b).im / v.im = v.im * (deriv γ b).im / v.im ^ 2 by
      field_simp]
    positivity
  · filter_upwards [hline] with t ht
    rw [ht]
    refine Complex.ext ?_ ?_ <;> simp [hv, hvim]

end Canon

end
