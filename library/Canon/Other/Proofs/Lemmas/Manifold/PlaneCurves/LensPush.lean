import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Canon.Other.Proofs.Lemmas.Manifold.Link.Motion
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.LensCoord
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Pushing the half disc below the axis along graphs

Disjoint graphs over the relative height are invariant under a flow with compact support near the
half disc which lowers the relative height. After enough time the half disc lies below the axis, and
no point below the axis is raised above it.

## Main results

* `Canon.PlaneCurves.exists_motion_lensPush`
-/

noncomputable section

open Complex Set Filter Function Metric
open scoped Topology ContDiff Manifold NNReal

namespace Canon.PlaneCurves

variable {n : ℕ} {f : Fin n → ℝ → ℝ} {δ : ℝ}

/-- The derivative of a point along a path of coordinates. -/
private lemma hasDerivAt_lensPoint_graph {g η : ℝ → ℝ} {g' a t : ℝ}
    (hg : HasDerivAt g g' (η t)) (hη : HasDerivAt η a t) (h : |g (η t)| < 1) :
    HasDerivAt (fun s => lensPoint (g (η s) + η s * I))
      ((g' * a : ℝ) + (a * √(1 - g (η t) ^ 2) -
        η t * g (η t) * g' * a / √(1 - g (η t) ^ 2) : ℝ) * I) t := by
  have hv : 0 < 1 - g (η t) ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 h)
  have hx := hg.comp t hη
  have hy := hη.mul (((hx.pow 2).const_sub 1).sqrt hv.ne')
  refine (hx.ofReal_comp.add (hy.ofReal_comp.mul_const I)).congr_of_eventuallyEq
    (.of_forall fun s => by simp [lensPoint]) |>.congr_deriv ?_
  simp only [comp_apply, Pi.pow_apply]
  congr 3
  field_simp
  ring

/-- A bump of the interval which is `1` up to `1 - 3δ/4` and `0` from `1 - δ/2` on. -/
private lemma exists_cutoff (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, |x| ≤ 1 - 3 * δ / 4 → θ x = 1) ∧ ∀ x, 1 - δ / 2 ≤ |x| → θ x = 0 := by
  let θ : ContDiffBump (0 : ℝ) := ⟨1 - 3 * δ / 4, 1 - δ / 2, by linarith, by linarith⟩
  exact ⟨θ, θ.contDiff, fun x => ⟨θ.nonneg, θ.le_one⟩,
    fun x hx => θ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx),
    fun x hx => θ.zero_of_le_dist (show 1 - δ / 2 ≤ dist x 0 by rwa [Real.dist_eq, sub_zero])⟩

/-- The relative velocity which keeps each graph. -/
private lemma exists_slope (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hfb : ∀ i t, |f i t| ≤ 1 - δ) (hfne : ∀ i j, i ≠ j → ∀ t, f i t ≠ f j t) :
    ∃ m : ℂ → ℝ, ContDiff ℝ ∞ m ∧ (∀ z, 1 - δ / 2 ≤ |z.re| → m z = 0) ∧
      ∀ i z, z.re = f i (lensCoord z).im →
        m z = deriv (f i) (lensCoord z).im / √(1 - z.re ^ 2) ^ 3 := by
  classical
  obtain ⟨θ, hθ, -, hθ1, hθ0⟩ := exists_cutoff hδ hδ1
  -- the interpolation of the slopes
  set L : ℂ → ℝ := fun z => ∑ i, deriv (f i) (lensCoord z).im *
    ∏ j ∈ Finset.univ.erase i, ((z.re - f j (lensCoord z).im) /
      (f i (lensCoord z).im - f j (lensCoord z).im))
  set m : ℂ → ℝ := fun z => θ z.re * (L z / √(1 - z.re ^ 2) ^ 3)
  refine ⟨m, contDiff_iff_contDiffAt.2 fun z => ?_, fun z hz => by simp [m, hθ0 _ hz],
    fun i z hz => ?_⟩
  · rcases lt_or_ge |z.re| (1 - δ / 4) with hz | hz
    · have hz1 : |z.re| < 1 := by linarith
      have hη : ContDiffAt ℝ ∞ (fun w => (lensCoord w).im) z :=
        imCLM.contDiff.contDiffAt.comp z (contDiffAt_lensCoord hz1)
      have hfη : ∀ j, ContDiffAt ℝ ∞ (fun w => f j (lensCoord w).im) z := fun j =>
        (hf j).contDiffAt.comp z hη
      refine (hθ.comp reCLM.contDiff).contDiffAt.mul
        ((ContDiffAt.sum fun i _ => ?_).div
          (((contDiffAt_const.sub (reCLM.contDiff.pow 2).contDiffAt).sqrt
            (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hz1)).ne').pow 3)
          (pow_ne_zero _ (sqrt_one_sub_sq_pos hz1).ne'))
      exact ((contDiff_infty_iff_deriv.1 (hf i)).2.contDiffAt.comp z hη).mul
        (contDiffAt_prod fun j hj => (reCLM.contDiff.contDiffAt.sub (hfη j)).div
          ((hfη i).sub (hfη j))
            (sub_ne_zero.2 (hfne i j (Ne.symm (Finset.ne_of_mem_erase hj)) _)))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_re.abs.continuousAt.eventually_const_lt
        (show 1 - δ / 2 < |z.re| by linarith)] with w hw
      simp [m, hθ0 _ hw.le]
  · have hzb : |z.re| ≤ 1 - 3 * δ / 4 := by rw [hz]; linarith [hfb i (lensCoord z).im]
    simp only [m, hθ1 _ hzb, one_mul, L]
    congr 1
    rw [Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => absurd (Finset.mem_univ i) h)]
    · rw [Finset.prod_eq_one fun j hj => ?_, mul_one]
      rw [← hz, div_self]
      rw [hz]
      exact sub_ne_zero.2 (hfne i j (Ne.symm (Finset.ne_of_mem_erase hj)) _)
    · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_erase.2
        ⟨Ne.symm hji, Finset.mem_univ i⟩) ?_)
      rw [hz, sub_self, zero_div]

/-- **The push of the half disc**: a motion with compact support near the half disc keeps a set
made there of disjoint graphs over the relative height, brings the half disc below the axis and
raises no point above it. -/
theorem exists_motion_lensPush (hδ : 0 < δ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hfb : ∀ i t, |f i t| ≤ 1 - δ) (hfne : ∀ i j, i ≠ j → ∀ t, f i t ≠ f j t) {C U : Set ℂ}
    (hU : IsOpen U) (hHU : upperHalfBall ⊆ U)
    (hC : ∀ᶠ z in 𝓝ˢ upperHalfBall,
      (z ∈ C ↔ |z.re| < 1 ∧ ∃ i, z.re = f i (lensCoord z).im)) :
    ∃ (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) (K : Set ℂ), IsCompact K ∧ K ⊆ U ∧
      (∀ τ, ∀ x ∉ K, T.toFun τ x = x) ∧ T.toFun 1 '' C = C ∧
      (∀ z ∈ upperHalfBall, (T.toFun 1 z).im < 0) ∧ ∀ z, z.im < 0 → (T.toFun 1 z).im < 0 := by
  classical
  wlog hδ1 : δ ≤ 1 generalizing δ
  · exact this (δ := 1) one_pos (fun i t => (hfb i t).trans (by linarith)) le_rfl
  obtain ⟨m, hm, hm0, hmf⟩ := exists_slope hδ hδ1 hf hfb hfne
  obtain ⟨θ, hθ, hθI, hθ1, hθ0⟩ := exists_cutoff (δ := δ / 2) (half_pos hδ) (by linarith)
  obtain ⟨N, hNo, hHN, hN⟩ := mem_nhdsSet_iff_exists.1 hC
  obtain ⟨χ₀, hχ₀, hχ₀1, hχ₀c, hχ₀N⟩ := exists_contDiff_bump
    ((isCompact_closedBall (0 : ℂ) 1).inter_right (isClosed_le continuous_const continuous_im))
    (hU.inter hNo) (subset_inter hHU hHN)
  set χ : ℂ → ℝ := fun z => Real.smoothTransition (χ₀ z)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp hχ₀
  have hχnn : ∀ z, 0 ≤ χ z := fun z => Real.smoothTransition.nonneg _
  have hχK : ∀ z ∉ tsupport χ₀, χ z = 0 := fun z hz => by
    simp [χ, image_eq_zero_of_notMem_tsupport hz, Real.smoothTransition.zero]
  have hχ1 : ∀ z ∈ upperHalfBall, χ z = 1 := fun z hz => by
    simp [χ, hχ₀1.self_of_nhdsSet z hz, Real.smoothTransition.one]
  -- the field
  set V : ℂ → ℂ := fun z =>
    (-χ z) • (((m z * (1 - z.re ^ 2) : ℝ) : ℂ) + ((1 - z.im * z.re * m z : ℝ) : ℂ) * I)
  have hV : ContDiff ℝ ∞ V := hχ.neg.smul
    ((ofRealCLM.contDiff.comp (hm.mul (contDiff_const.sub (reCLM.contDiff.pow 2)))).add
      ((ofRealCLM.contDiff.comp (contDiff_const.sub
        ((imCLM.contDiff.mul reCLM.contDiff).mul hm))).mul contDiff_const))
  have hVc : HasCompactSupport V := by
    refine hχ₀c.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun z hz => ?_) (isClosed_tsupport _))
    by_contra h
    exact hz (by simp [V, hχK z h])
  obtain ⟨B, hB⟩ := hVc.exists_bound_of_continuous hV.continuous
  obtain ⟨Lip, hLip⟩ := (hV.of_le (by simp) : ContDiff ℝ 1 V).lipschitzWith_of_hasCompactSupport
    hVc one_ne_zero
  obtain ⟨Φ, hΦ, hΦ0, hΦadd, hΦd⟩ :=
    exists_smoothFlow hLip (L := ⟨B, (norm_nonneg _).trans (hB 0)⟩) hB hV
  have huniq : ∀ (γ : ℝ → ℂ), (∀ t, HasDerivAt γ (V (γ t)) t) → ∀ t, Φ t (γ 0) = γ t :=
    fun γ hγ t => congrFun (integralCurve_unique hLip (γ := fun u => Φ u (γ 0)) (δ := γ)
      (hΦd (γ 0)) hγ (t₀ := 0) (hΦ0 _)) t
  have hstill : ∀ z, V z = 0 → ∀ t, Φ t z = z := fun z hz =>
    huniq (fun _ => z) fun t => by rw [hz]; exact hasDerivAt_const _ _
  have hfix : ∀ t, ∀ z ∉ tsupport χ₀, Φ t z = z := fun t z hz =>
    hstill z (by simp [V, hχK z hz]) t
  -- each graph is invariant
  have hCinv : ∀ t z, z ∈ C → Φ t z ∈ C := by
    intro t z hzC
    by_cases hzK : z ∈ tsupport χ₀
    swap
    · rwa [hfix t z hzK]
    obtain ⟨hzr, i, hzi⟩ := (hN (hχ₀N hzK).2).1 hzC
    set G : ℝ → ℂ := fun η => lensPoint (f i η + η * I)
    have hf1 : ∀ η, |f i η| < 1 := fun η => by linarith [hfb i η]
    have hGre : ∀ η, |((f i η : ℂ) + η * I).re| < 1 := fun η => by simpa using hf1 η
    have hGc : ∀ η, lensCoord (G η) = f i η + η * I := fun η => lensCoord_lensPoint (hGre η)
    have hG : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun η =>
      ContDiffAt.comp (g := lensPoint) η (contDiffAt_lensPoint (hGre η))
        ((ofRealCLM.contDiff.comp (hf i)).add
          (ofRealCLM.contDiff.mul (contDiff_const (c := I)))).contDiffAt
    set a : ℝ → ℝ := fun η => -χ (G η) / √(1 - f i η ^ 2)
    have ha : ContDiff ℝ ∞ a := (hχ.comp hG).neg.div
      ((contDiff_const.sub ((hf i).pow 2)).sqrt fun η =>
        (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 (hf1 η))).ne')
      fun η => (sqrt_one_sub_sq_pos (hf1 η)).ne'
    have hS : IsCompact (tsupport χ₀ ∩ {w | |w.re| ≤ 1 - δ}) :=
      hχ₀c.isCompact.inter_right (isClosed_le continuous_re.abs continuous_const)
    have hac : HasCompactSupport a := by
      refine HasCompactSupport.intro (hS.image_of_continuousOn (f := fun w => (lensCoord w).im)
        fun w hw => (continuous_im.continuousAt.comp (contDiffAt_lensCoord
          (show |w.re| < 1 by linarith [show |w.re| ≤ 1 - δ from hw.2])).continuousAt
            ).continuousWithinAt) fun η hη => ?_
      have : G η ∉ tsupport χ₀ := fun h => hη ⟨G η, ⟨h, by
        show |(G η).re| ≤ 1 - δ
        rw [← lensCoord_re, hGc]
        simpa using hfb i η⟩, by simp [hGc, -lensCoord_im]⟩
      simp [a, hχK _ this]
    obtain ⟨B', hB'⟩ := hac.exists_bound_of_continuous ha.continuous
    obtain ⟨Lip', hLip'⟩ := (ha.of_le (by simp) : ContDiff ℝ 1 a).lipschitzWith_of_hasCompactSupport
      hac one_ne_zero
    obtain ⟨η, hη0, hη⟩ := exists_integralCurve hLip' (L := ⟨B', (norm_nonneg _).trans (hB' 0)⟩)
      hB' (lensCoord z).im
    have hGz : G (η 0) = z := by
      show lensPoint _ = z
      rw [hη0, ← hzi, ← lensCoord_re z, re_add_im, lensPoint_lensCoord hzr]
    have hcurve : ∀ s, HasDerivAt (fun s => G (η s)) (V (G (η s))) s := fun s => by
      refine (hasDerivAt_lensPoint_graph ((hf i).differentiable (by simp) (η s)).hasDerivAt
        (hη s) (hf1 _)).congr_deriv ?_
      have hre' : (G (η s)).re = f i (η s) := by simp [G]
      have him' : (G (η s)).im = η s * √(1 - f i (η s) ^ 2) := by simp [G]
      have hm' : m (G (η s)) = deriv (f i) (η s) / √(1 - f i (η s) ^ 2) ^ 3 := by
        have h := hmf i (G (η s)) (by simp [hGc, hre', -lensCoord_im])
        rwa [hre', show (lensCoord (G (η s))).im = η s by simp [hGc, -lensCoord_im]] at h
      have hs := sqrt_one_sub_sq_pos (hf1 (η s))
      have hsq := Real.sq_sqrt (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 (hf1 (η s)))).le
      refine Complex.ext ?_ ?_ <;> simp only [V, a, hre', him', hm', Complex.real_smul, mul_re,
        mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero,
        add_zero, zero_add, mul_one, sub_self, neg_re, neg_im, ofReal_neg, neg_zero]
      · field_simp
        rw [hsq]
      · field_simp; rw [← hsq]; ring
    have h := huniq _ hcurve t
    rw [hGz] at h
    by_cases hK : G (η t) ∈ tsupport χ₀
    · rw [h]
      exact (hN (hχ₀N hK).2).2 ⟨by simpa [G] using hf1 (η t), i, by simp [hGc, G, -lensCoord_im]⟩
    · have hne := hfix (-t) _ hK
      rw [← h, ← hΦadd, neg_add_cancel, hΦ0] at hne
      rwa [← hne]
  -- a height which never rises
  set σ : ℝ → ℝ := fun x => 1 - θ x * x ^ 2
  have hσ : ContDiff ℝ ∞ σ := contDiff_const.sub (hθ.mul (contDiff_id.pow 2))
  have hσ0 : ∀ x, 0 < σ x ∧ σ x ≤ 1 ∧ 1 - x ^ 2 ≤ σ x := fun x => by
    refine ⟨?_, ?_, ?_⟩
    · rcases lt_or_ge |x| (1 - δ / 2 / 2) with h | h
      · have : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one x).2 (by linarith)
        have := mul_le_of_le_one_left (sq_nonneg x) (hθI x).2
        simp only [σ]; linarith
      · simp [σ, hθ0 x h]
    · have := mul_nonneg (hθI x).1 (sq_nonneg x)
      simp only [σ]; linarith
    · have := mul_le_of_le_one_left (sq_nonneg x) (hθI x).2
      simp only [σ]; linarith
  have hdσ : ∀ x, |x| < 1 - δ / 2 → deriv σ x = -2 * x ∧ σ x = 1 - x ^ 2 := fun x hx => by
    have hev : σ =ᶠ[𝓝 x] fun u => 1 - u ^ 2 := by
      filter_upwards [continuous_abs.continuousAt.eventually_lt_const
        (show |x| < 1 - 3 * (δ / 2) / 4 by linarith)] with u hu
      simp [σ, hθ1 u hu.le]
    exact ⟨by rw [hev.deriv_eq]; simp, hev.eq_of_nhds⟩
  have hVre : ∀ w, (V w).re = -χ w * (m w * (1 - w.re ^ 2)) := fun w => by simp [V, -ofReal_pow]
  have hVim : ∀ w, (V w).im = -χ w * (1 - w.im * w.re * m w) := fun w => by simp [V, -ofReal_pow]
  have hE : ∀ z t, HasDerivAt (fun t => (Φ t z).im / √(σ (Φ t z).re))
      (-χ (Φ t z) / √(σ (Φ t z).re)) t := by
    intro z t
    have hy := imCLM.hasFDerivAt.comp_hasDerivAt t (hΦd z t)
    have hx := reCLM.hasFDerivAt.comp_hasDerivAt t (hΦd z t)
    have hq := (((hσ.differentiable (by simp) _).hasDerivAt.comp t hx).sqrt
      (hσ0 _).1.ne')
    refine (hy.div hq (Real.sqrt_pos.2 (hσ0 _).1).ne').congr_deriv ?_
    simp only [comp_apply, imCLM_apply, reCLM_apply, hVre, hVim]
    set w := Φ t z
    have hs := Real.sqrt_pos.2 (hσ0 w.re).1
    have hsq := Real.sq_sqrt (hσ0 w.re).1.le
    by_cases hw : 1 - δ / 2 ≤ |w.re|
    · rw [hm0 w hw]; field_simp; ring
    · obtain ⟨hd, he⟩ := hdσ _ (not_le.1 hw)
      rw [hd, ← he]
      field_simp
      rw [hsq]
      ring
  have hanti : ∀ z, Antitone fun t => (Φ t z).im / √(σ (Φ t z).re) := fun z =>
    antitone_of_hasDerivAt_nonpos (hE z)
      fun t => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hχnn _)) (Real.sqrt_nonneg _)
  have hsign : ∀ w : ℂ, (0 ≤ w.im / √(σ w.re) ↔ 0 ≤ w.im) := fun w =>
    ⟨fun h => by
      have h' := mul_nonneg h (Real.sqrt_nonneg (σ w.re))
      rwa [div_mul_cancel₀ _ (Real.sqrt_pos.2 (hσ0 w.re).1).ne'] at h',
      fun h => div_nonneg h (Real.sqrt_nonneg _)⟩
  -- while it is not below the axis a point of the half disc stays in it
  have hstay : ∀ z ∈ upperHalfBall, ∀ t, 0 ≤ t → 0 ≤ (Φ t z).im → Φ t z ∈ upperHalfBall := by
    intro z hz t ht hti
    have him : ∀ u ∈ Icc 0 t, 0 ≤ (Φ u z).im := fun u hu =>
      (hsign _).1 (((hsign _).2 hti).trans (hanti z hu.2))
    refine ⟨mem_closedBall_zero_iff.2 ?_, hti⟩
    set g : ℂ → ℝ := fun w => 2 * χ w * w.re * m w
    obtain ⟨c, hc⟩ := (HasCompactSupport.intro hχ₀c.isCompact fun w hw => by
      simp [g, hχK w hw] : HasCompactSupport g).exists_bound_of_continuous
        (((continuous_const.mul hχ.continuous).mul continuous_re).mul hm.continuous)
    have hG : ∀ u, HasDerivAt (fun u => normSq (Φ u z) - 1)
        (g (Φ u z) * (normSq (Φ u z) - 1) - 2 * χ (Φ u z) * (Φ u z).im) u := fun u => by
      have hx := reCLM.hasFDerivAt.comp_hasDerivAt u (hΦd z u)
      have hy := imCLM.hasFDerivAt.comp_hasDerivAt u (hΦd z u)
      refine (((hx.mul hx).add (hy.mul hy)).sub_const 1).congr_of_eventuallyEq
        (.of_forall fun s => by simp [normSq_apply]) |>.congr_deriv ?_
      simp only [comp_apply, imCLM_apply, reCLM_apply, hVre, hVim, g, normSq_apply]
      ring
    have hle : ∀ ε > 0, normSq (Φ t z) - 1 ≤ ε * Real.exp ((c + 1) * t) := fun ε hε => by
      refine image_le_of_deriv_right_lt_deriv_boundary
        (f := fun u => normSq (Φ u z) - 1)
        (B := fun u => ε * Real.exp ((c + 1) * u))
        (fun u _ => (hG u).continuousAt.continuousWithinAt)
        (fun u _ => (hG u).hasDerivWithinAt) ?_
        (fun u => (((hasDerivAt_id u).const_mul (c + 1)).exp.const_mul ε))
        (fun u hu he => ?_) (right_mem_Icc.2 ht)
      · rw [hΦ0, mul_zero, Real.exp_zero, mul_one, normSq_eq_norm_sq]
        nlinarith [norm_nonneg z, mem_closedBall_zero_iff.1 hz.1]
      · rw [he]
        have hpos : 0 < ε * Real.exp ((c + 1) * u) := mul_pos hε (Real.exp_pos _)
        have h2 : g (Φ u z) ≤ c := (le_abs_self _).trans (hc _)
        have h3 := mul_le_mul_of_nonneg_right h2 hpos.le
        have h4 := mul_nonneg (hχnn (Φ u z)) (him u (Ico_subset_Icc_self hu))
        simp only [id]
        nlinarith
    have hn : normSq (Φ t z) ≤ 1 := le_of_forall_pos_le_add fun ε hε => by
      have := hle (ε / Real.exp ((c + 1) * t)) (div_pos hε (Real.exp_pos _))
      rw [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at this
      linarith
    rw [normSq_eq_norm_sq] at hn
    nlinarith [norm_nonneg (Φ t z)]
  have hdown : ∀ z ∈ upperHalfBall, (Φ 2 z).im < 0 := by
    intro z hz
    by_contra hn
    rw [not_lt] at hn
    set E : ℝ → ℝ := fun t => (Φ t z).im / √(σ (Φ t z).re)
    have hE1 : ∀ t ∈ Icc (0 : ℝ) 2, -χ (Φ t z) / √(σ (Φ t z).re) ≤ -1 := fun t ht => by
      rw [hχ1 _ (hstay z hz t ht.1 ((hsign _).1 (((hsign _).2 hn).trans (hanti z ht.2)))),
        div_le_iff₀ (Real.sqrt_pos.2 (hσ0 _).1)]
      nlinarith [Real.sqrt_le_one.2 (hσ0 (Φ t z).re).2.1]
    have hsum : AntitoneOn (fun t => E t + t) (Icc 0 2) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 2)
        (fun t _ => ((hE z t).add (hasDerivAt_id t)).continuousAt.continuousWithinAt)
        (fun t _ => ((hE z t).add (hasDerivAt_id t)).hasDerivWithinAt) fun t ht => ?_
      linarith [hE1 t (interior_subset ht)]
    have h := hsum (left_mem_Icc.2 zero_le_two) (right_mem_Icc.2 zero_le_two) zero_le_two
    have hE0 : E 0 ≤ 1 := by
      simp only [E, hΦ0]
      rw [div_le_one (Real.sqrt_pos.2 (hσ0 _).1),
        Real.le_sqrt hz.2 (hσ0 _).1.le]
      have hn := mem_closedBall_zero_iff.1 hz.1
      have h2 : normSq z ≤ 1 := by
        rw [normSq_eq_norm_sq]
        exact pow_le_one₀ (norm_nonneg z) hn
      rw [normSq_apply] at h2
      nlinarith [(hσ0 z.re).2.2]
    have h2 : 0 ≤ E 2 := (hsign _).2 hn
    simp only at h
    linarith
  -- the motion
  have hsmooth : ∀ k : ℝ, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × ℂ => Φ (k * q.1) q.2 := fun k => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (hΦ.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)).contMDiff
  let T : LinkMotion 𝓘(ℝ, ℂ) ℂ :=
    { toFun := fun τ z => Φ (2 * τ) z
      invFun := fun τ z => Φ (-2 * τ) z
      contMDiff_toFun := hsmooth 2
      contMDiff_invFun := hsmooth (-2)
      left_inv := fun τ z => by
        rw [← hΦadd, show -2 * τ + 2 * τ = 0 by ring, hΦ0]
      right_inv := fun τ z => by
        rw [← hΦadd, show 2 * τ + -2 * τ = 0 by ring, hΦ0]
      zero := fun z => by simp [hΦ0]
      boundary := fun τ z hz => absurd hz (𝓘(ℝ, ℂ).isInteriorPoint_iff_not_isBoundaryPoint z |>.1
        BoundarylessManifold.isInteriorPoint) }
  refine ⟨T, tsupport χ₀, hχ₀c.isCompact, hχ₀N.trans inter_subset_left, fun τ z hz => hfix _ z hz,
    subset_antisymm ?_ (fun z hz => ?_), fun z hz => ?_, fun z hz => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hCinv _ z hz
  · exact ⟨T.invFun 1 z, hCinv _ z hz, T.right_inv 1 z⟩
  · show (Φ (2 * 1) z).im < 0
    rw [mul_one]
    exact hdown z hz
  · show (Φ (2 * 1) z).im < 0
    rw [mul_one, ← not_le, ← hsign]
    have h : (Φ 2 z).im / √(σ (Φ 2 z).re) ≤ z.im / √(σ z.re) := by
      simpa [hΦ0] using hanti z zero_le_two
    exact fun h' => hz.not_ge ((hsign z).1 (h'.trans h))

end Canon.PlaneCurves

end
