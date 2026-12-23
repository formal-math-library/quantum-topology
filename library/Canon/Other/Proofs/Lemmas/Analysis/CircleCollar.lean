import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph
import Canon.Other.Proofs.Lemmas.TQFT.Surface.StraightenEnds
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Germs along the unit circle that fix it

A map of the plane near the unit circle that fixes the circle pointwise and has positive Jacobian
on it agrees near the circle with a diffeomorphism of the plane that is the identity away from a
thin annulus about the circle.

## Main results

* `Canon.bijective_of_eq_id_outside`: a local diffeomorphism of the plane that is the identity
  outside a disc is bijective;
* `Canon.exists_diffeomorph_eqOn_of_fix_circle`: the extension of a germ along the circle.
-/

noncomputable section

open Set Filter Function Metric Complex
open scoped Topology ContDiff Manifold

namespace Canon

/-- The determinant of a real linear map of the plane through the images of `1` and `i`. -/
theorem det_clm_complex (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L I).im - (L I).re * (L 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.basisOneI]

/-- A linear map that fixes a non-zero vector has determinant an affine function along the
segment to the identity. -/
theorem det_segment_id {L : ℂ →L[ℝ] ℂ} {v : ℂ} (hv : v ≠ 0) (hL : L v = v) (t : ℝ) :
    (t • L + (1 - t) • ContinuousLinearMap.id ℝ ℂ).det = t * L.det + (1 - t) := by
  have h0 : (L - ContinuousLinearMap.id ℝ ℂ).det = 0 := by
    rw [ContinuousLinearMap.det]
    refine LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun h => hv ?_
    exact (LinearMap.ker_eq_bot'.1 h) v (by simp [hL])
  rw [det_clm_complex] at h0
  simp only [det_clm_complex]
  simp at h0 ⊢
  linear_combination (t * (t - 1)) * h0

/-- A local diffeomorphism of the plane which is the identity outside a disc is bijective. -/
theorem bijective_of_eq_id_outside {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ z, Injective (fderiv ℝ f z)) {R : ℝ} (hR : ∀ z, R < ‖z‖ → f z = z) : Bijective f := by
  have hc := hf.continuous
  have hsurj : ∀ z, LinearMap.range (fderiv ℝ f z).toLinearMap = ⊤ := fun z =>
    LinearMap.range_eq_top.2 (LinearMap.surjective_of_injective (hd z))
  have hnhds : ∀ z, map f (𝓝 z) = 𝓝 (f z) := fun z =>
    ((hf.contDiffAt (x := z)).hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj (hsurj z)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hc.continuousOn
  set M := max B R
  have hfar : ∀ {y}, M < ‖y‖ → ∀ {z}, f z = y → z = y := fun {y} hy {z} hz => by
    rcases le_or_gt ‖z‖ R with h | h
    · exact absurd (hz ▸ hB z (mem_closedBall_zero_iff.2 h))
        (not_le.2 ((le_max_left B R).trans_lt hy))
    · rwa [hR z h] at hz
  have hfarpt : ∀ y, M < ‖y‖ → f y = y := fun y hy => hR y ((le_max_right B R).trans_lt hy)
  have hbdd : ∀ {z y : ℂ} {r : ℝ}, f z = y → ‖y‖ ≤ r → ‖z‖ ≤ max R r := fun {z y r} hz hy => by
    rcases le_or_gt ‖z‖ R with h | h
    · exact h.trans (le_max_left _ _)
    · rw [hR z h] at hz
      exact (hz ▸ hy).trans (le_max_right _ _)
  obtain ⟨y₀, hy₀⟩ : ∃ y : ℂ, M < ‖y‖ := by
    refine ⟨((|M| + 1 : ℝ) : ℂ), ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [le_abs_self M]
  have hsurj' : Surjective f := by
    have hopen : IsOpen (range f) := isOpen_iff_mem_nhds.2 fun y ⟨z, hz⟩ => by
      rw [← hz, ← hnhds z]; exact range_mem_map
    have hcl : IsClosed (range f) := by
      refine IsSeqClosed.isClosed fun u y hu hy => ?_
      choose z hz using hu
      obtain ⟨r, hr⟩ := (isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto u hy))
      obtain ⟨a, -, φ, hφ, ha⟩ := (isCompact_closedBall (0 : ℂ) (max R r)).tendsto_subseq
        (x := z) fun n => mem_closedBall_zero_iff.2 (hbdd (hz n) (hr _ ⟨n, rfl⟩))
      refine ⟨a, tendsto_nhds_unique ((hc.tendsto a).comp ha) ?_⟩
      refine (hy.comp hφ.tendsto_atTop).congr fun n => ?_
      simp [Function.comp, hz]
    exact range_eq_univ.1 (IsClopen.eq_univ ⟨hcl, hopen⟩ ⟨f 0, 0, rfl⟩)
  refine ⟨?_, hsurj'⟩
  set D := {y : ℂ | ∃ a b, a ≠ b ∧ f a = y ∧ f b = y}
  have hDopen : IsOpen D := isOpen_iff_mem_nhds.2 fun y ⟨a, b, hab, ha, hb⟩ => by
    obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hab
    have h1 : f '' U ∈ 𝓝 y := by rw [← ha, ← hnhds a]; exact image_mem_map (hU.mem_nhds haU)
    have h2 : f '' V ∈ 𝓝 y := by rw [← hb, ← hnhds b]; exact image_mem_map (hV.mem_nhds hbV)
    filter_upwards [h1, h2] with w ⟨a', ha', hfa⟩ ⟨b', hb', hfb⟩
    exact ⟨a', b', fun h => disjoint_left.1 hUV ha' (h ▸ hb'), hfa, hfb⟩
  have hDcl : IsClosed D := by
    refine IsSeqClosed.isClosed fun u y hu hy => ?_
    choose a b hab ha hb using hu
    obtain ⟨r, hr⟩ := (isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto u hy))
    set K := closedBall (0 : ℂ) (max R r)
    obtain ⟨p, -, φ, hφ, hp⟩ := ((isCompact_closedBall (0 : ℂ) (max R r)).prod
      (isCompact_closedBall (0 : ℂ) (max R r))).tendsto_subseq (x := fun n => (a n, b n))
      fun n => ⟨mem_closedBall_zero_iff.2 (hbdd (ha n) (hr _ ⟨n, rfl⟩)),
        mem_closedBall_zero_iff.2 (hbdd (hb n) (hr _ ⟨n, rfl⟩))⟩
    have hlim : ∀ {w : ℕ → ℂ} {q}, (∀ n, f (w n) = u n) → Tendsto (w ∘ φ) atTop (𝓝 q) → f q = y :=
      fun {w q} hw hq => tendsto_nhds_unique ((hc.tendsto q).comp hq)
        ((hy.comp hφ.tendsto_atTop).congr fun n => by simp [Function.comp, hw])
    refine ⟨p.1, p.2, fun hpq => ?_, hlim ha ((continuous_fst.tendsto p).comp hp),
      hlim hb ((continuous_snd.tendsto p).comp hp)⟩
    obtain ⟨U, hU, hinj⟩ : ∃ U ∈ 𝓝 p.1, InjOn f U := by
      have hs := (hf.contDiffAt (x := p.1)).hasStrictFDerivAt (n := ∞) (by simp)
      let e := (LinearEquiv.ofBijective (fderiv ℝ f p.1).toLinearMap
        ⟨hd p.1, LinearMap.range_eq_top.1 (hsurj p.1)⟩).toContinuousLinearEquiv
      have hs' : HasStrictFDerivAt f (e : ℂ →L[ℝ] ℂ) p.1 :=
        hs.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
      exact ⟨{x | hs'.localInverse f e p.1 (f x) = x}, hs'.eventually_left_inverse,
        fun x hx x' hx' h => by rw [← hx, ← hx', h]⟩
    have h1 : ∀ᶠ n in atTop, (a (φ n), b (φ n)) ∈ U ×ˢ U := hp.eventually_mem (by
      rw [nhds_prod_eq]
      exact prod_mem_prod hU (hpq ▸ hU))
    obtain ⟨n, hn⟩ := h1.exists
    exact hab _ (hinj hn.1 hn.2 (by rw [ha, hb]))
  intro a b hab
  by_contra hne
  have hy₀D : y₀ ∈ D := (IsClopen.eq_univ ⟨hDcl, hDopen⟩ ⟨f a, a, b, hne, rfl, hab.symm⟩) ▸
    mem_univ y₀
  obtain ⟨p, q, hpq, hp, hq⟩ := hy₀D
  exact hpq ((hfar hy₀ hp).trans (hfar hy₀ hq).symm)

/-- A radial projection to the unit circle stays inside thin annuli. -/
theorem abs_norm_segment_sub_le {w : ℂ} (hw : w ≠ 0) {u : ℂ}
    (hu : u ∈ segment ℝ ((‖w‖⁻¹ : ℝ) • w) w) : |‖u‖ - 1| ≤ |‖w‖ - 1| := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hu
  rw [smul_smul, ← add_smul, norm_smul,
    Real.norm_of_nonneg (add_nonneg (mul_nonneg ha (inv_nonneg.2 (norm_nonneg w))) hb),
    add_mul, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw), mul_one,
    show a + b * ‖w‖ - 1 = b * (‖w‖ - 1) by linear_combination hab, abs_mul, abs_of_nonneg hb]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

/-- A map fixing the unit circle pointwise fixes the tangent vectors of the circle. -/
theorem fderiv_apply_mul_I_of_fix {g : ℂ → ℂ} {z : ℂ} (hz : ‖z‖ = 1) (hd : DifferentiableAt ℝ g z)
    (hfix : ∀ w : ℂ, ‖w‖ = 1 → g w = w) : fderiv ℝ g z (z * I) = z * I := by
  have hc : HasDerivAt (fun t : ℝ => z * exp (t * I)) (z * I) 0 := by
    simpa using (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I).cexp).const_mul z
  have h0 : z * exp ((0 : ℝ) * I) = z := by simp
  have h1 : HasDerivAt (fun t : ℝ => g (z * exp (t * I))) (fderiv ℝ g z (z * I)) 0 := by
    have := (h0.symm ▸ hd.hasFDerivAt : HasFDerivAt g (fderiv ℝ g z) (z * exp ((0 : ℝ) * I)))
    exact this.comp_hasDerivAt (0 : ℝ) hc
  exact h1.unique (hc.congr_of_eventuallyEq (.of_forall fun t =>
    hfix _ (by rw [norm_mul, hz, one_mul, norm_exp_ofReal_mul_I])))

/-- A map near the unit circle which fixes it pointwise and has positive Jacobian on it agrees
near the circle with a diffeomorphism of the plane of positive Jacobian that is the identity off
the annulus `1 / 2 < ‖z‖ < 3 / 2`. -/
theorem exists_diffeomorph_eqOn_of_fix_circle {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : sphere (0 : ℂ) 1 ⊆ U) (hg : ContDiffOn ℝ ∞ g U)
    (hfix : ∀ z : ℂ, ‖z‖ = 1 → g z = z) (hpos : ∀ z : ℂ, ‖z‖ = 1 → 0 < (fderiv ℝ g z).det) :
    ∃ (G : ℂ ≃ₘ[ℝ] ℂ) (η : ℝ), 0 < η ∧ (∀ z, |‖z‖ - 1| < η → G z = g z) ∧
      (∀ z, 1 / 2 ≤ |‖z‖ - 1| → G z = z) ∧ ∀ z, 0 < (fderiv ℝ G z).det := by
  have hdiff : ∀ {w}, w ∈ U → DifferentiableAt ℝ g w := fun hw =>
    (hg.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  have hDc : ContinuousOn (fderiv ℝ g) U := hg.continuousOn_fderiv_of_isOpen hU (by simp)
  set S := sphere (0 : ℂ) 1
  have hS : IsCompact S := isCompact_sphere _ _
  -- perturbations of the segment to the identity are nonsingular near the circle
  let Θ : ℂ × (ℝ × (ℂ →L[ℝ] ℂ)) → ℝ := fun q =>
    (q.2.1 • fderiv ℝ g q.1 + (1 - q.2.1) • ContinuousLinearMap.id ℝ ℂ + q.2.2).det
  have hΘc : ∀ q : ℂ × (ℝ × (ℂ →L[ℝ] ℂ)), q.1 ∈ U → ContinuousAt Θ q := fun q hq => by
    refine ContinuousLinearMap.continuous_det.continuousAt.comp ?_
    have h1 : ContinuousAt (fun q : ℂ × (ℝ × (ℂ →L[ℝ] ℂ)) => fderiv ℝ g q.1) q :=
      (hDc.continuousAt (hU.mem_nhds hq)).comp continuousAt_fst
    fun_prop
  have hΘ0 : ∀ z ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, 0 < Θ (z, t, 0) := fun z hz t ht => by
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    show 0 < (t • fderiv ℝ g z + (1 - t) • ContinuousLinearMap.id ℝ ℂ + 0).det
    rw [add_zero, det_segment_id (mul_ne_zero (norm_ne_zero_iff.1 (by rw [hz1]; exact one_ne_zero))
      I_ne_zero) (fderiv_apply_mul_I_of_fix hz1 (hdiff (hsub hz)) hfix)]
    rcases ht.1.lt_or_eq with h | h
    · have := mul_pos h (hpos z hz1)
      linarith [ht.2]
    · simp [← h]
  have hK : IsCompact (S ×ˢ (Icc (0 : ℝ) 1 ×ˢ ({0} : Set (ℂ →L[ℝ] ℂ)))) :=
    hS.prod (isCompact_Icc.prod isCompact_singleton)
  set O := interior {q | q.1 ∈ U ∧ 0 < Θ q}
  have hKO : S ×ˢ (Icc (0 : ℝ) 1 ×ˢ ({0} : Set (ℂ →L[ℝ] ℂ))) ⊆ O := by
    rintro ⟨z, t, p⟩ ⟨hz, ht, hp⟩
    rw [mem_singleton_iff] at hp
    subst hp
    refine mem_interior_iff_mem_nhds.2 (inter_mem ?_ ?_)
    · exact continuous_fst.continuousAt.preimage_mem_nhds (hU.mem_nhds (hsub hz))
    · exact (hΘc _ (hsub hz)).preimage_mem_nhds (Ioi_mem_nhds (hΘ0 z hz t ht))
  obtain ⟨δ₀, hδ₀, hδO⟩ := hK.exists_thickening_subset_open isOpen_interior hKO
  set δ₁ := min δ₀ (1 / 2)
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ (by norm_num)
  have hproj : ∀ {w : ℂ}, w ≠ 0 → ‖w - (‖w‖⁻¹ : ℝ) • w‖ = |‖w‖ - 1| := fun {w} hw => by
    rw [show w - (‖w‖⁻¹ : ℝ) • w = (1 - ‖w‖⁻¹ : ℝ) • w by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, ← abs_norm w, ← abs_mul, abs_norm, sub_mul, one_mul,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  have hne : ∀ {w : ℂ}, |‖w‖ - 1| < 1 → w ≠ 0 := fun {w} h h0 => by
    simp [h0] at h
  have hin : ∀ (w : ℂ) (t : ℝ) (p : ℂ →L[ℝ] ℂ), |‖w‖ - 1| < δ₁ → t ∈ Icc (0 : ℝ) 1 → ‖p‖ < δ₁ →
      w ∈ U ∧ 0 < Θ (w, t, p) := fun w t p hw ht hp => by
    have hw0 : w ≠ 0 := hne (hw.trans ((min_le_right _ _).trans_lt (by norm_num)))
    suffices h : (w, t, p) ∈ thickening δ₀ _ from interior_subset (s := {q | q.1 ∈ U ∧ 0 < Θ q})
      (hδO h)
    refine mem_thickening_iff.2 ⟨((‖w‖⁻¹ : ℝ) • w, t, 0), ⟨?_, ht, rfl⟩, ?_⟩
    · simp [S, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
    · rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_eq_norm, dist_eq_norm, sub_zero, hproj hw0]
      exact max_lt (hw.trans_le (min_le_left _ _))
        (max_lt hδ₀ (hp.trans_le (min_le_left _ _)))
  -- the distance moved is linear in the distance to the circle
  set A := {w : ℂ | |‖w‖ - 1| ≤ δ₁ / 2}
  have hA : IsCompact A := Metric.isCompact_of_isClosed_isBounded
    (isClosed_le ((continuous_norm.sub continuous_const).abs) continuous_const)
    ((isBounded_closedBall (x := (0 : ℂ)) (r := 1 + δ₁)).subset fun w (hw : |‖w‖ - 1| ≤ δ₁ / 2) =>
      mem_closedBall_zero_iff.2 (by linarith [le_abs_self (‖w‖ - 1)]))
  have hAU : A ⊆ U := fun w (hw : |‖w‖ - 1| ≤ δ₁ / 2) =>
    (hin w 0 0 (by linarith) ⟨le_rfl, zero_le_one⟩ (by simpa using hδ₁)).1
  obtain ⟨C, hC⟩ := hA.exists_bound_of_continuousOn
    ((hDc.sub (continuousOn_const (c := ContinuousLinearMap.id ℝ ℂ))).mono hAU)
  set C' := |C| + 1
  have hC' : 0 < C' := by positivity
  have hmove : ∀ w ∈ A, ‖g w - w‖ ≤ C' * |‖w‖ - 1| := fun w (hw : |‖w‖ - 1| ≤ δ₁ / 2) => by
    have hw0 : w ≠ 0 := hne (hw.trans_lt (by linarith [min_le_right δ₀ (1 / 2)]))
    set z := (‖w‖⁻¹ : ℝ) • w
    have hz : ‖z‖ = 1 := by simp [z, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
    have hseg : segment ℝ z w ⊆ A := fun u hu => (abs_norm_segment_sub_le hw0 hu).trans hw
    have := (convex_segment z w).norm_image_sub_le_of_norm_fderiv_le (f := fun v => g v - v)
      (C := C') (fun u hu => (hdiff (hAU (hseg hu))).sub differentiableAt_id)
      (fun u hu => by
        change ‖fderiv ℝ (g - id) u‖ ≤ C'
        rw [((hdiff (hAU (hseg hu))).hasFDerivAt.sub (hasFDerivAt_id u)).fderiv]
        exact (hC u (hseg hu)).trans (by linarith [le_abs_self C]))
      (left_mem_segment ℝ z w) (right_mem_segment ℝ z w)
    rw [hfix z hz, sub_self, sub_zero, hproj hw0] at this
    exact this
  -- blend the germ in with a slow cutoff
  obtain ⟨β, hβs, hβ01, hβδ, hβ1, hβd⟩ :=
    exists_slow_cutoff (ε := δ₁ / (2 * C')) (δ := δ₁ / 4) (by positivity) (by positivity)
  set q : ℂ → ℝ := fun w => |‖w‖ - 1| with hqdef
  have hq : Continuous q := (continuous_norm.sub continuous_const).abs
  set b : ℂ → ℝ := fun w => β (q w)
  have hbS : ∀ {w}, q w = 0 → b =ᶠ[𝓝 w] fun _ => 1 := fun {w} hw =>
    (hq.tendsto' w 0 hw).eventually hβ1
  have hb0 : ∀ {w}, δ₁ / 4 < q w → b =ᶠ[𝓝 w] fun _ => 0 := fun {w} hw => by
    filter_upwards [(isOpen_lt continuous_const hq).mem_nhds hw] with v hv
    exact hβδ _ (le_of_lt hv)
  have hqd : ∀ {w}, w ≠ 0 → q w ≠ 0 → ContDiffAt ℝ ∞ q w := fun {w} hw hqw =>
    (contDiffAt_abs (abs_ne_zero.1 hqw)).comp w ((contDiffAt_norm ℝ hw).sub contDiffAt_const)
  have hbs : ContDiff ℝ ∞ b := contDiff_iff_contDiffAt.2 fun w => by
    by_cases h0 : q w = 0
    · exact contDiffAt_const.congr_of_eventuallyEq (hbS h0)
    by_cases hw : w = 0
    · refine contDiffAt_const.congr_of_eventuallyEq (hb0 ?_)
      simp [hw, hqdef]
      linarith [min_le_right δ₀ (1 / 2)]
    exact (hβs _ (abs_nonneg _)).comp w (hqd hw h0)
  have hbd : ∀ w, q w ≤ δ₁ / 2 → ‖fderiv ℝ b w‖ * q w ≤ δ₁ / (2 * C') := fun w hw => by
    by_cases h0 : q w = 0
    · rw [h0, mul_zero]; positivity
    have hw0 : w ≠ 0 := hne (hw.trans_lt (by linarith [min_le_right δ₀ (1 / 2)]))
    have h1 := ((hβs _ (abs_nonneg _)).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt w
      ((hqd hw0 h0).differentiableAt (by simp)).hasFDerivAt
    rw [show fderiv ℝ b w = _ from h1.fderiv, norm_smul, mul_comm, ← mul_assoc, Real.norm_eq_abs]
    have hL : ‖fderiv ℝ q w‖ ≤ 1 := by
      refine (norm_fderiv_le_of_lipschitz ℝ (C := 1) (LipschitzWith.of_dist_le_mul fun x y => ?_))
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by simpa using abs_norm_sub_norm_le x y)
    refine (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hL).trans ?_
    exact (hβd _ (abs_nonneg _)).2
  set f : ℂ → ℂ := fun w => w + b w • (g w - w)
  have hfid : ∀ {w}, δ₁ / 4 < q w → f =ᶠ[𝓝 w] id := fun {w} hw =>
    (hb0 hw).mono fun v hv => by simp [f, hv]
  have hfg : ∀ {w}, q w ≤ δ₁ / 2 → w ∈ U := fun {w} hw => hAU hw
  have hfs : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun w => by
    rcases lt_or_ge (δ₁ / 4) (q w) with h | h
    · exact contDiffAt_id.congr_of_eventuallyEq (hfid h)
    · exact contDiffAt_id.add (hbs.contDiffAt.smul
        ((hg.contDiffAt (hU.mem_nhds (hfg (h.trans (by linarith))))).sub contDiffAt_id))
  have hdet : ∀ w, 0 < (fderiv ℝ f w).det := fun w => by
    rcases lt_or_ge (δ₁ / 4) (q w) with h | h
    · rw [(hfid h).fderiv_eq, fderiv_id, ContinuousLinearMap.det]
      simp
    have hwA : q w ≤ δ₁ / 2 := h.trans (by linarith)
    have hd := ((hasFDerivAt_id (𝕜 := ℝ) w).add ((hbs.differentiable (by simp) w).hasFDerivAt.smul
      ((hdiff (hfg hwA)).hasFDerivAt.sub (hasFDerivAt_id w))))
    rw [show fderiv ℝ f w = _ from hd.fderiv]
    set P := (fderiv ℝ b w).smulRight (g w - w)
    have hP : ‖P‖ < δ₁ := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      calc ‖fderiv ℝ b w‖ * ‖g w - w‖ ≤ ‖fderiv ℝ b w‖ * (C' * q w) :=
            mul_le_mul_of_nonneg_left (hmove w hwA) (norm_nonneg _)
        _ = C' * (‖fderiv ℝ b w‖ * q w) := by ring
        _ ≤ C' * (δ₁ / (2 * C')) := mul_le_mul_of_nonneg_left (hbd w hwA) hC'.le
        _ < δ₁ := by field_simp; linarith
    have := (hin w (b w) P (lt_of_le_of_lt h (by linarith)) (hβ01 _) hP).2
    convert this using 2
    ext v
    · simp [P]
      ring
  have hinj : ∀ w, Injective (fderiv ℝ f w) := fun w =>
    LinearMap.ker_eq_bot.1 (by_contra fun h =>
      (hdet w).ne'
        (by rw [ContinuousLinearMap.det]; exact LinearMap.det_eq_zero_iff_ker_ne_bot.2 h))
  obtain ⟨G, hG⟩ := exists_diffeomorph_of_bijective hfs
    (bijective_of_eq_id_outside hfs hinj (R := 2) fun w hw => by
      refine (hfid ?_).self_of_nhds
      show δ₁ / 4 < |‖w‖ - 1|
      rw [abs_of_pos (by linarith)]
      linarith [min_le_right δ₀ (1 / 2)]) hinj
  obtain ⟨η, hη, hη1⟩ := Metric.eventually_nhds_iff.1 hβ1
  refine ⟨G, η, hη, fun z hz => ?_, fun z hz => ?_, fun z => hG ▸ hdet z⟩
  · rw [hG]
    show z + b z • (g z - z) = g z
    rw [show b z = 1 from hη1 (by rwa [Real.dist_eq, sub_zero, abs_abs])]
    simp
  · rw [hG]
    refine (hfid ?_).self_of_nhds
    exact lt_of_lt_of_le (by linarith [min_le_right δ₀ (1 / 2)]) hz

end Canon

end
