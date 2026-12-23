import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneArcs
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.Basic

/-!
# Straightening a planar arc in the half space

Motions and shears of the vertical plane of symmetry are extended to space with compact support.
So an arc of that plane in the upper half space, with its ends on the boundary, is carried onto
the semicircle on its ends by a diffeomorphism of space with compact support that keeps the half
space and fixes its boundary pointwise, and also keeps the plane.

## Main results

* `Canon.PlaneCurves.exists_diffeomorph_tapered`
* `Canon.PlaneCurves.exists_diffeomorph_spatialFoot`
* `Canon.PlaneCurves.exists_diffeomorph_semicircle`
-/

noncomputable section

open Complex Set Filter Function
open Canon.Skein.PlanePicture (spacePoint shadow lift shadow_spacePoint lift_spacePoint
  lift_of_apply_eq continuous_shadow liftIsotopy)
open scoped Topology ContDiff Manifold

namespace Canon.PlaneCurves

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

lemma contDiff_spacePoint : ContDiff ℝ ∞ spacePoint := contDiff_euclidean.2 fun k => by
  fin_cases k <;> simp [spacePoint]
  exacts [reCLM.contDiff, contDiff_const, imCLM.contDiff]

lemma spacePoint_shadow {p : V} (hp : p 1 = 0) : spacePoint (shadow p) = p := by
  ext k
  fin_cases k <;> simp [spacePoint, shadow, hp]

/-- A motion of the vertical plane as a diffeomorphism of space that tapers off with the distance
from the plane. -/
theorem exists_diffeomorph_tapered (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) {K : Set ℂ}
    (hfix : ∀ τ, ∀ x ∉ K, T.toFun τ x = x) :
    ∃ Φ : V ≃ₘ[ℝ] V, (∀ w, Φ (spacePoint w) = spacePoint (T.toFun 1 w)) ∧
      (∀ p, Φ p 1 = p 1) ∧ ∀ p : V, shadow p ∉ K ∨ 2 ≤ |p 1| → Φ p = p := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hs : ContDiff ℝ ∞ fun p : V => (χ (p 1), p) :=
    (χ.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).prodMk contDiff_id
  let A := liftIsotopy T
  have h1 : ∀ (s : ℝ) (p : V), A.toFun s p 1 = p 1 ∧ A.invFun s p 1 = p 1 := fun s p => by
    simp [A, liftIsotopy, Skein.PlanePicture.lift]
  let Φ : V ≃ₘ[ℝ] V :=
    { toFun := fun p => A.toFun (χ (p 1)) p
      invFun := fun p => A.invFun (χ (p 1)) p
      left_inv := fun p => by
        show A.invFun (χ (A.toFun (χ (p 1)) p 1)) (A.toFun (χ (p 1)) p) = p
        rw [(h1 _ p).1, A.left_inv]
      right_inv := fun p => by
        show A.toFun (χ (A.invFun (χ (p 1)) p 1)) (A.invFun (χ (p 1)) p) = p
        rw [(h1 _ p).2, A.right_inv]
      contMDiff_toFun := (A.smooth.comp hs).contMDiff
      contMDiff_invFun := (A.smooth_inv.comp hs).contMDiff }
  refine ⟨Φ, fun w => ?_, fun p => (h1 _ p).1, fun p hp => ?_⟩
  · show lift (T.toFun (χ (spacePoint w 1))) (spacePoint w) = _
    rw [lift_spacePoint, χ.one_of_mem_closedBall (by simp [spacePoint, χ])]
  · show lift (T.toFun (χ (p 1))) p = p
    refine lift_of_apply_eq ?_
    rcases hp with hp | hp
    · exact hfix _ _ hp
    · rw [χ.zero_of_le_dist (by simpa [Real.dist_eq] using hp), T.zero]

/-- A shear along the first coordinate, supported as near a foot of an arc of the vertical plane as
desired, that fixes the horizontal plane and makes the arc follow near its foot the circle about
the origin through it. -/
theorem exists_diffeomorph_spatialFoot {u : ℝ → ℂ} (hu : IsHalfPlaneArc u) {t₀ : ℝ}
    (ht₀ : t₀ = 0 ∨ t₀ = 1) {d : ℝ} (hd : (u t₀).re = d) (hd0 : d ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : V ≃ₘ[ℝ] V, (∀ p, Φ p 1 = p 1 ∧ Φ p 2 = p 2) ∧
      (∀ p : V, p 2 = 0 ∨ ε ≤ |p 0 - d| ∨ ε ≤ |p 1| ∨ ε ≤ |p 2| → Φ p = p) ∧
      ∀ᶠ t in 𝓝 t₀, ‖shadow (Φ (spacePoint (u t)))‖ = |d| := by
  obtain ⟨U, hU, hsub, hus⟩ := hu.smooth
  have htI : t₀ ∈ Icc (0 : ℝ) 1 := by rcases ht₀ with rfl | rfl <;> simp
  have him : (u t₀).im = 0 := by
    rcases ht₀ with rfl | rfl
    exacts [hu.im_zero, hu.im_one]
  have htr : (deriv u t₀).im ≠ 0 := by
    rcases ht₀ with rfl | rfl
    exacts [hu.transverse_zero, hu.transverse_one]
  obtain ⟨g, W, hW, hW0, hg, hg0, hev⟩ := exists_graph_of_transverse hU (hsub htI) hus him htr
  set g' : ℝ → ℝ := fun y => d * √(1 - (y / d) ^ 2)
  set W' := W ∩ {y | 0 < 1 - (y / d) ^ 2}
  have hW' : IsOpen W' := hW.inter (isOpen_lt continuous_const (by fun_prop))
  have h0W' : (0 : ℝ) ∈ W' := ⟨hW0, by simp⟩
  have hg' : ContDiffOn ℝ ∞ g' W' := fun y hy =>
    (contDiffAt_const.mul ((contDiffAt_const.sub ((contDiffAt_id.div_const d).pow 2)).sqrt
      hy.2.ne')).contDiffWithinAt
  set δ : ℝ → ℝ := fun y => g' y - g y
  have hδ : ContDiffOn ℝ ∞ δ W' := hg'.sub (hg.mono inter_subset_left)
  have hδ0 : δ 0 = 0 := by simp [δ, g', hg0, hd]
  let χ : ContDiffBump d := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let ξ : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  obtain ⟨C, hC⟩ := (χ.hasCompactSupport.deriv).exists_bound_of_continuous
    ((χ.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC d)
  obtain ⟨r, hr, hrε, hrW, hsmall⟩ : ∃ r > 0, 2 * r ≤ ε ∧
      Metric.closedBall (0 : ℝ) (2 * r) ⊆ W' ∧
      ∀ y ∈ Metric.closedBall (0 : ℝ) (2 * r), C * |δ y| ≤ 1 / 2 := by
    have hc : ContinuousAt δ 0 := hδ.continuousOn.continuousAt (hW'.mem_nhds h0W')
    have hev' : ∀ᶠ y in 𝓝 (0 : ℝ), y ∈ W' ∧ C * |δ y| ≤ 1 / 2 :=
      Filter.Eventually.and (hW'.mem_nhds h0W')
        ((continuousAt_const.mul hc.abs).eventually (ge_mem_nhds (by simp [hδ0])))
    obtain ⟨r, hr, hball⟩ := (Metric.nhds_basis_closedBall.eventually_iff).1 hev'
    refine ⟨min r ε / 2, by positivity, ?_, fun y hy => (hball ?_).1, fun y hy => (hball ?_).2⟩
    · rw [mul_div_cancel₀ _ two_ne_zero]
      exact min_le_right _ _
    all_goals
      rw [mul_div_cancel₀ _ two_ne_zero] at hy
      exact Metric.closedBall_subset_closedBall (min_le_left _ _) hy
  let η : ContDiffBump (0 : ℝ) := ⟨r, 2 * r, hr, by linarith⟩
  set D : ℝ → ℝ := fun y => η y • δ y
  have hD : ContDiff ℝ ∞ D :=
    contDiff_bump_smul η.contDiff hW' hδ (by rw [η.tsupport_eq]; exact hrW)
  have hD0 : D 0 = 0 := by simp [D, hδ0]
  have hDε : ∀ y, ε ≤ |y| → D y = 0 := fun y hy => by
    simp only [D, η.zero_of_le_dist (show 2 * r ≤ dist y 0 by
      rw [Real.dist_eq, sub_zero]; linarith), zero_smul]
  have hDC : ∀ y, C * |D y| ≤ 1 / 2 := fun y => by
    by_cases hy : y ∈ Metric.closedBall (0 : ℝ) (2 * r)
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ hC0) (hsmall y hy)
      rw [show |D y| = |η y| * |δ y| from abs_mul _ _, abs_of_nonneg η.nonneg]
      exact mul_le_of_le_one_left (abs_nonneg _) η.le_one
    · have : D y = 0 := by
        simp only [D, η.zero_of_le_dist (le_of_lt (not_le.1 hy)), zero_smul]
      simp [this]
  set v : (ℝ × ℝ) × ℝ → ℝ := fun q => D q.1.2 * ξ q.1.1 * χ q.2
  have hv : ContDiff ℝ ∞ v :=
    ((hD.comp (contDiff_snd.comp contDiff_fst)).mul
      (ξ.contDiff.comp (contDiff_fst.comp contDiff_fst))).mul (χ.contDiff.comp contDiff_snd)
  obtain ⟨F, hF⟩ := exists_diffeomorph_fibre hv fun q w => by
    have hslice : HasDerivAt (fun x => v (q.1, x)) (D q.1.2 * ξ q.1.1 * deriv χ q.2) q.2 :=
      (((χ.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) q.2).hasDerivAt.const_mul
        (D q.1.2 * ξ q.1.1) :)
    have hfd : HasFDerivAt v (fderiv ℝ v q) (q.1, q.2) :=
      (hv.differentiable (by simp) q).hasFDerivAt
    have h1 : HasDerivAt (fun x => v (q.1, x)) (fderiv ℝ v q (0, 1)) q.2 :=
      hfd.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
    rw [show ((0, w) : (ℝ × ℝ) × ℝ) = w • (0, 1) by simp, map_smul, h1.unique hslice]
    simp only [smul_eq_mul, norm_mul, Real.norm_eq_abs]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg ξ.nonneg]
    calc |D q.1.2| * ξ q.1.1 * |deriv χ q.2| ≤ |D q.1.2| * 1 * C := by
          gcongr
          · exact ξ.le_one
          · simpa using hC q.2
      _ ≤ 1 / 2 := by rw [mul_one, mul_comm]; exact hDC _
  let e : V ≃L[ℝ] (ℝ × ℝ) × ℝ := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => ((p 1, p 2), p 0)
      map_add' := fun p q => by simp
      map_smul' := fun a p => by simp
      invFun := fun q => !₂[q.2, q.1.1, q.1.2]
      left_inv := fun p => by ext k; fin_cases k <;> simp
      right_inv := fun q => by simp }
  let Φ : V ≃ₘ[ℝ] V := (e.toDiffeomorph.trans F).trans e.symm.toDiffeomorph
  have hΦ : ∀ p : V, Φ p = !₂[p 0 + D (p 2) * ξ (p 1) * χ (p 0), p 1, p 2] := fun p => by
    show e.symm (F (e p)) = _
    rw [hF]
    rfl
  refine ⟨Φ, fun p => ?_, fun p hp => ?_, ?_⟩
  · simp [hΦ]
  · have : D (p 2) * ξ (p 1) * χ (p 0) = 0 := by
      rcases hp with hp | hp | hp | hp
      · simp [hp, hD0]
      · simp [χ.zero_of_le_dist (show ε ≤ dist (p 0) d by rwa [Real.dist_eq])]
      · simp [ξ.zero_of_le_dist (show ε ≤ dist (p 1) 0 by rwa [Real.dist_eq, sub_zero])]
      · simp [hDε _ hp]
    rw [hΦ, this, add_zero]
    ext k
    fin_cases k <;> simp
  · have him0 : Tendsto (fun t => (u t).im) (𝓝 t₀) (𝓝 0) := by
      have := (continuous_im.continuousAt.comp (hu.contDiffAt htI).continuousAt).tendsto
      simpa [him, comp_def] using this
    have hgc : ContinuousAt g 0 := hg.continuousOn.continuousAt (hW.mem_nhds hW0)
    have hχ1 : ∀ᶠ y in 𝓝 (0 : ℝ), χ (g y) = 1 := by
      have h := χ.eventuallyEq_one
      exact hgc.eventually (by rw [hg0, hd]; exact h)
    filter_upwards [hev, him0.eventually ((η.eventuallyEq_one.and hχ1).and (hW'.mem_nhds h0W'))]
      with t ht ⟨⟨h1, h2⟩, h3⟩
    set y := (u t).im
    have hre : (u t).re = g y := by rw [ht]; simp
    have hξ : ξ 0 = 1 :=
      ξ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hε).le)
    have e1 : shadow (Φ (spacePoint (u t))) = (g' y : ℂ) + y * I := by
      rw [hΦ]
      apply Complex.ext
      · simp only [shadow, spacePoint]
        simp [hξ, hre, D, h1, h2, δ, y]
      · simp [shadow, spacePoint, y]
    rw [e1, Complex.norm_add_mul_I, show g' y ^ 2 = d ^ 2 * (1 - (y / d) ^ 2) by
      rw [mul_pow, Real.sq_sqrt h3.2.le], ← Real.sqrt_sq_eq_abs]
    congr 1
    field_simp
    ring

/-- An arc of the vertical plane in the upper half space, with its ends on the boundary, is
carried onto the semicircle on its ends by a diffeomorphism of space with compact support that
keeps the plane, keeps the half space and fixes its boundary pointwise. -/
theorem exists_diffeomorph_semicircle {u : ℝ → ℂ} (hu : IsHalfPlaneArc u) {c : ℝ} (hc : 0 < c)
    (h0 : u 0 = ((-c : ℝ) : ℂ)) (h1 : u 1 = (c : ℂ)) :
    ∃ (Φ : V ≃ₘ[ℝ] V) (K : Set V), IsCompact K ∧ (∀ p ∈ K, -c < p 2) ∧
      (∀ p ∉ K, Φ p = p) ∧ (∀ p : V, p 2 = 0 → Φ p = p) ∧ (∀ p, 0 < p 2 ↔ 0 < Φ p 2) ∧
      (∀ p, Φ p 1 = p 1) ∧
      (fun t => shadow (Φ (spacePoint (u t)))) '' Icc 0 1 = semicircle 0 c := by
  obtain ⟨P, hP, hPfix, hPev⟩ := exists_diffeomorph_spatialFoot hu (.inl rfl)
    (show (u 0).re = -c by simp [h0]) (neg_ne_zero.2 hc.ne') (half_pos hc)
  obtain ⟨Q, hQ, hQfix, hQev⟩ := exists_diffeomorph_spatialFoot hu (.inr rfl)
    (show (u 1).re = c by simp [h1]) hc.ne' (half_pos hc)
  -- the two shears have disjoint supports, so near either foot only one of them moves
  have hfar : ∀ (R S : V ≃ₘ[ℝ] V) (a : ℝ),
      (∀ p : V, p 2 = 0 ∨ c / 2 ≤ |p 0 - a| ∨ c / 2 ≤ |p 1| ∨ c / 2 ≤ |p 2| → R p = p) →
      ∀ p : V, |S p 0 - -a| < c → |a| = c → R (S p) = S p := fun R S a hR p hp ha => hR _ (by
    refine .inr (.inl ?_)
    have h2a : |2 * a| = 2 * c := by rw [abs_mul, ha]; norm_num
    have := abs_sub_abs_le_abs_sub (2 * a) (S p 0 - -a)
    rw [show 2 * a - (S p 0 - -a) = -(S p 0 - a) by ring, abs_neg, h2a] at this
    linarith)
  set H : ℂ → ℂ := fun w => shadow (Q (P (spacePoint w)))
  have hplane : ∀ w, spacePoint (H w) = Q (P (spacePoint w)) := fun w =>
    spacePoint_shadow (by rw [(hQ _).1, (hP _).1]; simp [spacePoint])
  set G : ℂ → ℂ := fun w => shadow (P.symm (Q.symm (spacePoint w)))
  have hGH : LeftInverse G H := fun w => by
    show shadow (P.symm (Q.symm (spacePoint (H w)))) = w
    rw [hplane]
    simp
  have hH : ContDiff ℝ ∞ H := Skein.PlanePicture.contDiff_shadow.comp
    (Q.contMDiff.contDiff.comp (P.contMDiff.contDiff.comp contDiff_spacePoint))
  have hG : ContDiff ℝ ∞ G := Skein.PlanePicture.contDiff_shadow.comp
    (P.symm.contMDiff.contDiff.comp (Q.symm.contMDiff.contDiff.comp contDiff_spacePoint))
  have him : ∀ w, (H w).im = w.im := fun w => by
    show (Q (P (spacePoint w))) 2 = _
    rw [(hQ _).2, (hP _).2]
    simp [spacePoint]
  have hu' : IsHalfPlaneArc (H ∘ u) :=
    hu.map hH hG hGH (fun w hw => by rwa [him]) fun w _ => Eventually.of_forall him
  have hax : ∀ w : ℂ, w.im = 0 → H w = w := fun w hw => by
    have h : spacePoint w 2 = 0 := by simp [spacePoint, hw]
    simp [H, hPfix _ (.inl h), hQfix _ (.inl h)]
  have hu0 : (H ∘ u) 0 = ((0 - c : ℝ) : ℂ) := by
    rw [zero_sub, comp_apply, hax _ hu.im_zero, h0]
  have hu1 : (H ∘ u) 1 = ((0 + c : ℝ) : ℂ) := by
    rw [zero_add, comp_apply, hax _ hu.im_one, h1]
  have hcont : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      ContinuousAt (fun t => P (spacePoint (u t)) 0) t := fun {t} ht =>
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt.comp
      (P.continuous.continuousAt.comp
        (contDiff_spacePoint.continuous.continuousAt.comp (hu.contDiffAt ht).continuousAt))
  have hcontu : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      ContinuousAt (fun t => (u t).re) t := fun {t} ht =>
    continuous_re.continuousAt.comp (hu.contDiffAt ht).continuousAt
  have g0 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖(H ∘ u) t - (0 : ℝ)‖ = c := by
    have h' : P (spacePoint (u 0)) 0 = -c := by
      rw [hPfix _ (.inl (by simp [spacePoint, hu.im_zero]))]
      simp [spacePoint, h0]
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), |P (spacePoint (u t)) 0 - -c| < c :=
      (((hcont (left_mem_Icc.2 zero_le_one)).sub continuousAt_const).abs).eventually
        (gt_mem_nhds (by simpa [h'] using hc))
    filter_upwards [hPev, hnear] with t ht htn
    rw [abs_neg, abs_of_pos hc] at ht
    simpa [H, hfar Q P c hQfix _ htn (abs_of_pos hc)] using ht
  have g1 : ∀ᶠ t in 𝓝 (1 : ℝ), ‖(H ∘ u) t - (0 : ℝ)‖ = c := by
    have hnear : ∀ᶠ t in 𝓝 (1 : ℝ), |(u t).re - c| < c :=
      (((hcontu (right_mem_Icc.2 zero_le_one)).sub continuousAt_const).abs).eventually
        (gt_mem_nhds (by simpa [h1] using hc))
    filter_upwards [hQev, hnear] with t ht htn
    have hPt : P (spacePoint (u t)) = spacePoint (u t) := by
      simpa using hfar P (Diffeomorph.refl 𝓘(ℝ, V) V ∞) (-c) hPfix (spacePoint (u t))
        (by simpa [spacePoint] using htn) (by rw [abs_neg, abs_of_pos hc])
    rw [abs_of_pos hc] at ht
    simpa [H, hPt] using ht
  obtain ⟨T, KT, hKT, hKTH, hTfix, hTim⟩ := hu'.exists_motion_semicircle hc hu0 hu1
    (g0.filter_mono nhdsWithin_le_nhds) (g1.filter_mono nhdsWithin_le_nhds)
  obtain ⟨R, hR, hR1, hRfix⟩ := exists_diffeomorph_tapered T hTfix
  obtain ⟨ρ, hρ⟩ := hKT.isBounded.subset_closedBall 0
  set M := max ρ (2 * c) + 2
  refine ⟨(P.trans Q).trans R,
    {p | |p 0| ≤ M ∧ |p 1| ≤ M ∧ -(c / 2) ≤ p 2 ∧ p 2 ≤ M}, ?_, fun p hp => ?_,
    fun p hp => ?_, fun p hp => ?_, fun p => ?_, fun p => ?_, ?_⟩
  · have hcl : IsClosed {p : V | |p 0| ≤ M ∧ |p 1| ≤ M ∧ -(c / 2) ≤ p 2 ∧ p 2 ≤ M} := by
      have hk : ∀ k, Continuous fun p : V => p k := fun k =>
        (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
      exact (isClosed_le (hk 0).abs continuous_const).inter
        ((isClosed_le (hk 1).abs continuous_const).inter
          ((isClosed_le continuous_const (hk 2)).inter (isClosed_le (hk 2) continuous_const)))
    refine (Metric.isCompact_of_isClosed_isBounded hcl ?_)
    refine (Metric.isBounded_closedBall (x := (0 : V)) (r := 3 * M + c)).subset fun p hp => ?_
    obtain ⟨a, b, b', b''⟩ := hp
    rw [mem_closedBall_zero_iff]
    have hM : 0 ≤ M := (abs_nonneg _).trans a
    have h3 : |p 2| ≤ M + c := abs_le.2 ⟨by linarith, by linarith⟩
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2)]
  · linarith [hp.2.2.1]
  · have hM : ρ + 2 ≤ M ∧ 2 * c + 2 ≤ M :=
      ⟨add_le_add (le_max_left _ _) le_rfl, add_le_add (le_max_right _ _) le_rfl⟩
    have hp' : M < |p 0| ∨ M < |p 1| ∨ p 2 < -(c / 2) ∨ M < p 2 := by
      simpa only [mem_ofPred_eq, not_and_or, not_le] using hp
    have hcases : ∀ a : ℝ, |a| = c → (c / 2 ≤ |p 0 - a| ∨ c / 2 ≤ |p 1| ∨ c / 2 ≤ |p 2|) :=
      fun a ha => by
      rcases hp' with h | h | h | h
      · exact .inl (by linarith [abs_sub_abs_le_abs_sub (p 0) a])
      · exact .inr (.inl (by linarith))
      · exact .inr (.inr (by rw [abs_of_neg (by linarith)]; linarith))
      · exact .inr (.inr (by rw [abs_of_pos (by linarith)]; linarith))
    show R (Q (P p)) = p
    rw [hPfix p (.inr (hcases _ (by rw [abs_neg, abs_of_pos hc]))),
      hQfix p (.inr (hcases _ (abs_of_pos hc)))]
    refine hRfix p ?_
    by_cases h1' : M < |p 1|
    · exact .inr (by linarith)
    refine .inl fun hK => ?_
    have h := mem_closedBall_zero_iff.1 (hρ hK)
    have hre := (abs_re_le_norm _).trans h
    have him' := (abs_im_le_norm _).trans h
    have hpos : 0 < p 2 := hKTH hK
    simp only [shadow] at hre him'
    rcases hp' with h' | h' | h' | h'
    · linarith
    · exact h1' h'
    · linarith
    · linarith [le_abs_self (p 2)]
  · show R (Q (P p)) = p
    rw [hPfix p (.inl hp), hQfix p (.inl hp)]
    refine hRfix p (.inl fun h => ?_)
    have : 0 < p 2 := hKTH h
    linarith
  · show 0 < p 2 ↔ 0 < R (Q (P p)) 2
    have h2 : Q (P p) 2 = p 2 := by rw [(hQ _).2, (hP _).2]
    rw [← h2]
    set q := Q (P p)
    by_cases hq : shadow q ∈ KT
    · refine iff_of_true (hKTH hq) ?_
      by_contra hn
      have hfix : R (R q) = R q := hRfix _ (.inl fun h => hn (hKTH h))
      rw [R.injective hfix] at hn
      exact hn (hKTH hq)
    · rw [hRfix q (.inl hq)]
  · show R (Q (P p)) 1 = p 1
    rw [hR1, (hQ _).1, (hP _).1]
  · rw [← hTim, ← image_comp (T.toFun 1)]
    refine image_congr fun t _ => ?_
    show shadow (R (Q (P (spacePoint (u t))))) = _
    rw [← hplane, hR, shadow_spacePoint]
    rfl

end Canon.PlaneCurves

end
