import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Resolution.Frame
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.SliceEuler
import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-!
# Signed levels that are the suture function at the edge

A signed level transversal to a sheet and the suture function are joined near the edge by a convex
combination. Along the flow lines that raise the level and keep the height and the sheet map it is
monotone, so its zeros move onto those of the level along these lines, by a change of variable of
the piece that keeps the height and the sheet.

## Main results

* `Canon.Sutured.Piece.IsSignedLevel.mvfderiv_sign_ne_zero`
* `Canon.Sutured.Piece.IsSignedLevel.exists_normalised`
* `Canon.Sutured.Piece.IsCompetitor.exists_normalised`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Topology

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ} {g : N → ℝ}

/-- At a suture a vector along the edge that moves a signed level moves the suture function. -/
theorem IsSignedLevel.mvfderiv_sign_ne_zero (hg : P.IsSignedLevel g) {x : N}
    (hx : P.height x = 0) (h0 : g x = 0) {v : TangentSpace (𝓡 3) x}
    (hv : mvfderiv (𝓡 3) P.height x v = 0) (hgv : mvfderiv (𝓡 3) g x v ≠ 0) :
    mvfderiv (𝓡 3) P.sign x v ≠ 0 := by
  intro hs
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hxe : x ∈ e.source := mem_chart_source _ x
  have he : e.symm.MDifferentiable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) :=
    (mdifferentiable_chart x).symm
  have hd : ∀ {q : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q →
      HasStrictFDerivAt (q ∘ e.symm) (fderiv ℝ (q ∘ e.symm) (e x)) (e x) := fun hq =>
    (((contMDiffOn_iff_contDiffOn.1 (hq.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas x)))).contDiffAt
        (e.open_target.mem_nhds (e.map_source hxe))).hasStrictFDerivAt (by simp))
  set J := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) e.symm (e x)
  have hJ : ∀ {q : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q → ∀ w : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (q ∘ e.symm) (e x) w = mvfderiv (𝓡 3) q x (J w) := fun {q} hq w => by
    have h := mfderiv_comp (e x) ((hq (e.symm (e x))).mdifferentiableAt (by simp))
      (he.mdifferentiableAt (e.map_source hxe))
    rw [mfderiv_eq_fderiv, e.left_inv hxe] at h
    exact DFunLike.congr_fun h w
  obtain ⟨p, hp⟩ := (he.mfderiv_bijective (e.map_source hxe)).2 v
  have hex : IsLocalExtrOn (g ∘ e.symm)
      {z | (fun y => (P.height (e.symm y), P.sign (e.symm y))) z =
        (P.height (e.symm (e x)), P.sign (e.symm (e x)))} (e x) := by
    refine .inl ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : P.height (e.symm z) = 0 ∧ P.sign (e.symm z) = 0 := by
      simpa [e.left_inv hxe, hx, (hg.zero_iff x hx).1 h0] using hz
    simp [e.left_inv hxe, h0, (hg.zero_iff _ hz'.1).2 hz'.2]
  obtain ⟨Λ, c, hΛ, hΛc⟩ := hex.exists_linear_map_of_hasStrictFDerivAt
    ((hd P.isCompactSide.contMDiff).prodMk (hd P.contMDiff_sign)) (hd hg.contMDiff)
  have hΛc' : ∀ u, Λ (mvfderiv (𝓡 3) P.height x (J u), mvfderiv (𝓡 3) P.sign x (J u)) +
      c * mvfderiv (𝓡 3) g x (J u) = 0 := fun u => by
    rw [← hJ P.isCompactSide.contMDiff u, ← hJ P.contMDiff_sign u, ← hJ hg.contMDiff u]
    exact hΛc u
  have hc : c = 0 := by
    have h := hΛc' p
    rw [show J p = v from hp, hv, hs, Prod.mk_zero_zero, map_zero, zero_add] at h
    exact (mul_eq_zero.1 h).resolve_right hgv
  refine hΛ (Prod.ext (LinearMap.ext fun w => ?_) hc)
  obtain ⟨u, hu⟩ := (surjective_mfderiv_pair_iff
    ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp))
    ((P.contMDiff_sign x).mdifferentiableAt (by simp))).1
      (P.transverse x hx (by rw [(hg.zero_iff x hx).1 h0, abs_zero]; exact zero_le_one)) w.1 w.2
  obtain ⟨q, rfl⟩ := (he.mfderiv_bijective (e.map_source hxe)).2 u
  have h := hΛc' q
  rw [hu.1, hu.2, hc, zero_mul, add_zero] at h
  exact h

/-- The convex combination of the suture function, near the edge, and a level. -/
private def blend (P : Piece N) (g : N → ℝ) (η : ℝ) (y : N) : ℝ :=
  (1 - Real.smoothTransition (2 - 2 * P.height y / η)) * g y +
    Real.smoothTransition (2 - 2 * P.height y / η) * P.sign y

omit [IsManifold (𝓡 3) ∞ N] in
private theorem blend_of_ge {η : ℝ} (hη : 0 < η) {y : N} (h : η ≤ P.height y) :
    blend P g η y = g y := by
  rw [blend, Real.smoothTransition.zero_of_nonpos
    (by rw [sub_nonpos, le_div_iff₀ hη]; linarith)]
  ring

omit [IsManifold (𝓡 3) ∞ N] in
private theorem blend_of_le {η : ℝ} (hη : 0 < η) {y : N} (h : P.height y ≤ η / 2) :
    blend P g η y = P.sign y := by
  rw [blend, Real.smoothTransition.one_of_one_le
    (by rw [le_sub_comm, div_le_iff₀ hη]; linarith)]
  ring

omit [IsManifold (𝓡 3) ∞ N] in
/-- Where the level has the sign of the suture function so has the combination. -/
private theorem mul_blend_pos {η : ℝ} {y : N} (h : 0 < g y * P.sign y) :
    0 < g y * blend P g η y := by
  have hc0 := Real.smoothTransition.nonneg (2 - 2 * P.height y / η)
  have hc1 := Real.smoothTransition.le_one (2 - 2 * P.height y / η)
  rw [blend, mul_add, mul_left_comm, mul_left_comm (g y)]
  rcases hc0.eq_or_lt with h' | h'
  · rw [← h']; simp [mul_self_pos.2 (left_ne_zero_of_mul h.ne')]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hc1) (mul_self_nonneg _))
      (mul_pos h' h)

omit [IsManifold (𝓡 3) ∞ N] in
private theorem contMDiff_blend (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (η : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (blend P g η) := by
  have hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      fun y => Real.smoothTransition (2 - 2 * P.height y / η) :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub
      ((contDiff_const.mul contDiff_id).div_const η))).contMDiff.comp P.isCompactSide.contMDiff
  exact ((contMDiff_const.sub hρ).mul hg).add (hρ.mul P.contMDiff_sign)

/-- Near the edge and the level, in the piece. -/
private def band (P : Piece N) (g : N → ℝ) (s η : ℝ) : Set N :=
  {y | 0 ≤ P.height y ∧ |g y| ≤ s ∧ P.height y ≤ η}

/-- The linear map of the interval `[a, b]` about zero that takes it to `[-s, s]` on each side. -/
private def rescale (s a b r : ℝ) : ℝ := s * (max r 0 / b + min r 0 / -a)

private theorem rescale_spec {s a b : ℝ} (hs : 0 < s) (ha : a < 0) (hb : 0 < b) :
    StrictMono (rescale s a b) ∧ rescale s a b a = -s ∧ rescale s a b b = s ∧
      rescale s a b 0 = 0 := by
  refine ⟨fun r r' h => mul_lt_mul_of_pos_left ?_ hs, ?_, ?_, by simp [rescale]⟩
  · rcases le_or_gt 0 r with h0 | h0
    · rw [max_eq_left h0, max_eq_left (h0.trans h.le), min_eq_right h0,
        min_eq_right (h0.trans h.le)]
      gcongr
    · refine add_lt_add_of_le_of_lt ?_ ?_
      · exact div_le_div_of_nonneg_right (max_le_max_right 0 h.le) hb.le
      · refine div_lt_div_of_pos_right ?_ (neg_pos.2 ha)
        rw [min_eq_left h0.le]
        exact lt_min h h0
  · rw [rescale, max_eq_right ha.le, min_eq_left ha.le, zero_div, zero_add, div_neg,
      div_self ha.ne, mul_neg, mul_one]
  · rw [rescale, max_eq_left hb.le, min_eq_right hb.le, zero_div, add_zero, div_self hb.ne',
      mul_one]

variable [T2Space N] [SigmaCompactSpace N]

/-- A signed level transversal to a sheet is moved by a change of variable of the piece that keeps
the height and the sheet to one that is the suture function near the edge. -/
theorem IsSignedLevel.exists_normalised (hg : P.IsSignedLevel g) (hφ : P.IsSheet φ)
    (htr : ∀ x ∈ P.sheet φ, g x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, g y)) x)) :
    ∃ g' : N → ℝ, P.IsSignedLevel g' ∧
      (∀ x ∈ P.sheet φ, g' x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, g' y)) x)) ∧
      (∃ η > (0 : ℝ), ∀ y, P.height y < η → g' y = P.sign y) ∧
      ∃ Ψ : N → N, ContinuousOn Ψ P.side ∧ BijOn Ψ P.side P.side ∧
        ∀ x ∈ P.side, P.height (Ψ x) = P.height x ∧ (Ψ x ∈ P.sheet φ ↔ x ∈ P.sheet φ) ∧
          (g (Ψ x) = 0 ↔ g' x = 0) := by
  obtain ⟨F⟩ := hg.nonempty_crossingFrame hφ htr
  have hR := F.reach_pos
  have hR8 := F.reach_le
  have hΦ := F.isFlowOf_levelFlow
  have horbit := F.level_orbit
  have hlev := F.level_deriv
  generalize F.levelFlow = Φ at hΦ horbit
  generalize F.levelField = X at hΦ hlev
  have hσ := P.contMDiff_sign
  have hH : Continuous P.height := P.continuous_height
  -- the speed of the suture function
  set d : N → ℝ := fun y => mvfderiv (𝓡 3) P.sign y (X y)
  have hderiv : ∀ {q : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q → ∀ y t,
      HasDerivAt (fun r => q (Φ r y)) (mvfderiv (𝓡 3) q (Φ t y) (X (Φ t y))) t := fun hq y t =>
    hasDerivAt_comp_integralCurve (hΦ.isIntegralCurve y) ((hq _).mdifferentiableAt (by simp))
  have hdc : Continuous d := by
    have h := (continuous_deriv_slice (F := fun _ r y => P.sign (Φ r y))
      (hσ.comp (hΦ.contMDiff.comp
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)))).comp
      ((continuous_const (y := ((0 : ℝ), (0 : ℝ)))).prodMk continuous_id)
    refine h.congr fun y => (hderiv hσ y 0).deriv.trans ?_
    rw [hΦ.map_zero]
  have hsut : ∀ y, P.height y = 0 → g y = 0 → 0 < d y := by
    intro y hy hy0
    have hys : y ∈ P.side := (show 0 ≤ P.height y from hy.ge)
    obtain ⟨h1, -, h3⟩ := hlev y hys (by rw [hy0, abs_zero]; positivity)
    refine lt_of_le_of_ne ?_ (hg.mvfderiv_sign_ne_zero hy hy0
      (h3 (by linarith [F.radius_pos])) (by rw [h1]; exact one_ne_zero)).symm
    have hD : HasDerivAt (fun r => P.sign (Φ r y)) (d y) 0 := by
      have h := hderiv hσ y 0
      rwa [hΦ.map_zero] at h
    refine ge_of_tendsto hD.tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * F.reach by positivity)] with r hr
    obtain ⟨-, hgr, -, -, -, hHr, -⟩ := horbit y hys (by rw [hy0, abs_zero]; positivity) r
      (by rw [abs_of_pos hr.1]; exact hr.2.le)
    have hHr' : P.height (Φ r y) = 0 := (hHr (by linarith [F.radius_pos])).trans hy
    have hpos : 0 < P.sign (Φ r y) := (hg.pos_iff _ hHr').1 (by rw [hgr, hy0]; linarith [hr.1])
    rw [zero_add, hΦ.map_zero, (hg.zero_iff y hy).1 hy0, sub_zero, smul_eq_mul]
    exact (mul_pos (inv_pos.2 hr.1) hpos).le
  -- small numbers
  have hgc : Continuous g := hg.contMDiff.continuous
  obtain ⟨s₀, hs₀, hs₀d⟩ := (P.isCompact_side.inter_right
    (isClosed_le hdc continuous_const)).exists_forall_le' (f := fun y => max |g y| (P.height y))
    (a := 0) (hgc.abs.max hH).continuousOn fun y hy => by
      by_contra hle
      obtain ⟨h1, h2⟩ := max_le_iff.1 (not_lt.1 hle)
      exact (hsut y (le_antisymm h2 hy.1) (abs_nonpos_iff.1 h1)).not_ge hy.2
  set s := min F.reach (s₀ / 2)
  have hs : 0 < s := lt_min hR (half_pos hs₀)
  have hsR : s ≤ F.reach := min_le_left _ _
  obtain ⟨η₀, hη₀, hη₀s⟩ := (P.isCompact_side.inter_right
    ((isClosed_le continuous_const hgc.abs).inter
      (isClosed_le (hgc.mul P.continuous_sign) continuous_const))).exists_forall_le'
    (f := P.height) (a := 0) hH.continuousOn
    fun y (hy : y ∈ P.side ∧ s ≤ |g y| ∧ g y * P.sign y ≤ 0) => by
      refine hy.1.lt_of_ne' fun hy0 => hy.2.2.not_gt ?_
      rcases lt_or_gt_of_ne (fun h => by
        rw [h, abs_zero] at hy
        linarith [hy.2.1] : g y ≠ 0) with h | h
      · exact mul_pos_of_neg_of_neg h (lt_of_le_of_ne (not_lt.1 fun h' =>
          lt_asymm h ((hg.pos_iff y hy0).2 h')) fun h' => h.ne ((hg.zero_iff y hy0).2 h'))
      · exact mul_pos h ((hg.pos_iff y hy0).1 h)
  set η := min (min F.reach (s₀ / 2)) (η₀ / 2)
  have hη : 0 < η := lt_min hs (half_pos hη₀)
  have hηR : η ≤ F.reach := (min_le_left _ _).trans (min_le_left _ _)
  have hfar : ∀ y, 0 ≤ P.height y → P.height y ≤ η → s ≤ |g y| → 0 < g y * P.sign y := by
    intro y h1 h2 h3
    by_contra! hle
    linarith [hη₀s y ⟨h1, h3, hle⟩, min_le_right (min F.reach (s₀ / 2)) (η₀ / 2), h2, hη₀]
  set K := band P g s η
  have hd : ∀ y ∈ K, 0 < d y := fun y hy => by
    by_contra hle
    have h := hs₀d y ⟨hy.1, not_lt.1 hle⟩
    have h1 : |g y| ≤ s₀ / 2 := hy.2.1.trans (min_le_right _ _)
    have h2 : P.height y ≤ s₀ / 2 :=
      hy.2.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith [h.trans (max_le h1 h2)]
  -- the lines in the band
  have horb : ∀ y ∈ K, ∀ t, |g y + t| ≤ s → Φ t y ∈ K ∧ g (Φ t y) = g y + t ∧
      P.height (Φ t y) = P.height y ∧ (y ∈ P.sheet φ → Φ t y ∈ P.sheet φ) := by
    intro y hy t ht
    have hyK : 0 ≤ P.height y ∧ |g y| ≤ s ∧ P.height y ≤ η := hy
    obtain ⟨h1, h2, h3, -, -, h4, -⟩ := horbit y hyK.1 (by linarith) t
      (abs_le.2 (by constructor <;> linarith [abs_le.1 ht, abs_le.1 hyK.2.1]))
    have h4' := h4 (by linarith)
    refine ⟨⟨h1, by rwa [h2], h4'.le.trans hyK.2.2⟩, h2, h4', fun hy' => ⟨h1, ?_⟩⟩
    rw [h3 (by rw [hy'.2]; simp; linarith [F.radius_pos]) (by rw [hy'.2]; simp)]
    exact hy'.2
  set w := blend P g η
  have hwc := contMDiff_blend (P := P) hg.contMDiff η
  have hline : ∀ y ∈ K, ∀ t ∈ Ioo (-s - g y) (s - g y),
      ∃ v, 0 < v ∧ HasDerivAt (fun r => w (Φ r y)) v t := by
    intro y hy t ht
    set c := Real.smoothTransition (2 - 2 * P.height y / η)
    refine ⟨(1 - c) * 1 + c * d (Φ t y), ?_,
      ((((hasDerivAt_id' t).const_add (g y)).const_mul (1 - c)).add
        ((hderiv hσ y t).const_mul c)).congr_of_eventuallyEq ?_⟩
    · have hpos := hd _ (horb y hy t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1
      have hc0 := Real.smoothTransition.nonneg (2 - 2 * P.height y / η)
      have hc1 := Real.smoothTransition.le_one (2 - 2 * P.height y / η)
      rcases hc0.eq_or_lt with h | h
      · rw [show c = 0 from h.symm]; norm_num
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hc1) zero_le_one) (mul_pos h hpos)
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      obtain ⟨-, h2, h3, -⟩ := horb y hy r (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      show blend P g η (Φ r y) = _
      rw [blend, h2, h3]
      rfl
  have hmono : ∀ y ∈ K, StrictMonoOn (fun r => w (Φ r y)) (Icc (-s - g y) (s - g y)) := fun y hy =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hwc.continuous.comp (hΦ.contMDiff.continuous.comp
        (continuous_id.prodMk continuous_const))).continuousOn fun t ht => by
      rw [interior_Icc] at ht
      obtain ⟨v, hv, hvd⟩ := hline y hy t ht
      rwa [hvd.deriv]
  have hends : ∀ {y}, y ∈ K → |g y| = s → 0 < g y * w y := fun {y} hy hys =>
    mul_blend_pos (hfar y hy.1 hy.2.2 hys.ge)
  -- the ends of the lines
  set lo : N → ℝ := fun y => w (Φ (-s - g y) y)
  set hi : N → ℝ := fun y => w (Φ (s - g y) y)
  have hlohi : ∀ y ∈ K, lo y < 0 ∧ 0 < hi y ∧ lo y ≤ w y ∧ w y ≤ hi y := fun y hy => by
    obtain ⟨a1, a2, -, -⟩ := horb y hy (-s - g y)
      (by rw [add_sub_cancel, abs_neg, abs_of_pos hs])
    obtain ⟨b1, b2, -, -⟩ := horb y hy (s - g y) (by rw [add_sub_cancel, abs_of_pos hs])
    rw [add_sub_cancel] at a2 b2
    have ha := hends a1 (by rw [a2, abs_neg, abs_of_pos hs])
    have hb := hends b1 (by rw [b2, abs_of_pos hs])
    rw [a2] at ha
    rw [b2] at hb
    have hmem : (0 : ℝ) ∈ Icc (-s - g y) (s - g y) := by
      constructor <;> linarith [abs_le.1 hy.2.1]
    have h1 := (hmono y hy).monotoneOn (left_mem_Icc.2 (by linarith)) hmem hmem.1
    have h2 := (hmono y hy).monotoneOn hmem (right_mem_Icc.2 (by linarith)) hmem.2
    simp only [hΦ.map_zero] at h1 h2
    exact ⟨by nlinarith, pos_of_mul_pos_right hb hs.le, h1, h2⟩
  set m : N → ℝ := fun y => rescale s (lo y) (hi y) (w y)
  have hspec : ∀ y ∈ K, StrictMono (rescale s (lo y) (hi y)) ∧
      rescale s (lo y) (hi y) (lo y) = -s ∧
      rescale s (lo y) (hi y) (hi y) = s ∧
      rescale s (lo y) (hi y) 0 = 0 := fun y hy =>
    rescale_spec hs (hlohi y hy).1 (hlohi y hy).2.1
  have hm : ∀ y ∈ K, |m y| ≤ s := fun y hy => by
    obtain ⟨hmo, hl, hh, -⟩ := hspec y hy
    exact abs_le.2 ⟨hl ▸ hmo.monotone (hlohi y hy).2.2.1, le_of_le_of_eq
      (hmo.monotone (hlohi y hy).2.2.2) hh⟩
  have hmove : ∀ y ∈ K, Φ (m y - g y) y ∈ K ∧ g (Φ (m y - g y) y) = m y ∧
      P.height (Φ (m y - g y) y) = P.height y ∧
      (Φ (m y - g y) y ∈ P.sheet φ ↔ y ∈ P.sheet φ) := fun y hy => by
    obtain ⟨h1, h2, h3, h4⟩ := horb y hy (m y - g y) (by rw [add_sub_cancel]; exact hm y hy)
    rw [add_sub_cancel] at h2
    refine ⟨h1, h2, h3, fun h => ?_, h4⟩
    have h5 := (horb _ h1 (-(m y - g y))
      (by rw [h2, show m y + -(m y - g y) = g y by ring]; exact hy.2.1)).2.2.2 h
    rwa [← hΦ.map_add, neg_add_cancel, hΦ.map_zero] at h5
  -- where the level is not moved
  have hfix : ∀ y ∈ K, (|g y| = s ∨ P.height y = η) → m y = g y := by
    intro y hy h
    obtain ⟨-, hl, hh, -⟩ := hspec y hy
    rcases h with h | h
    · rcases (abs_eq hs.le).1 h with h' | h'
      · show rescale s (lo y) (hi y) (w y) = g y
        have : hi y = w y := by simp only [hi, h', sub_self, hΦ.map_zero]
        rw [← this, hh, h']
      · show rescale s (lo y) (hi y) (w y) = g y
        have : lo y = w y := by simp only [lo, h', sub_neg_eq_add, neg_add_cancel, hΦ.map_zero]
        rw [← this, hl, h']
    · have hw : ∀ t, |g y + t| ≤ s → w (Φ t y) = g y + t := fun t ht => by
        obtain ⟨-, h2, h3, -⟩ := horb y hy t ht
        show blend P g η _ = _
        rw [blend_of_ge hη (h3.trans h).ge, h2]
      have h0 : w y = g y := blend_of_ge hη h.ge
      show rescale s (lo y) (hi y) (w y) = g y
      simp only [lo, hi, h0]
      rw [hw _ (by rw [add_sub_cancel, abs_neg, abs_of_pos hs]),
        hw _ (by rw [add_sub_cancel, abs_of_pos hs]), add_sub_cancel, add_sub_cancel,
        rescale, neg_neg, ← add_div, max_add_min, add_zero, mul_div_assoc',
        mul_div_cancel_left₀ _ hs.ne']
  classical
  let Ψ : N → N := fun y => if y ∈ K then Φ (m y - g y) y else y
  have hΨK : ∀ y ∈ K, Ψ y = Φ (m y - g y) y := fun y hy => if_pos hy
  have hΨid : ∀ y ∉ K, Ψ y = y := fun y hy => if_neg hy
  have hKc : IsClosed K := (isClosed_le continuous_const hH).inter
    ((isClosed_le hgc.abs continuous_const).inter (isClosed_le hH continuous_const))
  have hΦc := hΦ.contMDiff.continuous
  have hloc : Continuous lo ∧ Continuous hi :=
    ⟨hwc.continuous.comp (hΦc.comp ((continuous_const.sub hgc).prodMk continuous_id)),
      hwc.continuous.comp (hΦc.comp ((continuous_const.sub hgc).prodMk continuous_id))⟩
  have hmc : ContinuousOn m K := continuousOn_const.mul
    (((hwc.continuous.max continuous_const).continuousOn.div hloc.2.continuousOn
      fun y hy => (hlohi y hy).2.1.ne').add
    ((hwc.continuous.min continuous_const).continuousOn.div hloc.1.neg.continuousOn
      fun y hy => (neg_pos.2 (hlohi y hy).1).ne'))
  have hΨc : ContinuousOn Ψ P.side := by
    set B := P.side ∩ {y | s ≤ |g y| ∨ η ≤ P.height y}
    have hB : IsClosed B := P.isCompact_side.isClosed.inter
      ((isClosed_le continuous_const hgc.abs).union (isClosed_le continuous_const hH))
    refine ContinuousOn.mono ?_ (fun y hy => ?_ : P.side ⊆ K ∪ B)
    · refine ContinuousOn.union_of_isClosed ?_ ?_ hKc hB
      · exact (hΦc.comp_continuousOn
          ((hmc.sub hgc.continuousOn).prodMk continuousOn_id)).congr hΨK
      · refine continuousOn_id.congr fun y hy => ?_
        by_cases hyK : y ∈ K
        · rw [hΨK y hyK, hfix y hyK (hy.2.imp (fun h => le_antisymm hyK.2.1 h)
            fun h => le_antisymm hyK.2.2 h), sub_self, hΦ.map_zero]
          rfl
        · exact hΨid y hyK
    · by_cases hyK : y ∈ K
      · exact .inl hyK
      refine .inr ⟨hy, ?_⟩
      by_contra h
      rw [mem_ofPred_eq, not_or] at h
      exact hyK ⟨hy, (not_le.1 h.1).le, (not_le.1 h.2).le⟩
  have hΨm : MapsTo Ψ P.side P.side := fun y hy => by
    by_cases hyK : y ∈ K
    · rw [hΨK y hyK]
      exact (hmove y hyK).1.1
    · rwa [hΨid y hyK]
  have hΨi : InjOn Ψ P.side := by
    intro x hx y hy h
    by_cases hxK : x ∈ K <;> by_cases hyK : y ∈ K
    · rw [hΨK x hxK, hΨK y hyK] at h
      set t := -(m y - g y) + (m x - g x)
      have hyx : y = Φ t x := by
        rw [hΦ.map_add, h, ← hΦ.map_add, neg_add_cancel, hΦ.map_zero]
      have hmxy : m x = m y := by
        rw [← (hmove x hxK).2.1, h, (hmove y hyK).2.1]
      have hty : g y = g x + t := by simp only [t, hmxy]; ring
      have hlo : lo y = lo x := by
        simp only [lo]
        rw [hty, hyx, ← hΦ.map_add]
        exact congrArg (fun r => w (Φ r x)) (by ring)
      have hhi : hi y = hi x := by
        simp only [hi]
        rw [hty, hyx, ← hΦ.map_add]
        exact congrArg (fun r => w (Φ r x)) (by ring)
      have hwxy : w x = w y := (hspec x hxK).1.injective (by
        show m x = _
        rw [hmxy]
        show rescale s (lo y) (hi y) (w y) = _
        rw [hlo, hhi])
      have hbx := abs_le.1 (show |g x| ≤ s from hxK.2.1)
      have hby := abs_le.1 (show |g y| ≤ s from hyK.2.1)
      have ht0 : (0 : ℝ) = t := (hmono x hxK).injOn ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (by
          show w (Φ 0 x) = w (Φ t x)
          rw [hΦ.map_zero, ← hyx, hwxy])
      rw [hyx, ← ht0, hΦ.map_zero]
    · exact absurd (show y ∈ K by
        rw [← hΨid y hyK, ← h, hΨK x hxK]; exact (hmove x hxK).1) hyK
    · exact absurd (show x ∈ K by
        rw [← hΨid x hxK, h, hΨK y hyK]; exact (hmove y hyK).1) hxK
    · rwa [hΨid x hxK, hΨid y hyK] at h
  have hΨs : SurjOn Ψ P.side P.side := by
    intro y hy
    by_cases hyK : y ∈ K
    swap
    · exact ⟨y, hy, hΨid y hyK⟩
    set l : ℝ → N := fun t => Φ (t - g y) y
    have hl : ∀ t ∈ Icc (-s) s, l t ∈ K ∧ g (l t) = t := fun t ht => by
      obtain ⟨h1, h2, -, -⟩ := horb y hyK (t - g y) (by rw [add_sub_cancel]; exact abs_le.2 ht)
      exact ⟨h1, h2.trans (add_sub_cancel _ _)⟩
    have hcont : ContinuousOn (fun t => m (l t)) (Icc (-s) s) := hmc.comp
      (hΦc.comp ((continuous_id.sub continuous_const).prodMk continuous_const)).continuousOn
      fun t ht => (hl t ht).1
    have hfixl : ∀ t ∈ Icc (-s) s, |t| = s → m (l t) = t := fun t ht hts => by
      rw [hfix _ (hl t ht).1 (.inl (by rw [(hl t ht).2, hts])), (hl t ht).2]
    obtain ⟨t, ht, hmt⟩ := intermediate_value_Icc (by linarith) hcont
      (show g y ∈ Icc (m (l (-s))) (m (l s)) by
        rw [hfixl _ (left_mem_Icc.2 (by linarith)) (by rw [abs_neg, abs_of_pos hs]),
          hfixl _ (right_mem_Icc.2 (by linarith)) (abs_of_pos hs)]
        exact abs_le.1 hyK.2.1)
    refine ⟨l t, (hl t ht).1.1, ?_⟩
    rw [hΨK _ (hl t ht).1, show m (l t) = g y from hmt, (hl t ht).2, ← hΦ.map_add,
      show g y - t + (t - g y) = 0 by ring, hΦ.map_zero]
  -- the new level
  have hzero : ∀ y ∈ P.side, P.height y ≤ η → w y = 0 → |g y| < s := fun y hy hyη h0 => by
    by_contra hle
    have h := mul_blend_pos (η := η) (hfar y hy hyη (not_lt.1 hle))
    rw [show blend P g η y = w y from rfl, h0, mul_zero] at h
    exact lt_irrefl _ h
  have hrise : ∀ y ∈ P.side, P.height y ≤ η → w y = 0 →
      0 < mvfderiv (𝓡 3) w y (X y) := fun y hy hyη h0 => by
    have hys := hzero y hy hyη h0
    obtain ⟨v, hv, hvd⟩ := hline y ⟨hy, hys.le, hyη⟩ 0
      ⟨by linarith [(abs_lt.1 hys).1], by linarith [(abs_lt.1 hys).2]⟩
    have h := hderiv hwc y 0
    rw [hΦ.map_zero] at h
    exact h.unique hvd ▸ hv
  have hσnear : ∀ y, P.height y = 0 → w =ᶠ[𝓝 y] P.sign := fun y hy => by
    filter_upwards [hH.continuousAt.eventually
      (eventually_lt_nhds (show P.height y < η / 2 by rw [hy]; linarith))] with z hz
    exact blend_of_le hη hz.le
  have hgnear : ∀ y, η < P.height y → w =ᶠ[𝓝 y] g := fun y hy => by
    filter_upwards [hH.continuousAt.eventually (eventually_gt_nhds hy)] with z hz
    exact blend_of_ge hη hz.le
  have hedge : ∀ y, P.height y = 0 → w y = P.sign y := fun y hy => (hσnear y hy).eq_of_nhds
  have hMd : ∀ {q : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q → ∀ y,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) q y := fun hq y => (hq y).mdifferentiableAt (by simp)
  have hlevel : P.IsSignedLevel w := by
    refine ⟨hwc, fun y hy h0 hd0 => ?_, fun y hy h0 => ?_, fun y hy => by rw [hedge y hy],
      fun y hy => by rw [hedge y hy]⟩
    · rcases le_or_gt (P.height y) η with h | h
      · have := hrise y hy h h0
        rw [show mvfderiv (𝓡 3) w y (X y) = (0 : ℝ) from DFunLike.congr_fun hd0 (X y)] at this
        exact lt_irrefl _ this
      · rw [(hgnear y h).mfderiv_eq] at hd0
        rw [(hgnear y h).eq_of_nhds] at h0
        exact hg.regular y hy h0 hd0
    · rw [((EventuallyEq.refl _ P.height).prodMk (hσnear y hy)).mfderiv_eq]
      exact P.transverse y hy (by rw [← hedge y hy, h0, abs_zero]; exact zero_le_one)
  refine ⟨w, hlevel, fun y hy h0 => ?_, ⟨η / 2, half_pos hη, fun y hy => blend_of_le hη hy.le⟩,
    Ψ, hΨc, ⟨hΨm, hΨi, hΨs⟩, fun y hy => ?_⟩
  · rcases le_or_gt (P.height y) η with h | h
    · have hys := hzero y hy.1 h h0
      have hX := hrise y hy.1 h h0
      obtain ⟨-, h2, -⟩ := hlev y hy.1 (by linarith)
      have hX0 := h2 (by rw [hy.2]; simp; linarith [F.radius_pos]) (by rw [hy.2]; simp)
      refine (surjective_mfderiv_pair_iff (hMd hφ.contMDiff_im y) (hMd hwc y)).2 fun a b => ?_
      obtain ⟨u, hu⟩ := surjective_mfderiv_of_ne_zero (hφ.regular y hy.1 hy.2) (1 : ℝ)
      refine ⟨a • (show TangentSpace (𝓡 3) y from u) + ((b - a * mvfderiv (𝓡 3) w y u) /
        mvfderiv (𝓡 3) w y (X y)) • (show TangentSpace (𝓡 3) y from X y), ?_, ?_⟩
      · rw [map_add, map_smul, map_smul, hX0,
          show mvfderiv (𝓡 3) (fun z => (φ z).im) y u = 1 from hu]
        simp
      · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hX.ne']
        ring
    · rw [((EventuallyEq.refl _ fun z => (φ z).im).prodMk (hgnear y h)).mfderiv_eq]
      exact htr y hy ((hgnear y h).eq_of_nhds ▸ h0)
  · by_cases hyK : y ∈ K
    · obtain ⟨-, h2, h3, h4⟩ := hmove y hyK
      rw [hΨK y hyK, h2]
      refine ⟨h3, h4, ?_⟩
      obtain ⟨hmo, -, -, h0⟩ := hspec y hyK
      conv_lhs => rw [← h0]
      exact hmo.injective.eq_iff
    · rw [hΨid y hyK]
      refine ⟨rfl, Iff.rfl, ?_⟩
      rcases le_or_gt (P.height y) η with h | h
      · have hsy : s < |g y| := not_le.1 fun hle => hyK ⟨hy, hle, h⟩
        refine iff_of_false (fun h0 => ?_) fun h0 => (hzero y hy h h0).not_gt hsy
        rw [h0, abs_zero] at hsy
        linarith
      · rw [(hgnear y h).eq_of_nhds]

/-- A competitor transversal to a sheet can be taken equal to the suture function near the edge,
with the discs it meets in the sheet and in the piece as before. -/
theorem IsCompetitor.exists_normalised (hN : IsOrientableManifold 3 N) (hg : P.IsCompetitor g)
    (hφ : P.IsSheet φ)
    (htr : ∀ x ∈ P.sheet φ, g x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, g y)) x))
    (hS : ∀ D : ℂ → N, IsDiscMap D → MapsTo D (closedBall 0 1) (P.sheet φ) →
      ∃ z ∈ sphere (0 : ℂ) 1, g (D z) ≠ 0)
    (hT : ∀ f : ℂ → N, IsDiscMap f → MapsTo f (closedBall 0 1) {x | 0 < P.height x ∧ g x = 0} →
      MapsTo f (ball 0 1) (P.sheet φ)ᶜ → ∃ z ∈ sphere (0 : ℂ) 1, f z ∉ P.sheet φ) :
    ∃ g' : N → ℝ, P.IsCompetitor g' ∧
      (∀ x ∈ P.sheet φ, g' x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, g' y)) x)) ∧
      (∃ η > (0 : ℝ), ∀ y, P.height y < η → g' y = P.sign y) ∧
      eulerCharacteristic ↥(P.side ∩ g' ⁻¹' {0}) = eulerCharacteristic ↥(P.side ∩ g ⁻¹' {0}) ∧
      (∀ D : ℂ → N, IsDiscMap D → MapsTo D (closedBall 0 1) (P.sheet φ) →
        ∃ z ∈ sphere (0 : ℂ) 1, g' (D z) ≠ 0) ∧
      ∀ f : ℂ → N, IsDiscMap f → MapsTo f (closedBall 0 1) {x | 0 < P.height x ∧ g' x = 0} →
        MapsTo f (ball 0 1) (P.sheet φ)ᶜ → ∃ z ∈ sphere (0 : ℂ) 1, f z ∉ P.sheet φ := by
  obtain ⟨g', hg', htr', hnear, Ψ, hΨc, hΨ, hΨp⟩ := hg.isSignedLevel.exists_normalised hφ htr
  have hbij : BijOn Ψ (P.side ∩ g' ⁻¹' {0}) (P.side ∩ g ⁻¹' {0}) :=
    ⟨fun y hy => ⟨hΨ.mapsTo hy.1, (hΨp y hy.1).2.2.2 hy.2⟩, hΨ.injOn.mono inter_subset_left,
      fun z hz => by
        obtain ⟨y, hy, rfl⟩ := hΨ.surjOn hz.1
        exact ⟨y, ⟨hy, (hΨp y hy).2.2.1 hz.2⟩, rfl⟩⟩
  have : CompactSpace ↥(P.side ∩ g' ⁻¹' {0}) := isCompact_iff_compactSpace.1 hg'.isCompact
  let e : ↥(P.side ∩ g' ⁻¹' {0}) ≃ₜ ↥(P.side ∩ g ⁻¹' {0}) :=
    Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv Ψ)
      ((hΨc.mono inter_subset_left).domRestrict.subtype_mk _)
  obtain ⟨χ, hχ⟩ := hg.isSignedLevel.exists_hasEulerChar hN isOpen_univ
    (by rw [inter_univ]; exact hg.isSignedLevel.isCompact)
  rw [inter_univ] at hχ
  have hdisc : ∀ {D : ℂ → N}, IsDiscMap D → MapsTo D (closedBall 0 1) P.side →
      IsDiscMap (Ψ ∘ D) := fun hD hm =>
    ⟨hΨc.comp hD.continuousOn hm, hΨ.injOn.comp hD.injOn hm⟩
  refine ⟨g', hg'.isCompetitor (hg.sphereFree.of_homeomorph e.symm), htr', hnear, ?_, ?_, ?_⟩
  · rw [(hχ.of_homeomorph e.symm).eulerCharacteristic_eq, hχ.eulerCharacteristic_eq]
  · intro D hD hm
    obtain ⟨z, hz, h⟩ := hS _ (hdisc hD fun z hz => (hm hz).1) fun z hz =>
      (hΨp _ (hm hz).1).2.1.2 (hm hz)
    exact ⟨z, hz, fun h0 => h ((hΨp _ (hm (sphere_subset_closedBall hz)).1).2.2.2 h0)⟩
  · intro f hf hm hball
    have hside : MapsTo f (closedBall 0 1) P.side := fun z hz => le_of_lt (hm hz).1
    obtain ⟨z, hz, h⟩ := hT _ (hdisc hf hside)
      (fun z hz => ⟨by rw [comp_apply, (hΨp _ (hside hz)).1]; exact (hm hz).1,
        (hΨp _ (hside hz)).2.2.2 (hm hz).2⟩)
      fun z hz h => hball hz ((hΨp _ (hside (ball_subset_closedBall hz))).2.1.1 h)
    exact ⟨z, hz, fun h' => h ((hΨp _ (hside (sphere_subset_closedBall hz))).2.1.2 h')⟩

end Canon.Sutured.Piece

end
