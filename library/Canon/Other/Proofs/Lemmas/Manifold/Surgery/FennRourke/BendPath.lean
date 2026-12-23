import Canon.Other.Proofs.Lemmas.Manifold.FullTwist
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.CircleCoords
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.ExchangeArcs

/-!
# The bend between the arcs of an exchange about a circle of framing one

In twisted coordinates about the round circle of framing `m = ±1` the nearer arc stays outside the
cylinder over the circle and the further one bends inside. Given `-m` full twists the latter is
deformed to the former by straight-line interpolation, the framing following along.

## Main definitions

* `Canon.bendPath`: the deformation, in untwisted coordinates.
* `Canon.bendFrame`: the framings along it.

## Main results

* `Canon.fullTwist_farArc`: the twisted further arc and its normal are the end of the deformation.
-/

noncomputable section

open Real Set Filter Function
open scoped ContDiff Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The turns of the further arc after `-m` full twists. -/
def bendTurn (m : ℤ) (y : ℝ) : ℝ :=
  1 / 2 - arcTurn y - m * smoothTransition ((1 - 2 * m * y) / 2) + (m - 1) / 2

/-- The arcs interpolated between the nearer one, at `s = 0`, and the twisted further one. -/
def bendPath (m : ℤ) (s y : ℝ) : ℝ × ℂ :=
  ((1 - s) * arcTurn y + s * bendTurn m y, ⟨(1 - 2 * s) * arcBend y, m * y⟩)

/-- The framing of the interpolated arcs, in the untwisted coordinates. -/
def bendFrame (m : ℤ) (s y : ℝ) : ℝ × ℂ :=
  (arcRadius y)⁻¹ •
    ((-(m * arcBend y * deriv arcTurn y),
      (⟨-(m * (y + arcBend y * deriv arcBend y)), 0⟩ : ℂ)) +
      ((1 - 2 * s) * arcBend y * m) • deriv (bendPath m s) y)

variable {m : ℤ}

/-- The derivative of the angle in turns. -/
lemma deriv_arcTurn_mul (y : ℝ) :
    2 * π * deriv arcTurn y * arcRadius y ^ 2 = arcBend y - y * deriv arcBend y := by
  have hκ := (contDiff_arcTurn.differentiable (by simp) y).hasDerivAt.const_mul (2 * π)
  have hρ := (contDiff_arcRadius.differentiable (by simp) y).hasDerivAt
  have hg := (contDiff_arcBend.differentiable (by simp) y).hasDerivAt
  have h1 := (hρ.mul hκ.cos).unique (hg.congr_of_eventuallyEq
    (.of_forall fun z => (arcRadius_mul_cos_sin z).1))
  have h2 := (hρ.mul hκ.sin).unique ((hasDerivAt_id y).congr_of_eventuallyEq
    (.of_forall fun z => (arcRadius_mul_cos_sin z).2))
  obtain ⟨hc, hs⟩ := arcRadius_mul_cos_sin y
  linear_combination (arcRadius y * cos (2 * π * arcTurn y)) * h2
    - (arcRadius y * sin (2 * π * arcTurn y)) * h1 + hc - deriv arcBend y * hs
    - 2 * π * deriv arcTurn y * arcRadius y ^ 2 * sin_sq_add_cos_sq (2 * π * arcTurn y)

lemma bendTurn_of_one_le (hm : m = 1 ∨ m = -1) {y : ℝ} (hy : 1 ≤ |y|) :
    bendTurn m y = arcTurn y := by
  rcases hm with rfl | rfl <;> rcases le_abs.1 hy with h | h
  · rw [bendTurn, arcTurn_of_ge h, smoothTransition.zero_of_nonpos (by push_cast; linarith)]
    norm_num
  · rw [bendTurn, arcTurn_of_le (by linarith),
      smoothTransition.one_of_one_le (by push_cast; linarith)]
    norm_num
  · rw [bendTurn, arcTurn_of_ge h, smoothTransition.one_of_one_le (by push_cast; linarith)]
    norm_num
  · rw [bendTurn, arcTurn_of_le (by linarith),
      smoothTransition.zero_of_nonpos (by push_cast; linarith)]
    norm_num

lemma bendPath_of_one_le (hm : m = 1 ∨ m = -1) (s : ℝ) {y : ℝ} (hy : 1 ≤ |y|) :
    bendPath m s y = bendPath m 0 y := by
  simp [bendPath, bendTurn_of_one_le hm hy, arcBend_eq_zero hy]
  ring

lemma bendFrame_of_one_le (s : ℝ) {y : ℝ} (hy : 1 ≤ |y|) :
    bendFrame m s y = bendFrame m 0 y := by
  simp [bendFrame, arcBend_eq_zero hy]

lemma contDiff_bendTurn : ContDiff ℝ ∞ (bendTurn m) :=
  (((contDiff_const.sub contDiff_arcTurn).sub (contDiff_const.mul
    (smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_const.mul contDiff_id)).div_const 2)))).add contDiff_const)

lemma contDiff_bendPath : ContDiff ℝ ∞ (uncurry (bendPath m)) := by
  refine (((contDiff_const.sub contDiff_fst).mul (contDiff_arcTurn.comp contDiff_snd)).add
    (contDiff_fst.mul (contDiff_bendTurn.comp contDiff_snd))).prodMk ?_
  convert Complex.equivRealProdCLM.symm.contDiff.comp
    ((((contDiff_const (c := (1 : ℝ))).sub ((contDiff_const (c := (2 : ℝ))).mul contDiff_fst)).mul
      (contDiff_arcBend.comp contDiff_snd)).prodMk
        ((contDiff_const (c := (m : ℝ))).mul contDiff_snd)) using 1
  funext p
  refine Complex.ext ?_ ?_ <;> simp

lemma hasDerivAt_bendPath (s y : ℝ) : HasDerivAt (bendPath m s) (deriv (bendPath m s) y) y :=
  ((contDiff_bendPath.comp (contDiff_prodMk_right s) :
    ContDiff ℝ ∞ (uncurry (bendPath m) ∘ Prod.mk s)).differentiable (by simp) y).hasDerivAt

lemma contDiff_bendFrame : ContDiff ℝ ∞ (uncurry (bendFrame m)) := by
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (bendPath m p.1) p.2 := by
    have he : (fun p : ℝ × ℝ => deriv (bendPath m p.1) p.2) =
        fun p => fderiv ℝ (uncurry (bendPath m)) p (0, 1) := funext fun p => by
      have h : HasDerivAt (fun z : ℝ => (p.1, z)) ((0 : ℝ), (1 : ℝ)) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact ((contDiff_bendPath (m := m).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt
        p.2 h).deriv
    rw [he]
    exact (contDiff_bendPath.fderiv_right (by simp)).clm_apply contDiff_const
  have hg := contDiff_arcBend.comp (contDiff_snd (E := ℝ) (F := ℝ) (n := ∞) (𝕜 := ℝ))
  have hg' := (contDiff_infty_iff_deriv.1 contDiff_arcBend).2.comp
    (contDiff_snd (E := ℝ) (F := ℝ) (n := ∞) (𝕜 := ℝ))
  have hκ' := (contDiff_infty_iff_deriv.1 contDiff_arcTurn).2.comp
    (contDiff_snd (E := ℝ) (F := ℝ) (n := ∞) (𝕜 := ℝ))
  refine ((contDiff_arcRadius.comp contDiff_snd).inv fun p => (arcRadius_pos p.2).ne').smul
    (((((contDiff_const (c := (m : ℝ))).mul hg).mul hκ').neg.prodMk ?_).add
      ((((contDiff_const.sub
          (contDiff_const.mul contDiff_fst)).mul hg).mul contDiff_const).smul hd))
  convert Complex.equivRealProdCLM.symm.contDiff.comp
    ((((contDiff_const (c := (m : ℝ))).mul (contDiff_snd.add (hg.mul hg'))).neg).prodMk
      (contDiff_const (c := (0 : ℝ)))) using 1
  funext p
  refine Complex.ext ?_ ?_ <;> simp

/-- The velocity of the interpolated arcs has downward speed `m`. -/
lemma deriv_bendPath (s y : ℝ) : deriv (bendPath m s) y =
    ((1 - s) * deriv arcTurn y + s * deriv (bendTurn m) y,
      ⟨(1 - 2 * s) * deriv arcBend y, m⟩) := by
  have hg := (contDiff_arcBend.differentiable (by simp) y).hasDerivAt.const_mul (1 - 2 * s)
  have h2 := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt y
    (hg.prodMk ((hasDerivAt_id y).const_mul (m : ℝ)))
  have h1 := ((contDiff_arcTurn.differentiable (by simp) y).hasDerivAt.const_mul (1 - s)).add
    ((contDiff_bendTurn (m := m).differentiable (by simp) y).hasDerivAt.const_mul s)
  refine ((h1.prodMk h2).congr_of_eventuallyEq (.of_forall fun z => ?_)).deriv.trans ?_
  · exact Prod.ext (by simp [bendPath]) (Complex.ext (by simp [bendPath]) (by simp [bendPath]))
  · exact Prod.ext rfl (Complex.ext (by simp) (by simp))

/-- The framing is nowhere tangent to the interpolated arc. -/
lemma bendFrame_ne_smul (hm : m = 1 ∨ m = -1) (s y c : ℝ) :
    bendFrame m s y ≠ c • deriv (bendPath m s) y := by
  have hm0 : (m : ℝ) ≠ 0 := by rcases hm with rfl | rfl <;> norm_num
  have hρ := (arcRadius_pos y).ne'
  intro h
  rw [bendFrame, deriv_bendPath] at h
  have h0 := congrArg (fun p : ℝ × ℂ => p.1) h
  have h1 := congrArg (fun p : ℝ × ℂ => p.2.re) h
  have h2 := congrArg (fun p : ℝ × ℂ => p.2.im) h
  simp at h0 h1 h2
  have hc : c * arcRadius y = (1 - 2 * s) * arcBend y * m := by
    field_simp at h2
    linear_combination -h2
  field_simp at h0 h1
  have hW0 : arcBend y * deriv arcTurn y = 0 := mul_left_cancel₀ hm0 (by
    linear_combination -h0 - ((1 - s) * deriv arcTurn y + s * deriv (bendTurn m) y) * hc)
  have hW1 : y + arcBend y * deriv arcBend y = 0 := mul_left_cancel₀ hm0 (by
    linear_combination -h1 - ((1 - 2 * s) * deriv arcBend y) * hc)
  rcases mul_eq_zero.1 hW0 with hg | hκ
  · rw [hg, zero_mul, add_zero] at hW1
    exact one_ne_zero ((arcBend_zero).symm.trans (hW1 ▸ hg))
  · have := deriv_arcTurn_mul y
    rw [hκ, mul_zero, zero_mul] at this
    have hg : arcBend y * (1 + deriv arcBend y ^ 2) = 0 := by
      linear_combination -this + deriv arcBend y * hW1
    rcases mul_eq_zero.1 hg with hg | hg
    · rw [hg, zero_mul, add_zero] at hW1
      exact one_ne_zero ((arcBend_zero).symm.trans (hW1 ▸ hg))
    · nlinarith

/-- The nearer arc in untwisted coordinates. -/
lemma planeSpin_arcTurn (hm : m = 1 ∨ m = -1) (y : ℝ) :
    planeSpin m (arcTurn y) * arcRadius y = ⟨arcBend y, m * y⟩ := by
  obtain ⟨hc, hs⟩ := arcRadius_mul_cos_sin y
  rcases hm with rfl | rfl <;> refine Complex.ext ?_ ?_ <;> simp <;> linarith

lemma planeSpin_half_sub (hm : m = 1 ∨ m = -1) (y : ℝ) :
    planeSpin m (1 / 2 - arcTurn y) * arcRadius y = ⟨-arcBend y, m * y⟩ := by
  obtain ⟨hc, hs⟩ := arcRadius_mul_cos_sin y
  obtain ⟨h1, h2⟩ : cos (2 * π * (m * (1 / 2 - arcTurn y))) = -cos (2 * π * arcTurn y) ∧
      sin (2 * π * (m * (1 / 2 - arcTurn y))) = m * sin (2 * π * arcTurn y) := by
    rcases hm with rfl | rfl
    · rw [show 2 * π * (((1 : ℤ) : ℝ) * (1 / 2 - arcTurn y)) = π - 2 * π * arcTurn y by
        push_cast; ring, cos_pi_sub, sin_pi_sub]
      simp
    · rw [show 2 * π * (((-1 : ℤ) : ℝ) * (1 / 2 - arcTurn y)) = -(π - 2 * π * arcTurn y) by
        push_cast; ring, cos_neg, sin_neg, cos_pi_sub, sin_pi_sub]
      simp
  refine Complex.ext ?_ ?_
  · simp only [Complex.mul_re, planeSpin_re, planeSpin_im, Complex.ofReal_re, Complex.ofReal_im, h1]
    linear_combination -hc
  · simp only [Complex.mul_im, planeSpin_re, planeSpin_im, Complex.ofReal_re, Complex.ofReal_im, h2]
    linear_combination (m : ℝ) * hs

/-- The nearer arc and its normal are the start of the deformation. -/
theorem nearArc_eq_bend {a b : ℝ} (hm : m = 1 ∨ m = -1) (y : ℝ) :
    uncurry (circleTubeCoords a b m) (nearArc y) = uncurry (circleLab a b) (bendPath m 0 y) ∧
      fderiv ℝ (uncurry (circleTubeCoords a b m)) (nearArc y) (0, Complex.I) =
        fderiv ℝ (uncurry (circleLab a b)) (bendPath m 0 y) (bendFrame m 0 y) := by
  have hρ : (arcRadius y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (arcRadius_pos y).ne'
  have hp : bendPath m 0 y = (arcTurn y, planeSpin m (arcTurn y) * arcRadius y) := by
    simp [bendPath, planeSpin_arcTurn hm]
  refine ⟨by rw [hp]; rfl, ?_⟩
  rw [hp, nearArc, fderiv_circleTubeCoords_plane]
  congr 1
  have e : planeSpin m (arcTurn y) = ⟨arcBend y, m * y⟩ / arcRadius y := by
    rw [← planeSpin_arcTurn hm, mul_div_cancel_right₀ _ hρ]
  rw [e, bendFrame, deriv_bendPath]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp
    right; ring
  · simp [Complex.div_ofReal_re, Complex.div_ofReal_im]
    rcases hm with rfl | rfl <;> simp <;> field_simp <;> ring
  · simp [Complex.div_ofReal_re, Complex.div_ofReal_im]
    rcases hm with rfl | rfl <;> simp <;> field_simp

/-- The twist turns the inside of the cylinder over the circle as a shear. -/
lemma fullTwist_circleLab (k : ℤ) {a t : ℝ} {w : ℂ} (h0 : 0 < 1 + a * w.re)
    (h1 : a * w.re < 0) :
    fullTwist k (circleLab a 2 t w) =
      circleLab a 2 (t + k * smoothTransition ((1 - 2 * w.im) / 2)) w := by
  have hr : circleLab a 2 t w 0 ^ 2 + circleLab a 2 t w 1 ^ 2 = (1 + a * w.re) ^ 2 := by
    simp [circleLab]
    linear_combination (1 + a * w.re) ^ 2 * sin_sq_add_cos_sq (2 * π * t)
  rw [fullTwist, if_pos (by rw [hr]; nlinarith)]
  have hz : (circleLab a 2 t w 2 + 1) / 2 = (1 - 2 * w.im) / 2 := by simp [circleLab]; ring
  rw [hz]
  ext j
  fin_cases j <;> simp [circleLab, mul_add, cos_add, sin_add] <;> ring_nf

/-- The twisted further arc and its normal are the end of the deformation. -/
theorem fullTwist_farArc {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (hm : m = 1 ∨ m = -1) {y : ℝ}
    (hy : |y| < 1) :
    fullTwist (-m) (uncurry (circleTubeCoords a 2 m) (farArc y)) =
        uncurry (circleLab a 2) (bendPath m 1 y) ∧
      fderiv ℝ (fullTwist (-m)) (uncurry (circleTubeCoords a 2 m) (farArc y))
          (fderiv ℝ (uncurry (circleTubeCoords a 2 m)) (farArc y) (0, Complex.I)) =
        fderiv ℝ (uncurry (circleLab a 2)) (bendPath m 1 y) (bendFrame m 1 y) := by
  have hρ : (arcRadius y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (arcRadius_pos y).ne'
  have hg := arcBend_pos hy
  set q : ℝ × ℂ := (1 / 2 - arcTurn y, ⟨-arcBend y, m * y⟩) with hq
  have hfar : uncurry (circleTubeCoords a 2 m) (farArc y) = uncurry (circleLab a 2) q := by
    simp only [uncurry, circleTubeCoords, farArc, hq, planeSpin_half_sub hm]
  have hdfar : fderiv ℝ (uncurry (circleTubeCoords a 2 m)) (farArc y) (0, Complex.I) =
      fderiv ℝ (uncurry (circleLab a 2)) q
        (0, (arcRadius y)⁻¹ • ⟨-(m * y), -arcBend y⟩) := by
    rw [farArc, fderiv_circleTubeCoords_plane, planeSpin_half_sub hm]
    congr 2
    have e : planeSpin m (1 / 2 - arcTurn y) = ⟨-arcBend y, m * y⟩ / arcRadius y := by
      rw [← planeSpin_half_sub hm, mul_div_cancel_right₀ _ hρ]
    rw [e]
    refine Complex.ext ?_ ?_ <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im] <;> ring
  set S : ℝ := (1 - 2 * (m * y)) / 2 with hS
  set Sh : ℝ × ℂ → ℝ × ℂ := fun p =>
    (p.1 + ((-m : ℤ) : ℝ) * smoothTransition ((1 - 2 * p.2.im) / 2), p.2)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, bendPath m 1 y = ((Sh q).1 + k, (Sh q).2) := by
    have hl : (bendPath m 1 y).2 = (Sh q).2 :=
      Complex.ext (by simp [bendPath, Sh, hq]; ring) (by simp [bendPath, Sh, hq])
    rcases hm with rfl | rfl
    · exact ⟨0, Prod.ext (by simp [bendPath, bendTurn, Sh, hq]; ring) hl⟩
    · exact ⟨-1, Prod.ext (by simp [bendPath, bendTurn, Sh, hq]; ring) hl⟩
  have hev : fullTwist (-m) ∘ uncurry (circleLab a 2) =ᶠ[𝓝 q] uncurry (circleLab a 2) ∘ Sh := by
    have hc : Continuous fun p : ℝ × ℂ => a * p.2.re :=
      continuous_const.mul (Complex.continuous_re.comp continuous_snd)
    have hgr : a * arcBend y < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right ha.le (arcBend_le_one y)) ha1
    filter_upwards [(isOpen_Ioo (a := (-1 : ℝ)) (b := 0)).preimage hc |>.mem_nhds
      (show q ∈ _ from ⟨by simp [hq]; linarith, by simp [hq]; positivity⟩)] with p hp
    exact fullTwist_circleLab (-m) (by linarith [hp.1]) hp.2
  refine ⟨by rw [hfar, hk]; exact hev.eq_of_nhds.trans (circleLab_add_int _ k _).symm, ?_⟩
  rw [hfar, hdfar]
  set v : ℝ × ℂ := (0, (arcRadius y)⁻¹ • ⟨-(m * y), -arcBend y⟩)
  have hwall : uncurry (circleLab a 2) q ∉ twistWall := fun h => by
    have := h.1
    simp [uncurry, circleLab, hq] at this
    have h2 : (1 - a * arcBend y) ^ 2 = 1 := by
      linear_combination this - (1 - a * arcBend y) ^ 2 *
        sin_sq_add_cos_sq (2 * π * (2⁻¹ - arcTurn y))
    nlinarith [mul_pos ha hg, lt_of_le_of_lt (mul_le_of_le_one_right ha.le (arcBend_le_one y)) ha1]
  have hl : HasDerivAt (fun r : ℝ => q + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have hi : HasDerivAt (fun r : ℝ => (1 - 2 * (q + r • v).2.im) / 2) (-v.2.im) 0 := by
    have h := ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hl).const_mul 2
    refine (((h.const_sub 1).div_const 2).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun r => rfl)
    show -(2 * v.2.im) / 2 = -v.2.im
    ring
  have hSh : HasDerivAt (Sh ∘ fun r : ℝ => q + r • v)
      (m * deriv smoothTransition S * v.2.im, v.2) 0 := by
    have hT : HasDerivAt smoothTransition (deriv smoothTransition S)
        ((1 - 2 * (q + (0 : ℝ) • v).2.im) / 2) := by
      simpa [hq, hS] using
        ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero S).hasDerivAt
    have h := (((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl).add
      ((hT.comp (0 : ℝ) hi).const_mul ((-m : ℤ) : ℝ))).prodMk
        ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl)
    refine h.congr_deriv (Prod.ext ?_ rfl)
    simp [v]
    ring
  have hA := (((contDiffAt_fullTwist (-m) hwall).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (((contDiff_circleLab (a := a) (b := 2)).differentiable
        (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
          (by simp only [zero_smul, add_zero]))
      (by simp only [comp_apply, zero_smul, add_zero]))
  have hB := ((contDiff_circleLab (a := a) (b := 2)).differentiable
    (by simp) (Sh q)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hSh (by simp)
  have hl0 : Tendsto (fun r : ℝ => q + r • v) (𝓝 0) (𝓝 q) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _
      (show q + (0 : ℝ) • v = q by rw [zero_smul, add_zero])
  rw [((hA.congr_of_eventuallyEq (hev.comp_tendsto hl0).symm).unique hB), hk]
  have hbt : deriv (bendTurn m) y = -deriv arcTurn y + deriv smoothTransition S := by
    have hT : HasDerivAt smoothTransition (deriv smoothTransition S) ((1 - 2 * m * y) / 2) := by
      simpa [hS, mul_assoc] using
        ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero S).hasDerivAt
    have h := (((hasDerivAt_const y (1 / 2 : ℝ)).sub
      (contDiff_arcTurn.differentiable (by simp) y).hasDerivAt).sub
        ((hT.comp y ((((hasDerivAt_id y).const_mul (2 * (m : ℝ))).const_sub 1).div_const
          2)).const_mul (m : ℝ))).add_const (((m : ℝ) - 1) / 2)
    refine (h : HasDerivAt (bendTurn m) _ y).deriv.trans ?_
    rcases hm with rfl | rfl <;> simp
  have hw : bendFrame m 1 y = (m * deriv smoothTransition S * v.2.im, v.2) := by
    rw [bendFrame, deriv_bendPath, hbt]
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [v] <;>
      (rcases hm with rfl | rfl <;> simp <;> ring)
  rw [hw, fderiv_circleLab, fderiv_circleLab,
    show 2 * π * ((Sh q).1 + k) = 2 * π * (Sh q).1 + k * (2 * π) by ring,
    cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

end Canon
