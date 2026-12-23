/-
A map of the cylinder, given by a formula from the ends of a tangle, that brings them to places
which depend on their order alone.
-/
import Canon.Lemmas.RefinedNotions.BalancedTangle.Push
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Bringing the ends of a tangle to standard places

Let `ℓ z = re z + θ im z`. If the values of `ℓ` at the ends of a tangle keep a distance `δ` in each
of the two end discs, the smoothed count of the ends with smaller value takes each end to a place
that depends only on how many ends precede it.

## Main definitions and results

* `RefinedNotions.BalancedTangle.slide`: the map, with a parameter from the identity.
* `RefinedNotions.BalancedTangle.contDiff_slide`: it is smooth in all its data.
* `RefinedNotions.BalancedTangle.slide_inj`, `RefinedNotions.BalancedTangle.fderiv_slide_ne`: it is
  injective on the levels, except at its end on the end discs, and an immersion inside.
-/

open Set Metric Knot
open scoped ContDiff

noncomputable section

namespace RefinedNotions.BalancedTangle

variable {n c : ℕ}

/-- The linear function by which the ends are ordered. -/
def tilt (θ : ℝ) (z : ℂ) : ℝ := z.re + θ * z.im

/-- The smoothed number of the ends with a smaller value of `tilt`, at the height `t` between the
two end discs, scaled to be small. -/
def rank (e : Fin n × Bool → ℂ × ℝ) (θ δ t x : ℝ) : ℝ :=
  (∑ k, ((1 - (e k).2) * (1 - t) + (e k).2 * t) *
    Real.smoothTransition ((x - tilt θ (e k).1) / δ)) / (8 * (n + 1))

/-- The real part of the map, `s` being the time from the identity. -/
def slideRe (e : Fin n × Bool → ℂ × ℝ) (θ δ s : ℝ) (p : ℂ × ℝ) : ℝ :=
  (1 - s) * p.1.re + s * (p.2 * (1 - p.2) / 4 * tilt θ p.1 +
    (1 - p.2 * (1 - p.2)) * rank e θ δ p.2 (tilt θ p.1))

/-- The imaginary part of the map. -/
def slideIm (s : ℝ) (p : ℂ × ℝ) : ℝ := (1 - s + s * (p.2 * (1 - p.2) / 4)) * p.1.im

/-- **The map of the levels that brings the ends to standard places.** -/
def slide (e : Fin n × Bool → ℂ × ℝ) (θ δ s : ℝ) (p : ℂ × ℝ) : ℂ :=
  slideRe e θ δ s p + slideIm s p * Complex.I

@[simp]
theorem slide_re (e : Fin n × Bool → ℂ × ℝ) (θ δ s : ℝ) (p : ℂ × ℝ) :
    (slide e θ δ s p).re = slideRe e θ δ s p := by
  simp [slide]

@[simp]
theorem slide_im (e : Fin n × Bool → ℂ × ℝ) (θ δ s : ℝ) (p : ℂ × ℝ) :
    (slide e θ δ s p).im = slideIm s p := by
  simp [slide]

/-- At the beginning the map is the identity. -/
theorem slide_zero (e : Fin n × Bool → ℂ × ℝ) (θ δ : ℝ) (p : ℂ × ℝ) : slide e θ δ 0 p = p.1 :=
  Complex.ext (by simp [slideRe]) (by simp [slideIm])

/-- The map is smooth in all its data. -/
theorem contDiff_slide {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : Fin n × Bool → E → ℂ × ℝ} (he : ∀ k, ContDiff ℝ ∞ (e k)) {θ δ s : E → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hδ : ContDiff ℝ ∞ δ) (hδ0 : ∀ u, δ u ≠ 0) (hs : ContDiff ℝ ∞ s)
    {a : E → ℂ × ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ fun u => slide (fun k => e k u) (θ u) (δ u) (s u) (a u) := by
  have hre : ∀ {f : E → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun u => (f u).re :=
    fun h => Complex.reCLM.contDiff.comp h
  have him : ∀ {f : E → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun u => (f u).im :=
    fun h => Complex.imCLM.contDiff.comp h
  have ht : ∀ {f : E → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun u => tilt (θ u) (f u) :=
    fun h => (hre h).add (hθ.mul (him h))
  have h1 := contDiff_fst.comp ha
  have h2 := contDiff_snd.comp ha
  have hr : ContDiff ℝ ∞ fun u =>
      rank (fun k => e k u) (θ u) (δ u) (a u).2 (tilt (θ u) (a u).1) := by
    refine ContDiff.div_const (ContDiff.sum fun k _ => ContDiff.mul ?_ ?_) _
    · have := contDiff_snd.comp (he k)
      exact ((contDiff_const.sub this).mul (contDiff_const.sub h2)).add (this.mul h2)
    · exact Real.smoothTransition.contDiff.comp
        (((ht h1).sub (ht (contDiff_fst.comp (he k)))).div hδ hδ0)
  have hm : ContDiff ℝ ∞ fun u => (a u).2 * (1 - (a u).2) := h2.mul (contDiff_const.sub h2)
  refine (Complex.ofRealCLM.contDiff.comp ?_).add
    ((Complex.ofRealCLM.contDiff.comp ?_).mul contDiff_const)
  · exact ((contDiff_const.sub hs).mul (hre h1)).add
      (hs.mul (((hm.div_const 4).mul (ht h1)).add ((contDiff_const.sub hm).mul hr)))
  · exact ((contDiff_const.sub hs).add (hs.mul (hm.div_const 4))).mul (him h1)

section Bounds

variable {e : Fin n × Bool → ℂ × ℝ} {θ δ s t : ℝ}

/-- The weights of the ends are between `0` and `1`. -/
theorem weight_mem (he : ∀ k, (e k).2 = 0 ∨ (e k).2 = 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (k : Fin n × Bool) : (1 - (e k).2) * (1 - t) + (e k).2 * t ∈ Icc (0 : ℝ) 1 := by
  rcases he k with h | h <;> rw [h] <;> constructor <;> nlinarith [ht.1, ht.2]

/-- The smoothed number of ends is monotone. -/
theorem monotone_rank (he : ∀ k, (e k).2 = 0 ∨ (e k).2 = 1) (hδ : 0 < δ)
    (ht : t ∈ Icc (0 : ℝ) 1) : Monotone (rank e θ δ t) := fun x y hxy => by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone ?_) (weight_mem he ht k).1)
    (by positivity)
  exact div_le_div_of_nonneg_right (by linarith) hδ.le

/-- The smoothed number of ends is small. -/
theorem rank_mem (he : ∀ k, (e k).2 = 0 ∨ (e k).2 = 1) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    rank e θ δ t x ∈ Icc (0 : ℝ) (1 / 4) := by
  have hn : (0 : ℝ) < 8 * (n + 1) := by positivity
  have h0 : ∀ k, 0 ≤ ((1 - (e k).2) * (1 - t) + (e k).2 * t) *
      Real.smoothTransition ((x - tilt θ (e k).1) / δ) := fun k =>
    mul_nonneg (weight_mem he ht k).1 (Real.smoothTransition.nonneg _)
  refine ⟨div_nonneg (Finset.sum_nonneg fun k _ => h0 k) hn.le, (div_le_iff₀ hn).2 ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ => mul_le_one₀ (weight_mem he ht k).2
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans ?_
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
    mul_one]
  push_cast
  linarith

/-- The map keeps the open disc. -/
theorem norm_slide_lt (he : ∀ k, (e k).2 = 0 ∨ (e k).2 = 1) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) {p : ℂ × ℝ} (hp : ‖p.1‖ < 1) (hp2 : p.2 ∈ Icc (0 : ℝ) 1) :
    ‖slide e θ δ s p‖ < 1 := by
  have h1 : ‖slide e θ δ 1 p‖ < 1 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have hre := abs_le.1 ((Complex.abs_re_le_norm p.1).trans hp.le)
    have him := abs_le.1 ((Complex.abs_im_le_norm p.1).trans hp.le)
    obtain ⟨hr0, hr1⟩ := rank_mem (θ := θ) (δ := δ) he hp2 (tilt θ p.1)
    have hm0 : 0 ≤ p.2 * (1 - p.2) := mul_nonneg hp2.1 (by linarith [hp2.2])
    have hm1 : p.2 * (1 - p.2) ≤ 1 / 4 := by nlinarith [sq_nonneg (p.2 - 1 / 2)]
    have hl : |tilt θ p.1| ≤ 2 := abs_le.2 ⟨by
      unfold tilt; nlinarith [hθ.1, hθ.2, hre.1, him.1], by
      unfold tilt; nlinarith [hθ.1, hθ.2, hre.2, him.2]⟩
    rw [slide_re, slide_im, slideRe, slideIm]
    have e1 : |(1 - 1) * p.1.re + 1 * (p.2 * (1 - p.2) / 4 * tilt θ p.1 +
        (1 - p.2 * (1 - p.2)) * rank e θ δ p.2 (tilt θ p.1))| ≤ 1 / 8 + 1 / 4 := by
      rw [sub_self, zero_mul, zero_add, one_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (by positivity)]
        nlinarith [abs_nonneg (tilt θ p.1)]
      · rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hr0]
        nlinarith
    have e2 : |(1 - 1 + 1 * (p.2 * (1 - p.2) / 4)) * p.1.im| ≤ 1 / 16 := by
      rw [sub_self, zero_add, one_mul, abs_mul, abs_of_nonneg (by positivity)]
      nlinarith [abs_nonneg p.1.im, (Complex.abs_im_le_norm p.1).trans hp.le]
    linarith
  have e : slide e θ δ s p = (1 - s) • p.1 + s • slide e θ δ 1 p := Complex.ext
    (by simp [slideRe]) (by simp [slideIm]; ring)
  rw [← mem_ball_zero_iff, e]
  exact convex_ball (0 : ℂ) 1 (mem_ball_zero_iff.2 hp) (mem_ball_zero_iff.2 h1)
    (by linarith [hs.2]) hs.1 (by ring)

/-- The factor of the levels is positive, unless the map is at its end and the level is an end
disc. -/
theorem factor_pos (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : s < 1 ∨ t ∈ Ioo (0 : ℝ) 1) : 0 < 1 - s + s * (t * (1 - t) / 4) := by
  have hm : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  rcases h with h | h
  · nlinarith [mul_nonneg hs.1 hm]
  · have : 0 < t * (1 - t) := mul_pos h.1 (by linarith [h.2])
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0]; norm_num
    · nlinarith [mul_pos h0 this, hs.2]

/-- On a horizontal line the real part is linear up to a monotone function. -/
theorem slideRe_add (p : ℂ × ℝ) (r : ℝ) : slideRe e θ δ s (p.1 + r, p.2) =
    slideRe e θ δ s p + (1 - s + s * (p.2 * (1 - p.2) / 4)) * r +
      s * (1 - p.2 * (1 - p.2)) *
        (rank e θ δ p.2 (tilt θ p.1 + r) - rank e θ δ p.2 (tilt θ p.1)) := by
  have : tilt θ (p.1 + r) = tilt θ p.1 + r := by simp [tilt]; ring
  simp only [slideRe, this, Complex.add_re, Complex.ofReal_re]
  ring

/-- Away from the end discs, or before its end, the map is injective on the levels. -/
theorem slide_inj (he : ∀ k, (e k).2 = 0 ∨ (e k).2 = 1) (hδ : 0 < δ) (hs : s ∈ Icc (0 : ℝ) 1)
    {p q : ℂ × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 1) (h : s < 1 ∨ p.2 ∈ Ioo (0 : ℝ) 1) (h2 : p.2 = q.2)
    (hpq : slide e θ δ s p = slide e θ δ s q) : p = q := by
  have ha := factor_pos hs hp h
  have him : p.1.im = q.1.im := by
    have := congrArg Complex.im hpq
    rw [slide_im, slide_im, slideIm, slideIm, ← h2] at this
    exact mul_left_cancel₀ ha.ne' this
  have hre := congrArg Complex.re hpq
  rw [slide_re, slide_re] at hre
  have hm : 0 ≤ 1 - p.2 * (1 - p.2) := by nlinarith [hp.1, hp.2]
  have key : ∀ {p q : ℂ × ℝ}, p.2 ∈ Icc (0 : ℝ) 1 → 0 < 1 - s + s * (p.2 * (1 - p.2) / 4) →
      p.2 = q.2 → p.1.im = q.1.im → slideRe e θ δ s p = slideRe e θ δ s q →
        ¬ p.1.re < q.1.re := fun {p q} hp ha h2 him hre hlt => by
    have hq : q = (p.1 + ((q.1.re - p.1.re : ℝ) : ℂ), p.2) :=
      Prod.ext (Complex.ext (by simp) (by simp [him])) h2.symm
    have hr := sub_pos.2 hlt
    rw [hq, slideRe_add] at hre
    have h3 := monotone_rank (θ := θ) he hδ hp
      (le_add_of_nonneg_right hr.le : tilt θ p.1 ≤ tilt θ p.1 + (q.1.re - p.1.re))
    have h4 : 0 ≤ s * (1 - p.2 * (1 - p.2)) := mul_nonneg hs.1 (by nlinarith [hp.1, hp.2])
    nlinarith [mul_nonneg h4 (sub_nonneg.2 h3), mul_pos ha hr]
  refine Prod.ext (Complex.ext (le_antisymm (not_lt.1 ?_) (not_lt.1 ?_)) him) h2
  · exact key (h2 ▸ hp) (h2 ▸ ha) h2.symm him.symm hre.symm
  · exact key hp ha h2 him hre

/-- In the open cylinder the map loses no horizontal vector. -/
theorem fderiv_slide_ne (he : ∀ k, (e k).2 = 0 ∨ (e k).2 = 1) (hδ : 0 < δ)
    (hs : s ∈ Icc (0 : ℝ) 1) {p : ℂ × ℝ} (hp : p.2 ∈ Ioo (0 : ℝ) 1) {v : ℂ}
    (hv : fderiv ℝ (slide e θ δ s) p (v, 0) = 0) : v = 0 := by
  have hp' := Ioo_subset_Icc_self hp
  have ha := factor_pos hs hp' (Or.inr hp)
  have hsm : ContDiff ℝ ∞ (slide e θ δ s) := contDiff_slide (e := fun k _ => e k)
    (fun _ => contDiff_const) contDiff_const contDiff_const (fun _ => hδ.ne') contDiff_const
    contDiff_id
  have hline : ∀ v : ℂ, HasDerivAt (fun τ : ℝ => slide e θ δ s (p.1 + τ • v, p.2))
      (fderiv ℝ (slide e θ δ s) p (v, 0)) 0 := fun v => by
    have h1 : HasDerivAt (fun τ : ℝ => (p.1 + τ • v, p.2)) (v, 0) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p.1
      rw [one_smul] at this
      exact this.prodMk (hasDerivAt_const _ _)
    exact (hsm.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
  have him : v.im = 0 := by
    have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hline v)
    have h2 : HasDerivAt (fun τ : ℝ => (1 - s + s * (p.2 * (1 - p.2) / 4)) * (p.1.im + τ * v.im))
        ((1 - s + s * (p.2 * (1 - p.2) / 4)) * v.im) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.im).const_add p.1.im).const_mul
        (1 - s + s * (p.2 * (1 - p.2) / 4))
    have h3 := h2.unique (h1.congr_of_eventuallyEq (.of_forall fun τ => by simp [slideIm]))
    rw [hv, map_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_left ha.ne'
  have key : ∀ r : ℝ, fderiv ℝ (slide e θ δ s) p ((r : ℂ), 0) = 0 → ¬ 0 < r := fun r hr h0 => by
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hline r)
    rw [hr, map_zero] at h1
    have h2 : HasDerivAt (fun τ : ℝ => s * (1 - p.2 * (1 - p.2)) *
        (rank e θ δ p.2 (tilt θ p.1 + τ * r) - rank e θ δ p.2 (tilt θ p.1)))
        (0 - (1 - s + s * (p.2 * (1 - p.2) / 4)) * r) 0 := by
      have h3 : HasDerivAt (fun τ : ℝ => slideRe e θ δ s p +
          (1 - s + s * (p.2 * (1 - p.2) / 4)) * (τ * r))
          ((1 - s + s * (p.2 * (1 - p.2) / 4)) * r) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const r).const_mul
          (1 - s + s * (p.2 * (1 - p.2) / 4))).const_add (slideRe e θ δ s p)
      refine (h1.sub h3).congr_of_eventuallyEq (.of_forall fun τ => ?_)
      have h4 := slideRe_add (e := e) (θ := θ) (δ := δ) (s := s) p (τ * r)
      push_cast at h4
      simp [h4]
    have h5 : Monotone fun τ : ℝ => s * (1 - p.2 * (1 - p.2)) *
        (rank e θ δ p.2 (tilt θ p.1 + τ * r) - rank e θ δ p.2 (tilt θ p.1)) := fun x y hxy =>
      mul_le_mul_of_nonneg_left (sub_le_sub_right (monotone_rank he hδ hp'
        (by nlinarith)) _) (mul_nonneg hs.1 (by nlinarith [hp.1, hp.2]))
    have h6 := h5.deriv_nonneg (x := 0)
    rw [h2.deriv] at h6
    nlinarith [mul_pos ha h0]
  have hre : (v.re : ℂ) = v := Complex.ext (by simp) (by simp [him])
  refine Complex.ext (le_antisymm (not_lt.1 (key _ (by rw [hre, hv]))) (not_lt.1 fun h => ?_)) him
  refine key (-v.re) ?_ (neg_pos.2 h)
  rw [Complex.ofReal_neg, hre, show (-v, (0 : ℝ)) = -(v, 0) by simp, map_neg, hv, neg_zero]

end Bounds

end RefinedNotions.BalancedTangle
