/-
The normal form at boundary zeros of sector type on a half annulus.
-/
import Canon.Lemmas.RiemannSurface.SectorLogarithm

/-!
# Sector zeros on a half annulus

On a half annulus the two intervals of the axis may carry different constant arguments.  Their
difference is taken up by a multiple of the upper logarithm, and what is left continues to a
holomorphic function on the annulus that commutes with conjugation.

## Main result

* `SectorPuncture.exists_eq_exp_annulus`.
-/

open Set Filter Metric Complex
open scoped ComplexConjugate Real Topology

noncomputable section

namespace SectorPuncture

/-- The open annulus about the origin. -/
def annulus (r₁ r₂ : ℝ) : Set ℂ :=
  {z | r₁ < ‖z‖ ∧ ‖z‖ < r₂}

theorem isOpen_annulus (r₁ r₂ : ℝ) : IsOpen (annulus r₁ r₂) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem conj_mem_annulus {r₁ r₂ : ℝ} {z : ℂ} (hz : z ∈ annulus r₁ r₂) :
    conj z ∈ annulus r₁ r₂ := by
  simpa [annulus] using hz

/-- A nonvanishing continuous function on a half annulus has a continuous logarithm. -/
theorem exists_log_annulus {r₁ r₂ : ℝ} (hr : 0 < r₁) (F : ℂ → ℂ)
    (hF : ContinuousOn F (annulus r₁ r₂ ∩ {z | 0 ≤ z.im}))
    (h0 : ∀ z ∈ annulus r₁ r₂ ∩ {z : ℂ | 0 ≤ z.im}, F z ≠ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L (annulus r₁ r₂ ∩ {z | 0 ≤ z.im}) ∧
      ∀ z ∈ annulus r₁ r₂ ∩ {z : ℂ | 0 ≤ z.im}, exp (L z) = F z := by
  set T : Set ℂ := {w | (Real.log r₁ < w.re ∧ w.re < Real.log r₂) ∧ 0 ≤ w.im ∧ w.im ≤ π}
  have hTc : Convex ℝ T :=
    ((convex_halfSpace_gt Complex.reLm.isLinear _).inter
      (convex_halfSpace_lt Complex.reLm.isLinear _)).inter
      ((convex_halfSpace_ge Complex.imLm.isLinear _).inter
        (convex_halfSpace_le Complex.imLm.isLinear _))
  rcases le_or_gt r₂ r₁ with h | h
  · exact ⟨0, continuousOn_const, fun z hz => absurd (hz.1.1.trans hz.1.2) (not_lt.2 h)⟩
  have hexp : MapsTo exp T (annulus r₁ r₂ ∩ {z | 0 ≤ z.im}) := fun w hw => by
    refine ⟨⟨?_, ?_⟩, show (0 : ℝ) ≤ _ from ?_⟩
    · rw [norm_exp, ← Real.exp_log hr]
      exact Real.exp_lt_exp.2 hw.1.1
    · rw [norm_exp, ← Real.exp_log (hr.trans h)]
      exact Real.exp_lt_exp.2 hw.1.2
    · rw [exp_im]
      exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hw.2.1 hw.2.2)
  obtain ⟨L, hL, hLe⟩ := exists_log_of_convex hTc (F ∘ exp)
    (hF.comp continuous_exp.continuousOn hexp) fun w hw => h0 _ (hexp hw)
  have hup : MapsTo upperLog (annulus r₁ r₂ ∩ {z | 0 ≤ z.im}) T := fun z hz =>
    ⟨by rw [upperLog_re]
        exact ⟨Real.log_lt_log hr hz.1.1, Real.log_lt_log (hr.trans hz.1.1) hz.1.2⟩,
      upperLog_im_mem hz.2⟩
  have hne : ∀ z ∈ annulus r₁ r₂, z ≠ 0 := fun z hz => norm_pos_iff.1 (hr.trans hz.1)
  exact ⟨L ∘ upperLog, hL.comp (fun z hz =>
      (differentiableAt_upperLog hz.2 (hne z hz.1)).continuousAt.continuousWithinAt) hup,
    fun z hz => (hLe _ (hup hz)).trans (congrArg F (exp_upperLog (hne z hz.1)))⟩

/-- **The normal form on a half annulus.** -/
theorem exists_eq_exp_annulus {f : ℂ → ℂ} {r₁ r₂ : ℝ} (hr : 0 < r₁) {Q : Finset ℝ}
    {a κ : ℝ → ℝ} {Φ : Set ℝ} (hΦ : Φ.Countable)
    (hf : ContinuousOn f (annulus r₁ r₂ ∩ {z | 0 ≤ z.im}))
    (hd : DifferentiableOn ℂ f (annulus r₁ r₂ ∩ {z | 0 < z.im}))
    (hne : ∀ z ∈ annulus r₁ r₂ ∩ {z : ℂ | 0 ≤ z.im}, (∀ q ∈ Q, z ≠ q) → f z ≠ 0)
    (hz : ∀ q ∈ Q, IsSectorZero f q (a q) (κ q))
    (hray : ∀ x : ℝ, r₁ < |x| → |x| < r₂ → x ∉ Q →
      ∃ t ∈ Φ, f x = (‖f x‖ : ℂ) * exp ((t : ℂ) * I)) :
    ∃ (θ c : ℝ) (g : ℂ → ℂ), DifferentiableOn ℂ g (annulus r₁ r₂) ∧
      (∀ z ∈ annulus r₁ r₂, g (conj z) = conj (g z)) ∧
      ∀ z ∈ annulus r₁ r₂ ∩ {z : ℂ | 0 ≤ z.im}, (∀ q ∈ Q, z ≠ q) →
        f z = exp ((θ : ℂ) * I + (∑ q ∈ Q, κ q * upperLog (z - q)) + c * upperLog z + g z) := by
  obtain ⟨L, hLc, hLd, hLe⟩ :=
    exists_log_sum (isOpen_annulus r₁ r₂) (exists_log_annulus hr) hf hd hne hz
  have hside : ∀ s : Set ℝ, IsPreconnected s → (∀ x ∈ s, r₁ < |x| ∧ |x| < r₂) →
      ∀ x ∈ s, ∀ y ∈ s, (L x).im = (L y).im := fun s hs hsub x hx y hy => by
    have hm : ∀ x ∈ s, (x : ℂ) ∈ annulus r₁ r₂ ∩ {z | 0 ≤ z.im} := fun x hx =>
      ⟨by simpa [annulus] using hsub x hx, show (0 : ℝ) ≤ (x : ℂ).im by simp⟩
    exact im_eq_of_isPreconnected hΦ hs (hLc.comp (by fun_prop) hm)
      (fun z hzs hzQ => hLe _ (hm z hzs) fun q hq e => hzQ (ofReal_injective e ▸ hq))
      (fun z hzs => hray z (hsub z hzs).1 (hsub z hzs).2) hx hy
  set x₀ := (r₁ + r₂) / 2 with hx₀
  set θ := (L (x₀ : ℝ)).im with hθ
  set c := ((L ((-x₀ : ℝ) : ℂ)).im - θ) / π with hc
  have hne0 : ∀ z ∈ annulus r₁ r₂, z ≠ 0 := fun z hz => norm_pos_iff.1 (hr.trans hz.1)
  have hlog : ContinuousOn upperLog (annulus r₁ r₂ ∩ {z | 0 ≤ z.im}) := fun z hz =>
    (differentiableAt_upperLog hz.2 (hne0 z hz.1)).continuousAt.continuousWithinAt
  obtain ⟨g, hgd, hge, hgs⟩ := exists_differentiableOn_eqOn_conj_symm
    (f := fun z => L z - (θ : ℂ) * I - c * upperLog z) (isOpen_annulus r₁ r₂)
    (fun z hz => conj_mem_annulus hz) ((hLc.sub continuousOn_const).sub (continuousOn_const.mul hlog))
    ((hLd.sub_const _).sub fun z hz => ((differentiableAt_upperLog (le_of_lt hz.2)
      (hne0 z hz.1)).const_mul _).differentiableWithinAt)
    fun z hz him => by
      have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
      obtain ⟨h1, h2⟩ : r₁ < |z.re| ∧ |z.re| < r₂ := by
        rw [hz'] at hz
        simpa [annulus] using hz
      rw [hz', sub_im, sub_im, im_ofReal_mul, im_ofReal_mul, I_im, mul_one]
      rcases lt_or_gt_of_ne (show z.re ≠ 0 from fun e => by simp [e] at h1; linarith) with hneg | hpos
      · rw [upperLog_im_of_neg (by simp) (by simpa using hneg), hside (Ioo (-r₂) (-r₁))
          isPreconnected_Ioo (fun x hx => by
            rw [abs_of_neg (by linarith [hx.2])]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩)
          z.re (by rw [abs_of_neg hneg] at h1 h2; exact ⟨by linarith, by linarith⟩) (-x₀)
          ⟨by linarith, by linarith⟩, hc, hθ]
        field_simp
        ring
      · rw [upperLog_im_of_pos (by simp) (by simpa using hpos), hside (Ioo r₁ r₂)
          isPreconnected_Ioo (fun x hx => by
            rw [abs_of_pos (hr.trans hx.1)]; exact hx)
          z.re (by rw [abs_of_pos hpos] at h1 h2; exact ⟨h1, h2⟩) x₀ ⟨by linarith, by linarith⟩, hθ]
        ring
  refine ⟨θ, c, g, hgd, hgs, fun z hz hzQ => ?_⟩
  rw [hLe z hz hzQ, hge hz]
  congr 1
  ring

end SectorPuncture
