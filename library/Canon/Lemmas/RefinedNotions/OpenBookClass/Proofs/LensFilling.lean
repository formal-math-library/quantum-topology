/-
The lens between a radius and a longitude is filled by one disc.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.LensDisc
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.BandDisc

/-!
# The disc of a lens

The region between a graph and a line is a closed disc: the chords of the unit disc go to the levels
of the region.  So the lens between a radius and the longitude that winds forth and back is filled
by one holomorphic disc, which has a holomorphic inverse.

## Main definition

* `RefinedNotions.OpenBookClass.lensPoint`: the unit disc spread over the region.

## Main results

* `RefinedNotions.OpenBookClass.image_lensPoint`: its image.
* `RefinedNotions.OpenBookClass.exists_lensDisc`: the disc of the lens and its inverse.
-/

open Set Metric Complex Filter Topology FloerAnalysis.Surgery
open scoped Manifold Real

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- The closed unit disc spread over the region between the graph of `g` over `[t₀, t₁]` and the
line at `l`: the chord at a height goes to the level at the height. -/
def lensPoint (g : ℝ → ℝ) (t₀ t₁ l : ℝ) (z : ℂ) : ℝ × ℝ :=
  ((g ((t₀ + t₁) / 2 + (t₁ - t₀) / 2 * z.im) + l) / 2 +
    (l - g ((t₀ + t₁) / 2 + (t₁ - t₀) / 2 * z.im)) / 2 * (z.re / √(1 - z.im ^ 2)),
    (t₀ + t₁) / 2 + (t₁ - t₀) / 2 * z.im)

section Lens

variable {g : ℝ → ℝ} {t₀ t₁ l : ℝ} {z : ℂ}

/-- The square of the norm. -/
theorem re_sq_add_im_sq (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply]
  ring

/-- The part of a chord is at most one. -/
theorem abs_div_sqrt_le (hz : ‖z‖ ≤ 1) : |z.re / √(1 - z.im ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_one_of_le₀ (Real.abs_le_sqrt (by nlinarith [re_sq_add_im_sq z, norm_nonneg z]))
    (Real.sqrt_nonneg _)

/-- At the ends of the interval the level is a point. -/
theorem lensLevel_eq (h0 : g t₀ = l) (h1 : g t₁ = l) {y : ℝ} (hy : |y| = 1) :
    g ((t₀ + t₁) / 2 + (t₁ - t₀) / 2 * y) = l := by
  rcases (abs_eq zero_le_one).1 hy with rfl | rfl
  · rw [show (t₀ + t₁) / 2 + (t₁ - t₀) / 2 * 1 = t₁ by ring, h1]
  · rw [show (t₀ + t₁) / 2 + (t₁ - t₀) / 2 * -1 = t₀ by ring, h0]

/-- The map is continuous on the closed disc. -/
theorem continuousOn_lensPoint (hg : Continuous g) (h0 : g t₀ = l) (h1 : g t₁ = l) :
    ContinuousOn (lensPoint g t₀ t₁ l) (closedBall 0 1) := by
  have ht : Continuous fun z : ℂ => (t₀ + t₁) / 2 + (t₁ - t₀) / 2 * z.im := by fun_prop
  have hgt := hg.comp ht
  refine ((((hgt.add continuous_const).div_const 2).continuousOn).add fun z hz => ?_).prodMk
    ht.continuousOn
  have hh : Continuous fun z : ℂ => (l - g ((t₀ + t₁) / 2 + (t₁ - t₀) / 2 * z.im)) / 2 :=
    (continuous_const.sub hgt).div_const 2
  rcases ((abs_im_le_norm z).trans (mem_closedBall_zero_iff.1 hz)).lt_or_eq with hy | hy
  · have hy' := (sq_lt_one_iff_abs_lt_one _).2 hy
    exact (hh.continuousAt.mul (continuous_re.continuousAt.div (by fun_prop)
      (Real.sqrt_pos.2 (by linarith)).ne')).continuousWithinAt
  · have h3 := (hh.continuousWithinAt (s := closedBall (0 : ℂ) 1) (x := z)).norm
    rw [ContinuousWithinAt, lensLevel_eq h0 h1 hy, sub_self, zero_div, norm_zero] at h3
    rw [ContinuousWithinAt, lensLevel_eq h0 h1 hy, sub_self, zero_div, zero_mul]
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_div_sqrt_le (mem_closedBall_zero_iff.1 hw))

/-- The right half of the circle goes to the line, the left half to the graph. -/
theorem lensPoint_sphere (h0 : g t₀ = l) (h1 : g t₁ = l) (hz : z ∈ sphere (0 : ℂ) 1) :
    (0 ≤ z.re → (lensPoint g t₀ t₁ l z).1 = l) ∧
      (z.re ≤ 0 → (lensPoint g t₀ t₁ l z).1 = g (lensPoint g t₀ t₁ l z).2) := by
  have h := re_sq_add_im_sq z
  rw [mem_sphere_zero_iff_norm.1 hz] at h
  have hs : √(1 - z.im ^ 2) = |z.re| := by rw [← Real.sqrt_sq_eq_abs]; congr 1; linarith
  simp only [lensPoint, hs]
  rcases lt_trichotomy z.re 0 with hr | hr | hr
  · rw [abs_of_neg hr, div_neg, div_self hr.ne]
    exact ⟨fun h => absurd h hr.not_ge, fun _ => by ring⟩
  · rw [lensLevel_eq h0 h1 (y := z.im) (by
      rw [← abs_one (α := ℝ), ← sq_eq_sq_iff_abs_eq_abs]; nlinarith)]
    simp
  · rw [abs_of_pos hr, div_self hr.ne']
    exact ⟨fun _ => by ring, fun h => absurd h hr.not_ge⟩

variable (ht : t₀ < t₁) (hlt : ∀ t ∈ Ioo t₀ t₁, g t < l)
include ht hlt

/-- The open disc goes to the open region. -/
theorem lensPoint_ball (hz : ‖z‖ < 1) :
    (lensPoint g t₀ t₁ l z).2 ∈ Ioo t₀ t₁ ∧
      g (lensPoint g t₀ t₁ l z).2 < (lensPoint g t₀ t₁ l z).1 ∧ (lensPoint g t₀ t₁ l z).1 < l := by
  have h := re_sq_add_im_sq z
  have hy := abs_lt.1 ((abs_im_le_norm z).trans_lt hz)
  have hm : (lensPoint g t₀ t₁ l z).2 ∈ Ioo t₀ t₁ := by
    constructor <;> simp only [lensPoint] <;> nlinarith
  have hs : |z.re / √(1 - z.im ^ 2)| < 1 := by
    have h1 : |z.re| < √(1 - z.im ^ 2) :=
      (Real.lt_sqrt (abs_nonneg _)).2 (by rw [sq_abs]; nlinarith [norm_nonneg z])
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_lt_one ((abs_nonneg _).trans_lt h1)).2 h1
  have hg := hlt _ hm
  rw [abs_lt] at hs
  refine ⟨hm, ?_, ?_⟩ <;> simp only [lensPoint] at hg ⊢ <;> nlinarith

/-- The map is injective on the closed disc. -/
theorem injOn_lensPoint : InjOn (lensPoint g t₀ t₁ l) (closedBall 0 1) := by
  intro z hz w hw h
  have hi : z.im = w.im := by
    have := congrArg Prod.snd h
    simp only [lensPoint] at this
    nlinarith
  refine Complex.ext ?_ hi
  have hz' := re_sq_add_im_sq z
  have hw' := re_sq_add_im_sq w
  rw [mem_closedBall_zero_iff] at hz hw
  rcases ((abs_im_le_norm z).trans hz).lt_or_eq with hy | hy
  · have hy' := (sq_lt_one_iff_abs_lt_one _).2 hy
    have hg := hlt ((t₀ + t₁) / 2 + (t₁ - t₀) / 2 * z.im) (by
      have := abs_lt.1 hy
      constructor <;> nlinarith)
    have := congrArg Prod.fst h
    simp only [lensPoint, ← hi] at this
    rw [add_right_inj, mul_right_inj' (by linarith), div_left_inj'
      (Real.sqrt_pos.2 (by linarith)).ne'] at this
    exact this
  · have h1 : z.im ^ 2 = 1 := by rw [← sq_abs, hy, one_pow]
    have h2 : z.re ^ 2 = 0 := by nlinarith [norm_nonneg z, sq_nonneg z.re]
    have h3 : w.re ^ 2 = 0 := by
      rw [← hi, h1] at hw'
      nlinarith [norm_nonneg w, sq_nonneg w.re]
    rw [pow_eq_zero_iff two_ne_zero] at h2 h3
    rw [h2, h3]

/-- **The closed region** is the image of the closed disc. -/
theorem image_lensPoint (h0 : g t₀ = l) (h1 : g t₁ = l) :
    lensPoint g t₀ t₁ l '' closedBall 0 1 = {p | p.2 ∈ Icc t₀ t₁ ∧ g p.2 ≤ p.1 ∧ p.1 ≤ l} := by
  have hle : ∀ t ∈ Icc t₀ t₁, g t ≤ l := fun t h => by
    rcases h.1.eq_or_lt with rfl | h2
    · exact h0.le
    · rcases h.2.eq_or_lt with rfl | h3
      exacts [h1.le, (hlt t ⟨h2, h3⟩).le]
  refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_) fun p hp => ?_
  · rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · obtain ⟨h2, h3, h4⟩ := lensPoint_ball ht hlt h
      exact ⟨Ioo_subset_Icc_self h2, h3.le, h4.le⟩
    · have hy := abs_le.1 ((abs_im_le_norm z).trans h.le)
      have hm : (lensPoint g t₀ t₁ l z).2 ∈ Icc t₀ t₁ := by
        constructor <;> simp only [lensPoint] <;> nlinarith
      have := lensPoint_sphere h0 h1 (mem_sphere_zero_iff_norm.2 h)
      rcases le_total 0 z.re with hr | hr
      · exact ⟨hm, (hle _ hm).trans_eq (this.1 hr).symm, (this.1 hr).le⟩
      · exact ⟨hm, (this.2 hr).ge, (this.2 hr).trans_le (hle _ hm)⟩
  · obtain ⟨⟨h2, h3⟩, h4, h5⟩ := hp
    have hy : (t₀ + t₁) / 2 + (t₁ - t₀) / 2 * ((2 * p.2 - t₀ - t₁) / (t₁ - t₀)) = p.2 := by
      field_simp [(sub_pos.2 ht).ne']
      ring
    set y := (2 * p.2 - t₀ - t₁) / (t₁ - t₀)
    have hy1 : |y| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    rcases (h4.trans h5).eq_or_lt with he | he
    · refine ⟨⟨0, y⟩, mem_closedBall_zero_iff.2 ?_, Prod.ext ?_ hy⟩
      · rw [← sq_le_one_iff₀ (norm_nonneg _), ← re_sq_add_im_sq]
        nlinarith [sq_abs y, abs_nonneg y]
      · simp only [lensPoint, hy]
        rw [zero_div, mul_zero]
        linarith
    · have hy2 := (sq_lt_one_iff_abs_lt_one _).2 (hy1.lt_of_ne fun h => he.ne
        (by rw [← hy, lensLevel_eq h0 h1 h]))
      have hs : 0 < √(1 - y ^ 2) := Real.sqrt_pos.2 (by linarith)
      set q := (p.1 - (g p.2 + l) / 2) / ((l - g p.2) / 2)
      have hq : |q| ≤ 1 := by
        rw [abs_div, abs_of_pos (show 0 < (l - g p.2) / 2 by linarith), div_le_one (by linarith)]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      refine ⟨⟨q * √(1 - y ^ 2), y⟩, mem_closedBall_zero_iff.2 ?_, Prod.ext ?_ hy⟩
      · rw [← sq_le_one_iff₀ (norm_nonneg _), ← re_sq_add_im_sq]
        simp only [mul_pow]
        rw [Real.sq_sqrt (by linarith)]
        nlinarith [(sq_le_one_iff_abs_le_one q).2 hq]
      · simp only [lensPoint, hy]
        rw [mul_div_cancel_right₀ _ hs.ne', mul_div_cancel₀ _ (by linarith)]
        ring

/-- **The open region** is the image of the open disc. -/
theorem image_ball_lensPoint (h0 : g t₀ = l) (h1 : g t₁ = l) :
    lensPoint g t₀ t₁ l '' ball 0 1 = {p | p.2 ∈ Ioo t₀ t₁ ∧ g p.2 < p.1 ∧ p.1 < l} := by
  refine Subset.antisymm (image_subset_iff.2 fun z hz =>
    lensPoint_ball ht hlt (mem_ball_zero_iff.1 hz)) fun p hp => ?_
  obtain ⟨z, hz, rfl⟩ := (image_lensPoint ht hlt h0 h1).ge ⟨Ioo_subset_Icc_self hp.1, hp.2.1.le,
    hp.2.2.le⟩
  refine ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun h => ?_), rfl⟩
  have := lensPoint_sphere h0 h1 (mem_sphere_zero_iff_norm.2 h)
  rcases le_total 0 z.re with hr | hr
  · exact hp.2.2.ne (this.1 hr)
  · exact hp.2.1.ne' (this.2 hr)

/-- The map is positive at the centre. -/
theorem exists_hasFDerivAt_lensPoint (hg : Differentiable ℝ g) :
    ∃ L : ℂ →L[ℝ] ℝ × ℝ, HasFDerivAt (lensPoint g t₀ t₁ l) L 0 ∧
      0 < (L 1).1 * (L I).2 - (L 1).2 * (L I).1 := by
  have hre : Differentiable ℝ re := reCLM.differentiable
  have him : Differentiable ℝ im := imCLM.differentiable
  have hd : DifferentiableAt ℝ (lensPoint g t₀ t₁ l) 0 := by
    unfold lensPoint
    fun_prop (disch := simp)
  have hv (v : ℂ) : HasDerivAt (fun s : ℝ => lensPoint g t₀ t₁ l (s • v))
      (fderiv ℝ (lensPoint g t₀ t₁ l) 0 v) 0 := by
    have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).smul_const v) (by simp)
    rwa [one_smul] at h
  have h1 : fderiv ℝ (lensPoint g t₀ t₁ l) 0 1 = ((l - g ((t₀ + t₁) / 2)) / 2, 0) := by
    refine (hv 1).unique (HasDerivAt.prodMk ?_ ?_)
    · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ((l - g ((t₀ + t₁) / 2)) / 2)).const_add
        ((g ((t₀ + t₁) / 2) + l) / 2)
    · simpa using hasDerivAt_const (0 : ℝ) ((t₀ + t₁) / 2)
  have h2 : (fderiv ℝ (lensPoint g t₀ t₁ l) 0 I).2 = (t₁ - t₀) / 2 := by
    refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hv I)).unique ?_
    simpa [lensPoint, Function.comp_def] using
      ((hasDerivAt_id (0 : ℝ)).const_mul ((t₁ - t₀) / 2)).const_add ((t₀ + t₁) / 2)
  refine ⟨_, hd.hasFDerivAt, ?_⟩
  rw [h1, h2, zero_mul, sub_zero]
  exact mul_pos (by linarith [hlt ((t₀ + t₁) / 2) ⟨by linarith, by linarith⟩]) (by linarith)

end Lens

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d n : ℕ} {v : ℝ}

/-- **The lens is filled by one disc**, with a holomorphic inverse. -/
theorem exists_lensDisc (F : WindingFrame S d) (hv : v ∈ Ioo (0 : ℝ) n) :
    ∃ (w : ℂ → ℝ × ℝ) (T : ℝ × ℝ → ℂ), IsLensDisc F n v w ∧
      BijOn w (ball 0 1) (lensRegion F n (F.s₀ - 2 * π * v)) ∧
      BijOn w (closedBall 0 1) {p | p.2 ∈ Icc (fallHeight n v) (returnHeight n v) ∧
        F.s₀ + bumpShift n p.2 ≤ p.1 ∧ p.1 ≤ F.s₀ - 2 * π * v} ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, T (w z) = z) ∧
      ContinuousOn T {p | p.2 ∈ Icc (fallHeight n v) (returnHeight n v) ∧
        F.s₀ + bumpShift n p.2 ≤ p.1 ∧ p.1 ≤ F.s₀ - 2 * π * v} ∧
      ∀ (f : ℂ → ℝ × ℝ) (z : ℂ), ContinuousAt f z → f z ∈ lensRegion F n (F.s₀ - 2 * π * v) →
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => F.band F.μ (f z)) z →
          DifferentiableAt ℂ (fun z => T (f z)) z := by
  obtain ⟨a1, a2⟩ := fallHeight_spec hv
  obtain ⟨b1, b2⟩ := returnHeight_spec hv
  have ht : fallHeight n v < returnHeight n v := a1.2.trans b1.1
  set g : ℝ → ℝ := fun t => F.s₀ + bumpShift n t with hg
  have hgd : Differentiable ℝ g :=
    ((isShift_bumpShift n).contDiff.differentiable (by simp)).const_add _
  have h0 : g (fallHeight n v) = F.s₀ - 2 * π * v := by simp only [hg, bumpShift, a2]; ring
  have h1 : g (returnHeight n v) = F.s₀ - 2 * π * v := by simp only [hg, bumpShift, b2]; ring
  have hlt : ∀ t ∈ Ioo (fallHeight n v) (returnHeight n v), g t < F.s₀ - 2 * π * v :=
    fun t h => by
      have := mul_lt_mul_of_pos_left ((lt_bumpTurns_iff hv).2 h) Real.two_pi_pos
      simp only [hg, bumpShift]
      linarith
  have hK := image_lensPoint ht hlt h0 h1
  have hU : lensPoint g (fallHeight n v) (returnHeight n v) (F.s₀ - 2 * π * v) '' ball 0 1 =
      lensRegion F n (F.s₀ - 2 * π * v) := by
    rw [image_ball_lensPoint ht hlt h0 h1]
    ext p
    exact (mem_lensRegion_iff hv).symm
  have hs : MapsTo (lensPoint g (fallHeight n v) (returnHeight n v) (F.s₀ - 2 * π * v))
      (closedBall 0 1) FloerAnalysis.bandStrip := fun z hz => by
    have := (hK.le (mem_image_of_mem _ hz)).1
    exact FloerAnalysis.Isotopy.mem_bandStrip.2 (abs_lt.2
      ⟨by linarith [this.1, a1.1], by linarith [this.2, b1.2]⟩)
  obtain ⟨L, hL, hdet⟩ := exists_hasFDerivAt_lensPoint ht hlt hgd
  obtain ⟨w, T, hw, hb, hbi, hd, hbot, htop, hr, hl, hT, hTc, hf⟩ :=
    exists_fillingDisc (F.isBand F.μ) (F.band_pos F.μ) (continuousOn_lensPoint hgd.continuous h0 h1)
      (injOn_lensPoint ht hlt) hs hL hdet
  rw [hK] at hb hTc
  rw [hU] at hbi hf
  refine ⟨w, T, ⟨hw, hd, hbi.mapsTo, fun z hz h => ?_, fun z hz h => ?_, ?_, ?_⟩, hbi, hb, hT, hTc,
    hf⟩
  · obtain ⟨z', hz', h', e⟩ := hr z hz h
    rw [← e]
    exact (lensPoint_sphere h0 h1 hz').1 h'
  · obtain ⟨z', hz', h', e⟩ := hl z hz h
    rw [← e]
    exact (lensPoint_sphere h0 h1 hz').2 h'
  · rw [hbot]
    simp [lensPoint]
    ring
  · rw [htop]
    simp [lensPoint]
    ring

end RefinedNotions.OpenBookClass
