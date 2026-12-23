import Canon.Other.Proofs.Lemmas.Manifold.DisplacementIsotopy
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact

/-!
# A slide across a thick half disc

An open embedding of `ℂ × ℝ` thickens the upper unit half disc of its middle plane. When a closed
set meets that half disc at the two corners at most, an ambient isotopy that fixes the closed set
carries the semicircle onto the diameter. The support of the isotopy narrows to the corners, so
nothing is asked of the closed set there.

## Main results

* `Canon.exists_semicircle_slide`
-/

noncomputable section

open Set Function Metric Topology

namespace Canon

namespace Slide

/-- The height of the semicircle over a point of the diameter. -/
def height (a : ℝ) : ℝ := √(1 - a ^ 2)

theorem height_nonneg (a : ℝ) : 0 ≤ height a := Real.sqrt_nonneg _

theorem height_le_one (a : ℝ) : height a ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)

theorem height_eq_zero {a : ℝ} (ha : ¬|a| < 1) : height a = 0 := by
  refine Real.sqrt_eq_zero'.2 ?_
  nlinarith [not_lt.1 ha, abs_nonneg a, sq_abs a]

theorem continuous_height : Continuous height := by unfold height; fun_prop

theorem continuous_complex_mk : Continuous fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.congr fun q => by
    rw [ContinuousLinearEquiv.symm_apply_eq]; rfl

/-- The tent on an interval about zero, with the value one at zero. -/
def tent (lo hi y : ℝ) : ℝ := max 0 (min (1 - y / lo) (1 - y / hi))

variable {lo hi d y : ℝ}

theorem tent_nonneg : 0 ≤ tent lo hi y := le_max_left _ _

theorem tent_zero : tent lo hi 0 = 1 := by simp [tent]

theorem tent_le_one (hlo : lo < 0) (hhi : 0 < hi) : tent lo hi y ≤ 1 := by
  refine max_le zero_le_one ?_
  rcases le_total 0 y with h | h
  · exact (min_le_right _ _).trans (sub_le_self _ (div_nonneg h hhi.le))
  · exact (min_le_left _ _).trans (sub_le_self _ (div_nonneg_of_nonpos h hlo.le))

theorem tent_eq_zero (hlo : lo < 0) (hhi : 0 < hi) (hy : y ≤ lo ∨ hi ≤ y) :
    tent lo hi y = 0 := by
  refine max_eq_left ?_
  rcases hy with h | h
  · exact min_le_of_left_le (sub_nonpos.2 ((one_le_div_of_neg hlo).2 h))
  · exact min_le_of_right_le (sub_nonpos.2 ((one_le_div hhi).2 h))

theorem strictMono_add_tent (hlo : lo < 0) (hhi : 0 < hi) (hd : lo < d) (hd' : d < hi) :
    StrictMono fun y => y + d * tent lo hi y := by
  intro y y' hyy
  have hΔ : 0 < y' - y := sub_pos.2 hyy
  -- on the two sides the tent has the slopes `1 / -lo` and `-1 / hi`
  have h1 : tent lo hi y' ≤ tent lo hi y + (y' - y) / -lo := by
    have h0 : 0 ≤ (y' - y) / -lo := div_nonneg hΔ.le (by linarith)
    refine max_le (by linarith [tent_nonneg (lo := lo) (hi := hi) (y := y)]) ?_
    refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
    rw [← min_add_add_right]
    refine le_min ((min_le_left _ _).trans (le_of_eq ?_)) ((min_le_right _ _).trans ?_)
    · field_simp [hlo.ne]; ring
    · have := div_le_div_of_nonneg_right hyy.le hhi.le
      linarith
  have h2 : tent lo hi y ≤ tent lo hi y' + (y' - y) / hi := by
    have h0 : 0 ≤ (y' - y) / hi := div_nonneg hΔ.le hhi.le
    refine max_le (by linarith [tent_nonneg (lo := lo) (hi := hi) (y := y')]) ?_
    refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
    rw [← min_add_add_right]
    refine le_min ((min_le_left _ _).trans ?_) ((min_le_right _ _).trans (le_of_eq ?_))
    · have := div_le_div_of_nonpos_of_le hlo.le hyy.le
      linarith
    · field_simp; ring
  simp only
  rcases le_or_gt 0 d with h | h
  · have := mul_le_mul_of_nonneg_left h2 h
    have : d * ((y' - y) / hi) < y' - y := by
      rw [← mul_div_assoc, div_lt_iff₀ hhi]; nlinarith
    linarith
  · have := mul_le_mul_of_nonpos_left h1 h.le
    have : -d * ((y' - y) / -lo) < y' - y := by
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]; nlinarith
    linarith

variable (ρ : ℝ → ℝ)

/-- The weight of a level off the middle plane. -/
def weight (q : ℝ × ℝ) : ℝ := max 0 (1 - |q.2| / ρ q.1)

/-- How far the point of the semicircle over `q` slides. -/
def slide (q : ℝ × ℝ) : ℝ := if |q.1| < 1 then -(weight ρ q * height q.1) else 0

variable {ρ} (hρ : ∀ a, |a| < 1 → 0 < ρ a)

include hρ in
theorem abs_slide_le (q : ℝ × ℝ) : |slide ρ q| ≤ height q.1 := by
  unfold slide
  split_ifs with h
  · rw [abs_neg, weight, abs_of_nonneg (mul_nonneg (le_max_left _ _) (height_nonneg _))]
    exact mul_le_of_le_one_left (height_nonneg _)
      (max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) (hρ _ h).le)))
  · simp [height_nonneg]

include hρ in
theorem continuous_slide (hρc : Continuous ρ) : Continuous (slide ρ) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases h : |q.1| < 1
  · have hev : ∀ᶠ r : ℝ × ℝ in 𝓝 q, |r.1| < 1 :=
      (continuous_fst.abs.continuousAt).eventually_lt continuousAt_const h
    refine ContinuousAt.congr ?_ (hev.mono fun r hr => (if_pos hr).symm)
    have hp : ρ q.1 ≠ 0 := (hρ _ h).ne'
    have hρa : ContinuousAt (fun r : ℝ × ℝ => ρ r.1) q := (hρc.comp continuous_fst).continuousAt
    have hha : ContinuousAt (fun r : ℝ × ℝ => height r.1) q :=
      (continuous_height.comp continuous_fst).continuousAt
    unfold weight
    fun_prop (disch := assumption)
  · -- towards the edge of the strip the displacement is at most the height
    rw [ContinuousAt, slide, if_neg h]
    exact squeeze_zero_norm (abs_slide_le hρ) (height_eq_zero h ▸
      (continuous_height.comp continuous_fst).tendsto q)

include hρ in
theorem slide_eq_zero {q : ℝ × ℝ} (hq : ρ q.1 ≤ |q.2|) : slide ρ q = 0 := by
  unfold slide
  split_ifs with h
  · simp [weight, max_eq_left (sub_nonpos.2 ((one_le_div (hρ _ h)).2 hq))]
  · rfl

/-- The half strips over the diameter, the heights measured from the semicircle. -/
def strip : (ℝ × ℝ) × ℝ ≃ₜ ℂ × ℝ where
  toFun q := (⟨q.1.1, q.2 + height q.1.1⟩, q.1.2)
  invFun p := ((p.1.re, p.2), p.1.im - height p.1.re)
  left_inv q := by simp
  right_inv p := by simp
  continuous_toFun := (continuous_complex_mk.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_snd.add (continuous_height.comp (continuous_fst.comp continuous_fst))))).prodMk
      (continuous_snd.comp continuous_fst)
  continuous_invFun := ((Complex.continuous_re.comp continuous_fst).prodMk continuous_snd).prodMk
    ((Complex.continuous_im.comp continuous_fst).sub
      (continuous_height.comp (Complex.continuous_re.comp continuous_fst)))

/-- A window about the half disc, narrowing to its corners, that avoids a closed set. -/
theorem exists_window {G : Set (ℂ × ℝ)} (hG : IsClosed G)
    (hGD : ∀ z : ℂ, ‖z‖ ≤ 1 → 0 ≤ z.im → (z, (0 : ℝ)) ∈ G → z = 1 ∨ z = -1) :
    ∃ ρ : ℝ → ℝ, Continuous ρ ∧ (∀ a, |a| < 1 → 0 < ρ a) ∧ (∀ a, ρ a ≤ 1) ∧
      ∀ p ∈ G, |p.1.re| < 1 → ρ p.1.re ≤ |p.2| ∨ p.1.im ≤ -ρ p.1.re ∨
        height p.1.re + ρ p.1.re ≤ p.1.im := by
  set G' : Set (ℂ × ℝ) := insert (1, 0) G
  have hG' : IsClosed G' := (isClosed_singleton.union hG : IsClosed ({(1, 0)} ∪ G))
  set col : ℝ → ℝ → ℂ × ℝ := fun a s => (⟨a, s * height a⟩, 0)
  have hcolc : Continuous (uncurry col) := by
    exact (continuous_complex_mk.comp (continuous_fst.prodMk
      (continuous_snd.mul (continuous_height.comp continuous_fst)))).prodMk continuous_const
  set g : ℝ → ℝ := fun a => sInf ((fun s => infDist (col a s) G') '' Icc 0 1)
  have hgc : Continuous g :=
    isCompact_Icc.continuous_sInf (f := fun a s => infDist (col a s) G')
      ((continuous_infDist_pt G').comp hcolc)
  have hg_le : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, g a ≤ infDist (col a s) G' := fun a s hs =>
    csInf_le ⟨0, by rintro _ ⟨u, -, rfl⟩; exact infDist_nonneg⟩ (mem_image_of_mem _ hs)
  have hg : ∀ a, |a| < 1 → 0 < g a := fun a ha => by
    obtain ⟨s, hs, he⟩ := (isCompact_Icc.image ((continuous_infDist_pt G').comp
      (hcolc.comp (continuous_const.prodMk continuous_id) :
        Continuous (col a)))).sInf_mem ((nonempty_Icc.2 zero_le_one).image _)
    show 0 < sInf _
    refine lt_of_lt_of_eq ?_ he
    refine (hG'.notMem_iff_infDist_pos ⟨_, mem_insert _ _⟩).1 fun hm => ?_
    have hne : ∀ w : ℂ, |w.re| = 1 → (⟨a, s * height a⟩ : ℂ) ≠ w := fun w hw e => by
      rw [← e] at hw
      exact ha.ne hw
    rcases hm with hm | hm
    · exact hne 1 (by simp) (congrArg Prod.fst hm)
    · have h1 : (s * height a) ^ 2 ≤ 1 - a ^ 2 := by
        rw [mul_pow, height, Real.sq_sqrt (by nlinarith [sq_abs a, abs_nonneg a])]
        exact mul_le_of_le_one_left (by nlinarith [sq_abs a, abs_nonneg a])
          (pow_le_one₀ hs.1 hs.2)
      have hle : ‖(⟨a, s * height a⟩ : ℂ)‖ ≤ 1 := by
        rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_mk]
        nlinarith
      rcases hGD _ hle (mul_nonneg hs.1 (height_nonneg a)) hm with h | h
      · exact hne 1 (by simp) h
      · exact hne (-1) (by simp) h
  refine ⟨fun a => min (g a / 3) 1, (hgc.div_const 3).min continuous_const,
    fun a ha => lt_min (by linarith [hg a ha]) one_pos, fun a => min_le_right _ _,
    fun p hp ha => ?_⟩
  by_contra! hcon
  obtain ⟨hc, hb, hb'⟩ := hcon
  set a := p.1.re
  set r := min (g a / 3) 1
  have hr3 : r ≤ g a / 3 := min_le_left _ _
  have hr0 : 0 < r := lt_min (by linarith [hg a ha]) one_pos
  -- a point of the column within less than `2 r`
  set y := max 0 (min (height a) p.1.im) with hy
  obtain ⟨s, hs, hsy⟩ : ∃ s ∈ Icc (0 : ℝ) 1, s * height a = y := by
    rcases (height_nonneg a).eq_or_lt with h | h
    · refine ⟨0, by simp, ?_⟩
      rw [hy, ← h, zero_mul, max_eq_left (min_le_left _ _)]
    · exact ⟨y / height a, ⟨div_nonneg (le_max_left _ _) h.le,
        (div_le_one h).2 (max_le h.le (min_le_left _ _))⟩, div_mul_cancel₀ _ h.ne'⟩
  have hd := (hg_le a s hs).trans (infDist_le_dist_of_mem (mem_insert_of_mem _ hp))
  have hy1 : |y - p.1.im| < r := by
    rw [hy, abs_sub_lt_iff]
    constructor
    · rcases le_total 0 (min (height a) p.1.im) with h | h
      · rw [max_eq_right h]; linarith [min_le_right (height a) p.1.im]
      · rw [max_eq_left h]; linarith
    · rcases le_total (height a) p.1.im with h | h
      · linarith [le_max_right (0 : ℝ) (min (height a) p.1.im), min_eq_left h]
      · linarith [le_max_right (0 : ℝ) (min (height a) p.1.im), min_eq_right h]
  have hdist : dist (col a s) p < r := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, by simpa [col, Real.dist_eq] using hc⟩
    rw [Complex.dist_eq, Complex.norm_def, Real.sqrt_lt' hr0, Complex.normSq_apply]
    simp only [col, Complex.sub_re, Complex.sub_im, hsy]
    rw [show a - p.1.re = 0 from sub_self _]
    nlinarith [sq_abs (y - p.1.im), abs_nonneg (y - p.1.im)]
  linarith

end Slide

open Slide in
/-- An ambient isotopy fixed on a closed set slides the semicircle of a thick half disc, met by
that set at most at the two corners, to the diameter. -/
theorem exists_semicircle_slide {X : Type*} [TopologicalSpace X] [T2Space X] {d : ℂ × ℝ → X}
    (hd : IsOpenEmbedding d) {F : Set X} (hF : IsClosed F)
    (hFD : F ∩ (fun z => d (z, 0)) '' {z | ‖z‖ ≤ 1 ∧ 0 ≤ z.im} ⊆ {d (1, 0), d (-1, 0)}) :
    ∃ h : X ≃ₜ X, AreIsotopic (Homeomorph.refl X) h ∧ EqOn h id F ∧
      h '' ((fun z => d (z, 0)) '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im}) =
        (fun z => d (z, 0)) '' ((↑) '' Icc (-1 : ℝ) 1) := by
  obtain ⟨ρ, hρc, hρ, hρ1, hwin⟩ := exists_window (hF.preimage hd.continuous) fun z hz hz' hm => by
    rcases hFD ⟨hm, z, ⟨hz, hz'⟩, rfl⟩ with h | h
    · exact Or.inl (congrArg Prod.fst (hd.injective h))
    · exact Or.inr (congrArg Prod.fst (hd.injective h))
  have hds : HasCompactSupport (slide ρ) := by
    refine HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) fun q hq => ?_
    rcases not_and_or.1 hq with h | h
    · exact if_neg fun hlt => h (abs_le.1 hlt.le)
    · exact slide_eq_zero hρ ((hρ1 _).trans (le_of_lt (lt_of_not_ge fun hle => h (abs_le.1 hle))))
  have hne : ∀ q, slide ρ q ≠ 0 → |q.1| < 1 := fun q h => by_contra fun hn => h (if_neg hn)
  set T : (ℝ × ℝ) × ℝ → ℝ := fun x =>
    slide ρ x.1 * tent (-height x.1.1 - ρ x.1.1) (ρ x.1.1) x.2 with hT
  have hside : ∀ q, slide ρ q ≠ 0 → -height q.1 - ρ q.1 < 0 ∧ 0 < ρ q.1 ∧
      -height q.1 - ρ q.1 < slide ρ q ∧ slide ρ q ≤ 0 := fun q hq => by
    have := hρ _ (hne q hq)
    have := abs_le.1 (abs_slide_le hρ q)
    refine ⟨by linarith [height_nonneg q.1], by assumption, by linarith, ?_⟩
    rw [slide, if_pos (hne q hq)]
    exact neg_nonpos.2 (mul_nonneg (le_max_left _ _) (height_nonneg _))
  have hTle : ∀ x, |T x| ≤ |slide ρ x.1| := fun x => by
    by_cases hq : slide ρ x.1 = 0
    · simp [T, hq]
    · obtain ⟨hlo, hhi, -⟩ := hside _ hq
      rw [hT, abs_mul, abs_of_nonneg tent_nonneg]
      exact mul_le_of_le_one_right (abs_nonneg _) (tent_le_one hlo hhi)
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun x => by
    by_cases hq : slide ρ x.1 = 0
    · rw [ContinuousAt, show T x = 0 by simp [T, hq]]
      refine squeeze_zero_norm hTle ?_
      simpa [hq] using ((continuous_slide hρ hρc).comp continuous_fst).abs.tendsto x
    · obtain ⟨hlo, hhi, -⟩ := hside _ hq
      have := hlo.ne
      have := hhi.ne'
      have := continuous_slide hρ hρc
      have := continuous_height
      rw [hT]
      unfold tent
      fun_prop (disch := assumption)
  have hsupp : HasCompactSupport fun x => ((0 : ℝ × ℝ), T x) := by
    refine HasCompactSupport.intro (hds.isCompact.prod isCompact_Icc :
      IsCompact (tsupport (slide ρ) ×ˢ Icc (-2 : ℝ) 2)) fun x hx => Prod.ext rfl ?_
    by_cases hq : slide ρ x.1 = 0
    · simp [T, hq]
    · obtain ⟨hlo, hhi, -⟩ := hside _ hq
      show slide ρ x.1 * tent _ _ x.2 = 0
      rw [tent_eq_zero hlo hhi, mul_zero]
      by_contra! hcon
      exact hx ⟨subset_tsupport _ hq, by linarith [hρ1 x.1.1, height_le_one x.1.1],
        by linarith [hρ1 x.1.1]⟩
  have hinj : ∀ τ ∈ Icc (0 : ℝ) 1, Injective fun x => x + τ • ((0 : ℝ × ℝ), T x) := by
    rintro τ hτ ⟨q, y⟩ ⟨q', y'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero] at h1
    subst h1
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, T] at h2
    refine Prod.ext rfl ?_
    by_cases hq : slide ρ q = 0
    · simpa [hq] using h2
    · obtain ⟨hlo, hhi, hlt, hle⟩ := hside _ hq
      refine (strictMono_add_tent hlo hhi (d := τ * slide ρ q) ?_ ?_).injective
        (by simpa [mul_assoc] using h2)
      · exact hlt.trans_le (by nlinarith [hτ.1, hτ.2])
      · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hτ.1 hle) hhi
  obtain ⟨h, hiso, hh', hout'⟩ := exists_isotopic_of_displacement
    (hd.comp strip.isOpenEmbedding) (continuous_const.prodMk hTc) hsupp hinj
  have hh : ∀ q y, h (d (strip (q, y))) =
      d (strip (q, y + slide ρ q * tent (-height q.1 - ρ q.1) (ρ q.1) y)) := fun q y => by
    simpa [T] using hh' (q, y)
  have hout : ∀ x, x ∉ range (d ∘ strip) → h x = x := fun x hx =>
    hout' x fun hm => hx (image_subset_range _ _ hm)
  refine ⟨h, hiso, fun x hx => ?_, ?_⟩
  · show h x = x
    by_cases hr : x ∈ range (d ∘ strip)
    · obtain ⟨⟨q, y⟩, rfl⟩ := hr
      simp only [Function.comp_apply] at hx ⊢
      rw [hh]
      by_cases hq : slide ρ q = 0
      · simp [hq]
      have hq1 := hne q hq
      rcases hwin _ hx hq1 with hc | hb
      · exact absurd (slide_eq_zero hρ hc) hq
      · rw [tent_eq_zero (by linarith [height_nonneg q.1, hρ _ hq1]) (hρ _ hq1)]
        · simp
        · have : y + height q.1 ≤ -ρ q.1 ∨ height q.1 + ρ q.1 ≤ y + height q.1 := hb
          rcases this with hb | hb
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
    · exact hout x hr
  · rw [image_image, image_image]
    have e : ∀ z ∈ {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.im}, h (d (z, 0)) = d ((z.re : ℂ), 0) := by
      rintro z ⟨hz, hz'⟩
      have hsq := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at hsq
      have hht : height z.re = z.im := by
        rw [height, show 1 - z.re ^ 2 = z.im ^ 2 by linarith, Real.sqrt_sq hz']
      have hs : strip ((z.re, 0), 0) = (z, 0) := by simp [strip, hht]
      rw [← hs, hh]
      refine congrArg d (Prod.ext (Complex.ext rfl ?_) rfl)
      simp only [strip, tent_zero, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
        Complex.ofReal_im]
      by_cases ha : |z.re| < 1
      · simp [slide, weight, ha, hht]
      · simp [slide, ha, height_eq_zero ha]
    rw [image_congr e]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
      exact ⟨z.re, abs_le.1 ((Complex.abs_re_le_norm z).trans_eq hz), rfl⟩
    · rintro _ ⟨a, ha, rfl⟩
      have hsq : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
      refine ⟨⟨a, height a⟩, ⟨?_, height_nonneg a⟩, rfl⟩
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
        Complex.normSq_mk, height, Real.mul_self_sqrt (by linarith)]
      ring

end Canon
