import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Screen
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.RayCoord
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# The push pattern at a slid core

After a slide the core lies beyond the top arc of the sheet, and the squares at it run back across
this arc on rays leaning left. Near the edge the coordinates straighten: the first is the distance
from the arc, flattened away from it, and the second is the height along a ray over the width
between the ray and the translated core, which is constant on each ray. So the slid core has a
push pattern.

## Main results

* `Canon.Sutured.Frame.IsSlideChart.exists_pushPattern`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A function below one at zero and not at `t` is last one somewhere between. -/
private theorem exists_last_eq_one {n : ℝ → ℝ} (hn : Continuous n) {t : ℝ} (ht : 0 < t)
    (h0 : n 0 < 1) (h1 : 1 ≤ n t) : ∃ s₀ ∈ Ioc 0 t, n s₀ = 1 ∧ ∀ s ∈ Icc s₀ t, 1 ≤ n s := by
  set T := Icc 0 t ∩ {s | n s ≤ 1} with hT
  have hTc : IsCompact T := isCompact_Icc.inter_right (isClosed_le hn continuous_const)
  obtain ⟨s₀, hs₀, hmax⟩ := hTc.exists_isGreatest ⟨0, ⟨le_rfl, ht.le⟩, h0.le⟩
  have hgt : ∀ s ∈ Ioc s₀ t, 1 ≤ n s := fun s hs => le_of_not_ge fun hle =>
    (hmax (show s ∈ T from ⟨⟨hs₀.1.1.trans hs.1.le, hs.2⟩, hle⟩)).not_gt hs.1
  have hnorm : n s₀ = 1 := by
    refine le_antisymm hs₀.2 (not_lt.1 fun hlt => ?_)
    rcases hs₀.1.2.lt_or_eq with h | h
    · obtain ⟨s, hs, hs'⟩ := (((hn.continuousAt.eventually (eventually_lt_nhds hlt)
        ).filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT h)).exists
      exact (hgt s hs').not_gt hs
    · exact h1.not_gt (h ▸ hlt)
  refine ⟨s₀, ⟨hs₀.1.1.lt_of_ne fun h => ?_, hs₀.1.2⟩, hnorm, fun s hs => ?_⟩
  · rw [← h] at hnorm
    exact h0.ne hnorm
  · rcases hs.1.eq_or_lt with rfl | h
    · exact hnorm.ge
    · exact hgt s ⟨h, hs.2⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {i : Fin F.card} {Λ : ℝ}
  {A : ℂ ≃L[ℝ] ℂ} {M Lv C : Finset ℝ} {top r : ℝ} {g : ℝ × ℝ → ℝ} {a L : ℝ → ℝ}
  {f : OpenPartialHomeomorph (ℂ × ℝ) N}

/-- Near the edge the sheet between the bottom and the translated core is the top arc, which
falls there, off the sutures. -/
private theorem Frame.IsSlideChart.exists_margins
    (he : F.IsSlideChart φ i Λ A M Lv top r C g a L f) :
    ∃ η > 0, η ≤ 1 / 16 ∧ 1 ≤ r - 2 * η ∧ (∀ c ∈ C, c < r - 2 * η) ∧
      r + 2 * η < L 0 - 1 / 2 ∧ (∀ y ∈ Icc (r - 2 * η) (r + 2 * η), deriv a y < 0) ∧
      0 < a (r - η) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), |L x - L 0| < 1 / 16 ∧ ∀ y ∈ Icc (r - 2 * η) (L 0 + 7 / 16), 0 ≤ x →
        (g (x, y) = 0 ↔ x = a y) := by
  obtain ⟨hr1, har, haneg⟩ := he.top_edge
  have hrL : r < L 0 - 1 / 2 := by
    by_contra! hle
    have h := (he.clear 0 ⟨le_rfl, zero_le_one⟩ (L 0 - 1 / 2) (by norm_num)).2
    linarith [har ▸ he.antitone_top hle]
  have hL0 := (he.profile_mem 0).1.2
  have hLc : Continuous L := he.contDiff_profile.continuous
  have hac : Continuous a := he.contDiff_top.continuous
  have htop : top < 1 / 2 := (he.top_mem.2 top he.top_mem.1).2.2
  have ha1 : ∀ y, 1 ≤ y → a y ≤ top := fun y hy => (he.top_left 1 le_rfl) ▸ he.antitone_top hy
  set G : ℝ × ℝ → ℝ := fun p => fderiv ℝ g p (0, 1)
  have hGc : Continuous G :=
    (he.contDiff_sheet.continuous_fderiv (by simp)).clm_apply continuous_const
  have hline : ∀ x y, HasDerivAt (fun s => g (x, s)) (G (x, y)) y := fun x y =>
    (he.contDiff_sheet.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
  have hG0 : G (0, r) ≠ 0 := by
    rw [← (hline 0 r).deriv]
    refine he.transverse r ⟨by linarith, by linarith⟩ ?_
    exact (he.top_iff 0 ⟨le_rfl, zero_le_one⟩ r (by linarith) (by linarith) har.le).2 har.symm
  -- along the arc the slope of `g` is nonzero, so the arc falls
  have hda : deriv a r < 0 := by
    refine (he.antitone_top.deriv_nonpos).lt_of_ne fun h0 => hG0 ?_
    have hev : (fun y => g (a y, y)) =ᶠ[𝓝[Iic r] r] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr1),
        mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_id
          ((hLc.comp hac).add continuous_const)).mem_nhds
            (show r < L (a r) + 1 / 2 by rw [har]; linarith))] with y (hy : y ≤ r) (hy1 : 1 < y)
        (hyL : y < L (a y) + 1 / 2)
      exact (he.top_iff (a y) ⟨har ▸ he.antitone_top hy, by linarith [ha1 y hy1.le]⟩ y
        (by linarith) hyL.le le_rfl).2 rfl
    have hp : HasDerivAt (fun y => (a y, y)) (deriv a r, 1) r :=
      (he.contDiff_top.differentiable (by simp) r).hasDerivAt.prodMk (hasDerivAt_id' r)
    have h1 : HasDerivAt (fun y => g (a y, y)) (fderiv ℝ g (a r, r) (deriv a r, 1)) r :=
      (he.contDiff_sheet.differentiable (by simp) (a r, r)).hasFDerivAt.comp_hasDerivAt
        (f := fun y => (a y, y)) r hp
    have h2 := (uniqueDiffOn_Iic r r self_mem_Iic).eq_deriv _ h1.hasDerivWithinAt
      ((hasDerivWithinAt_const r (Iic r) (0 : ℝ)).congr_of_eventuallyEq_of_mem hev self_mem_Iic)
    rw [h0, har] at h2
    exact h2
  obtain ⟨η₁, hη₁, hball⟩ := Metric.eventually_nhds_iff.1 <|
    ((hGc.continuousAt.eventually_ne hG0).and
      ((((he.contDiff_top.continuous_deriv (by simp)).comp continuous_snd).continuousAt
        (x := ((0 : ℝ), r))).eventually (eventually_lt_nhds hda)))
  have hCr : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ c ∈ C, c < r - 2 * η := by
    refine (C.eventually_all).2 fun c hc => ?_
    exact ((continuous_const.sub (continuous_const.mul continuous_id)).tendsto' 0 r
      (by simp)).eventually (eventually_gt_nhds (he.sutures_between c hc).2)
  obtain ⟨η, ⟨⟨hηC, hηs⟩, hη⟩⟩ := (((hCr.and (eventually_lt_nhds (show (0 : ℝ) <
    min (min (η₁ / 2) (1 / 16)) (min ((r - 1) / 2) ((L 0 - 1 / 2 - r) / 2)) by
      refine lt_min (lt_min (by linarith) (by norm_num)) (lt_min ?_ ?_) <;> linarith))
    ).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  obtain ⟨⟨hηb, hη16⟩, hηr, hηL⟩ := (lt_min_iff.1 hηs).imp lt_min_iff.1 lt_min_iff.1
  have hη' : (0 : ℝ) < η := hη
  have hdneg : ∀ y ∈ Icc (r - 2 * η) (r + 2 * η), deriv a y < 0 := fun y hy => by
    refine (hball (y := ((0 : ℝ), y)) ?_).2
    have : |y - r| < η₁ := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    simpa [Prod.dist_eq, Real.dist_eq, hη₁] using this
  have hstrict : StrictAntiOn a (Icc (r - 2 * η) (r + 2 * η)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hac.continuousOn fun y hy =>
      hdneg y (interior_subset hy)
  have haη : 0 < a (r - η) := har ▸ hstrict ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ (by linarith)
  refine ⟨η, hη', hη16.le, by linarith, hηC, by linarith, hdneg, haη, ?_⟩
  filter_upwards [hLc.continuousAt.eventually (Metric.ball_mem_nhds (L 0) (show (0 : ℝ) < 1 / 16 by
      norm_num)), Metric.ball_mem_nhds (0 : ℝ) hη₁,
    eventually_lt_nhds (show (0 : ℝ) < min (1 : ℝ) (a (r - η)) from lt_min one_pos haη)]
    with x hxL hxη hx1
  have hxL' : |L x - L 0| < 1 / 16 := hxL
  obtain ⟨hx1, hxa⟩ := lt_min_iff.1 hx1
  refine ⟨hxL', fun y hy hx0 => ?_⟩
  have htopiff : ∀ y' ∈ Icc (r - 2 * η) (L 0 + 7 / 16), a y' ≤ x →
      (g (x, y') = 0 ↔ x = a y') := fun y' hy' h =>
    he.top_iff x ⟨hx0, hx1.le⟩ y' (by linarith [hy'.1])
      (by linarith [hy'.2, (abs_lt.1 hxL').1]) h
  rcases le_or_gt (a y) x with h | h
  · exact htopiff y hy h
  refine iff_of_false (fun hg => ?_) h.ne
  have hyr : y < r := not_le.1 fun hle => by linarith [har ▸ he.antitone_top hle]
  obtain ⟨y', hy', hy'x⟩ := intermediate_value_Icc' (show r - 2 * η ≤ r by linarith)
    hac.continuousOn (show x ∈ Icc (a r) (a (r - 2 * η)) from ⟨har ▸ hx0,
      hxa.le.trans (he.antitone_top (by linarith))⟩)
  have hg' := (htopiff y' ⟨hy'.1, by linarith [hy'.2]⟩ hy'x.le).2 hy'x.symm
  have hne : y ≠ y' := fun he' => by rw [he', hy'x] at h; exact lt_irrefl x h
  have hzero : ∀ u v, u < v → r - 2 * η ≤ u → v ≤ r → g (x, u) = 0 → g (x, v) ≠ 0 :=
    fun u v huv hu hv hgu hgv => by
      obtain ⟨s, hs, hs0⟩ := exists_deriv_eq_zero huv
        (f := fun s => g (x, s))
        (he.contDiff_sheet.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        (hgu.trans hgv.symm)
      rw [(hline x s).deriv] at hs0
      refine (hball (y := (x, s)) ?_).1 hs0
      have h1 : |s - r| < η₁ := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h2 : |x| < η₁ := by simpa [Real.dist_eq] using hxη
      simpa [Prod.dist_eq, Real.dist_eq, h2] using h1
  rcases hne.lt_or_gt with h' | h'
  · exact hzero y y' h' hy.1 hy'.2 hg hg'
  · exact hzero y' y h' hy'.1 hyr.le hg' hg

/-- At the top arc in the edge the sheet map has the favourable sign right of the arc, all along
the slide. -/
private theorem Frame.IsSlideChart.eventually_favourable (hφ : P.IsSheet φ)
    (he : F.IsSlideChart φ i Λ A M Lv top r C g a L f) {η : ℝ}
    (hη : 0 < η) (hC : ∀ c ∈ C, c < r) (hrΛ : |r| + η ≤ Λ)
    (hg : ∀ y ∈ Ioc r (r + η), g (0, y) ≠ 0) (hgr : g (0, r) = 0)
    (hfav : ∀ᶠ y in 𝓝[>] r, 0 < P.sign (f (((y : ℝ) : ℂ), 0)) * (φ (f (((y : ℝ) : ℂ), 0))).im) :
    ∀ᶠ y in 𝓝[>] r, ∀ t ∈ Icc (-3 : ℝ) 3,
      0 < P.sign (f ((⟨y, t⟩ : ℂ), 0)) * (φ (f ((⟨y, t⟩ : ℂ), 0))).im := by
  set pt : ℝ → ℝ → ℂ × ℝ := fun y t => (Complex.equivRealProdCLM.symm (y, t), 0) with hpt
  have hpte : ∀ y t, pt y t = ((⟨y, t⟩ : ℂ), 0) := fun y t => rfl
  have hbox : ∀ y, |y - r| ≤ η → ∀ t ∈ Icc (-3 : ℝ) 3, pt y t ∈ slideBox Λ := fun y hy t ht => by
    refine ⟨?_, abs_le.2 ht, by simp [hpte]⟩
    change |y| ≤ Λ
    linarith [abs_sub_abs_le_abs_sub y r]
  have hedge : ∀ p ∈ slideBox Λ, p.2 = 0 → P.height (f p) = 0 := fun p hp h =>
    (he.isLevelChart.eq_zero_iff p (he.box_subset hp)).2 h
  have hre : ∀ᶠ y in 𝓝 r, ∀ t ∈ Icc (-3 : ℝ) 3, 0 < (φ (f (pt y t))).re := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hp := hbox r (by simpa using hη.le) t ht
    have h1 : φ (f (pt r t)) = 1 := (he.sheet_iff _ hp le_rfl).2 (by simpa [hpte] using hgr)
    have hpc : Continuous fun w : ℝ × ℝ => pt w.1 w.2 :=
      (Complex.equivRealProdCLM.symm.continuous.comp continuous_id).prodMk continuous_const
    have hc : ContinuousAt (fun w : ℝ × ℝ => (φ (f (pt w.1 w.2))).re) (r, t) :=
      (Complex.continuous_re.comp hφ.contMDiff.continuous).continuousAt.comp'
        ((f.continuousAt (he.box_subset hp)).comp' (f := fun w : ℝ × ℝ => pt w.1 w.2)
          (x := (r, t)) hpc.continuousAt)
    exact hc.eventually (eventually_gt_nhds (by simp [h1]))
  filter_upwards [hfav, hre.filter_mono nhdsWithin_le_nhds, Ioc_mem_nhdsGT
    (show r < r + η by linarith)] with y hy hre hyI t ht
  have hbox' : ∀ t ∈ Icc (-3 : ℝ) 3, pt y t ∈ slideBox Λ :=
    hbox y (abs_le.2 ⟨by linarith [hyI.1], by linarith [hyI.2]⟩)
  set u : ℝ → ℝ := fun t => P.sign (f (pt y t)) * (φ (f (pt y t))).im with hu
  have hne : ∀ t ∈ Icc (-3 : ℝ) 3, u t ≠ 0 := fun t ht => by
    have hp := hbox' t ht
    refine mul_ne_zero (fun h => ?_) fun h => hg y hyI ?_
    · exact (hC y ((he.suture_iff _ hp rfl).1 h)).not_gt hyI.1
    · refine (he.sheet_iff _ hp le_rfl).1 (Complex.ext ?_ (by simpa using h))
      have hn : Complex.normSq (φ (f (pt y t))) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hφ.norm_eq_one _ (hedge _ hp rfl).ge, one_pow]
      rw [Complex.normSq_apply, h, mul_zero, add_zero] at hn
      rw [Complex.one_re]
      nlinarith [hre t ht]
  have hc : ContinuousOn u (Icc (-3) 3) := by
    have hfc : ContinuousOn (fun t => f (pt y t)) (Icc (-3) 3) :=
      f.continuousOn.comp (by fun_prop) fun t ht => he.box_subset (hbox' t ht)
    exact (P.continuous_sign.comp_continuousOn hfc).mul
      ((Complex.continuous_im.comp hφ.contMDiff.continuous).comp_continuousOn hfc)
  have h0 : 0 < u 0 := by
    have : pt y 0 = (((y : ℝ) : ℂ), 0) := by rw [hpte]; rfl
    simp only [hu, this]
    exact hy
  by_contra! hle
  obtain ⟨s, hs, hs0⟩ := isPreconnected_Icc.intermediate_value ht
    (show (0 : ℝ) ∈ Icc (-3 : ℝ) 3 by norm_num) hc ⟨hle, h0.le⟩
  exact hne s hs hs0

/-- A point of a slid ray lies no higher than the core and crosses the strip inside. -/
private theorem Frame.IsSlideChart.ray_bounds {D : Set N}
    (he : F.IsSlideChart φ i Λ A M Lv top r C g a L f)
    (hdisc : ∀ p ∈ slideBox Λ, 0 ≤ p.2 → (f p ∈ D ↔ 1 ≤ ‖A (p.1 - L p.2)‖ ∧ 0 < p.1.im ∧
      ∃ m ∈ M, p.1.re = -m * p.1.im + L p.2 * smoothTransition (2 - p.1.im)))
    {δ : ℝ} (hδ : 0 < δ) (hδM : ∀ m ∈ M, 2 * δ ≤ m) {q : ℂ × ℝ} (hq : q ∈ slideBox Λ)
    (hq0 : 0 ≤ q.2) (hqy : 0 < q.1.re) (hd : f q ∈ D) :
    q.1.re ≤ L q.2 ∧ |rayCoord δ (L q.2) q.1.re q.1.im| < 1 / 2 := by
  obtain ⟨-, ht, m, hm, hqe⟩ := (hdisc q hq hq0).1 hd
  refine ⟨?_, (rayCoord_ray_mem hδ (hδM m hm) ht hqy hqe).2⟩
  nlinarith [mul_le_of_le_one_right (he.profile_mem q.2).1.1
    (smoothTransition.le_one (2 - q.1.im)), (he.slopes m hm).1]

/-- Left of the slid core the slid rays are the lines at `δ / (2 m)`. -/
private theorem Frame.IsSlideChart.mem_iff_rayCoord {D : Set N}
    (he : F.IsSlideChart φ i Λ A M Lv top r C g a L f)
    (hdisc : ∀ p ∈ slideBox Λ, 0 ≤ p.2 → (f p ∈ D ↔ 1 ≤ ‖A (p.1 - L p.2)‖ ∧ 0 < p.1.im ∧
      ∃ m ∈ M, p.1.re = -m * p.1.im + L p.2 * smoothTransition (2 - p.1.im)))
    {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) (hδM : ∀ m ∈ M, 2 * δ ≤ m) {q : ℂ × ℝ}
    (hq : q ∈ slideBox Λ) (hq0 : 0 ≤ q.2) (hyL : q.1.re < L q.2 - 5 / 16) :
    f q ∈ D ↔ rayCoord δ (L q.2) q.1.re q.1.im ∈
      range fun k => δ / (2 * M.orderEmbOfFin rfl k) := by
  have hA : 1 ≤ ‖A (q.1 - L q.2)‖ := le_of_not_ge fun hle => by
    have := (abs_lt.1 (he.core_small _ hle).1).1
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    linarith
  rw [hdisc q hq hq0]
  constructor
  · rintro ⟨-, ht, m, hm, hqy⟩
    obtain ⟨k, rfl⟩ := (M.range_orderEmbOfFin rfl).ge hm
    exact ⟨k, ((rayCoord_eq_iff hδ hδ8 (hδM _ hm) hyL).2 ⟨ht, hqy⟩).symm⟩
  · rintro ⟨k, hk⟩
    have hm := M.orderEmbOfFin_mem rfl k
    obtain ⟨ht, hqy⟩ := (rayCoord_eq_iff hδ hδ8 (hδM _ hm) hyL).1 hk.symm
    exact ⟨hA, ht, _, hm, hqy⟩

/-- A point of a slid ray runs back along the ray to the slid core, climbing no further than the
core. -/
private theorem Frame.IsSlideChart.exists_ray_to_core {F₂ : Frame O P} {j : Fin F₂.card}
    (he : F.IsSlideChart φ i Λ A M Lv top r C g a L f)
    (hcore : ∀ p ∈ slideBox Λ, 0 ≤ p.2 →
      (F₂.core j (f p) = 0 ↔ ‖A (p.1 - L p.2)‖ = 1))
    (hdisc : ∀ p ∈ slideBox Λ, 0 ≤ p.2 → (f p ∈ discSet P F₂.core F₂.disc ↔
      1 ≤ ‖A (p.1 - L p.2)‖ ∧ 0 < p.1.im ∧
        ∃ m ∈ M, p.1.re = -m * p.1.im + L p.2 * smoothTransition (2 - p.1.im)))
    {δ : ℝ} (hδ : 0 < δ) (hδM : ∀ m ∈ M, 2 * δ ≤ m) {q : ℂ × ℝ} (hq : q ∈ slideBox Λ)
    (hq0 : 0 < q.2) (hqy : 0 < q.1.re) (hd : f q ∈ discSet P F₂.core F₂.disc) :
    ∃ S : Set (ℂ × ℝ), IsPathConnected S ∧ q ∈ S ∧ (∀ p ∈ S, p ∈ slideBox Λ ∧
      p.2 = q.2 ∧ q.1.re ≤ p.1.re ∧ p.1.re ≤ L q.2 ∧
        |rayCoord δ (L q.2) p.1.re p.1.im| < 1 / 2 ∧ f p ∈ discSet P F₂.core F₂.disc) ∧
      ∃ p ∈ S, F₂.core j (f p) = 0 := by
  have hK : 0 ≤ L q.2 := (he.profile_mem q.2).1.1
  obtain ⟨hA, ht, m, hm, hqe⟩ := (hdisc q hq hq0.le).1 hd
  have hm0 := (he.slopes m hm).1
  set ρ : ℝ → ℂ × ℝ := fun s =>
    (Complex.equivRealProdCLM.symm (-m * s + L q.2 * smoothTransition (2 - s), s), q.2) with hρ
  have hρc : Continuous ρ := by
    refine Continuous.prodMk (Complex.equivRealProdCLM.symm.continuous.comp ?_) continuous_const
    have := smoothTransition.continuous
    fun_prop
  have hρt : ρ q.1.im = q := Prod.ext (Complex.ext hqe.symm rfl) rfl
  have hρ0 : (ρ 0).1 = L q.2 := by
    refine Complex.ext ?_ rfl
    change -m * 0 + L q.2 * smoothTransition (2 - 0) = L q.2
    rw [smoothTransition.one_of_one_le (by norm_num)]
    ring
  obtain ⟨s₀, ⟨hs₀pos, hs₀t⟩, hnorm, hlast⟩ := exists_last_eq_one
    (n := fun s => ‖A ((ρ s).1 - L q.2)‖)
    (A.continuous.comp ((continuous_fst.comp hρc).sub continuous_const)).norm ht
    (by simp [hρ0]) (by simpa only [hρt] using hA)
  have hray : ∀ s ∈ Icc s₀ q.1.im, ρ s ∈ slideBox Λ ∧ q.1.re ≤ (ρ s).1.re ∧
      (ρ s).1.re ≤ L q.2 ∧ |rayCoord δ (L q.2) (ρ s).1.re (ρ s).1.im| < 1 / 2 := fun s hs => by
    have hs0 : 0 < s := hs₀pos.trans_le hs.1
    set y := -m * s + L q.2 * smoothTransition (2 - s) with hy
    have hyq : q.1.re ≤ y := by
      rw [hy, hqe]
      nlinarith [mul_le_mul_of_nonneg_left (smoothTransition.monotone
        (show 2 - q.1.im ≤ 2 - s by linarith [hs.2])) hK, hs.2]
    have hyL : y ≤ L q.2 := by
      nlinarith [mul_le_of_le_one_right hK (smoothTransition.le_one (2 - s))]
    obtain ⟨hs2, hv⟩ := rayCoord_ray_mem hδ (hδM m hm) hs0 (hqy.trans_le hyq) hy
    exact ⟨⟨abs_le.2 ⟨by change -Λ ≤ y; linarith [(he.profile_mem q.2).1.2],
      by change y ≤ Λ; linarith [(he.profile_mem q.2).1.2]⟩,
      abs_le.2 ⟨by change -3 ≤ s; linarith, by change s ≤ 3; linarith⟩, hq.2.2⟩, hyq, hyL, hv⟩
  refine ⟨ρ '' Icc s₀ q.1.im,
    ((convex_Icc _ _).isPathConnected ⟨s₀, le_rfl, hs₀t⟩).image hρc,
    ⟨q.1.im, ⟨hs₀t, le_rfl⟩, hρt⟩, ?_, ρ s₀, ⟨s₀, ⟨le_rfl, hs₀t⟩, rfl⟩,
    (hcore _ (hray s₀ ⟨le_rfl, hs₀t⟩).1 hq0.le).2 hnorm⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := hray s hs
  exact ⟨h1, rfl, h2, h3, h4,
    (hdisc _ h1 hq0.le).2 ⟨hlast s hs, hs₀pos.trans_le hs.1, m, hm, rfl⟩⟩

/-- **The push pattern at a slid core.** Let `F₂` be the frame whose core `j` and discs are in the
slide chart those of `F` translated by `L x` up to height one and by
`L x * smoothTransition (2 - t)` beyond. If the sheet of `φ'` is that of `φ` near the edge and
the top arc is favourable just right of it, then `F₂` has a push pattern at `j` inside the
slide. -/
theorem Frame.IsSlideChart.exists_pushPattern {F₂ : Frame O P} {φ' : N → ℂ} (hφ : P.IsSheet φ)
    (he : F.IsSlideChart φ i Λ A M Lv top r C g a L f) {j : Fin F₂.card}
    (hcore : ∀ p ∈ slideBox Λ, 0 ≤ p.2 →
      (0 ≤ F₂.core j (f p) ↔ ‖A (p.1 - L p.2)‖ ≤ 1) ∧
      (F₂.core j (f p) = 0 ↔ ‖A (p.1 - L p.2)‖ = 1) ∧ ∀ k ≠ j, F₂.core k (f p) < 0)
    (hmouth : ∀ x, P.height x = 0 → 0 ≤ F₂.core j x → x ∈ f '' slideBox Λ)
    (hdisc : ∀ p ∈ slideBox Λ, 0 ≤ p.2 → (f p ∈ discSet P F₂.core F₂.disc ↔
      1 ≤ ‖A (p.1 - L p.2)‖ ∧ 0 < p.1.im ∧
        ∃ m ∈ M, p.1.re = -m * p.1.im + L p.2 * Real.smoothTransition (2 - p.1.im)))
    (hedge : EqOn φ' φ P.edge)
    (hnear : ∀ x ∈ P.edge, ∀ᶠ y in 𝓝 x, y ∈ P.side → (φ' y = 1 ↔ φ y = 1))
    (hfav : ∀ᶠ y in 𝓝[>] r, 0 < P.sign (f (((y : ℝ) : ℂ), 0)) * (φ (f (((y : ℝ) : ℂ), 0))).im) :
    ∃ (c : Fin M.card → ℝ) (e : OpenPartialHomeomorph (ℂ × ℝ) N),
      F₂.HasPushPattern φ' j c e ∧ e '' pushBox ⊆ f '' slideBox Λ := by
  obtain ⟨η, hη, hη16, hr2, hC, hrL, hda, haη, hev⟩ := he.exists_margins
  obtain ⟨hr1, har, haneg⟩ := he.top_edge
  have hL0 := (he.profile_mem 0).1
  have hK : ∀ x, 0 ≤ L x := fun x => (he.profile_mem x).1.1
  obtain ⟨κ, γ, hκ, hκ1, hγs, hγd, hγa, hγ4, hγ5, hγband⟩ :=
    exists_patternProfile he.contDiff_top he.antitone_top har hη hr2
    (by linarith [he.top_left 1 le_rfl, (he.top_mem.2 top he.top_mem.1).2.2]) hda hrL
  have hγ : StrictAnti γ := strictAnti_of_deriv_neg hγd
  have hγr : γ r = 0 := by rw [hγa r ⟨by linarith, by linarith⟩, har, mul_zero]
  -- the width of the rays
  obtain ⟨δ, ⟨hδ8, hδM⟩, hδ⟩ : ∃ δ : ℝ, (δ ≤ 1 / 8 ∧ ∀ m ∈ M, 2 * δ ≤ m) ∧ 0 < δ :=
    ((((eventually_le_nhds (show (0 : ℝ) < 1 / 8 by norm_num)).and
      ((M.eventually_all).2 fun m hm => ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0
        (by simp)).eventually (eventually_le_nhds (he.slopes m hm).1))).filter_mono
          (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  -- how far from the edge
  set B := Icc (r - 2 * η) (L 0 + 7 / 16) with hB
  have hΛ : 0 < Λ := by linarith [hL0.2]
  have hbox : ∀ z : ℂ, ∀ x : ℝ, z.re ∈ B → z.im ∈ Icc (-3 : ℝ) 3 → |x| ≤ 1 →
      (z, x) ∈ slideBox Λ := fun z x hz ht hx => by
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ht, hx⟩ <;>
    · show _ ≤ _
      linarith [hz.1, hz.2, hL0.2]
  have hnear' : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ z ∈ B ×ℂ Icc (-3 : ℝ) 3, 0 ≤ x →
      (φ' (f (z, x)) = 1 ↔ φ (f (z, x)) = 1) := by
    refine (isCompact_Icc.reProdIm isCompact_Icc).eventually_forall_of_forall_eventually
      fun z hz => ?_
    have hp := he.box_subset (hbox z 0 hz.1 hz.2 (by simp))
    have h0 : f (z, 0) ∈ P.edge := (he.isLevelChart.eq_zero_iff _ hp).2 rfl
    have hswap : Tendsto (fun w : ℝ × ℂ => (w.2, w.1)) (𝓝 (0, z)) (𝓝 (z, (0 : ℝ))) :=
      continuous_swap.tendsto (0, z)
    filter_upwards [hswap.eventually ((f.open_source.eventually_mem hp).and
      ((f.continuousAt hp).eventually (hnear _ h0)))] with w hw hw0
    refine hw.2 ?_
    change 0 ≤ P.height (f (w.2, w.1))
    rcases eq_or_lt_of_le hw0 with h | h
    · exact ((he.isLevelChart.eq_zero_iff _ hw.1).2 h.symm).ge
    · exact ((he.isLevelChart.pos_iff _ hw.1).2 h).le
  obtain ⟨ε, hε, hεall⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((hev.and hnear').and
    (Metric.closedBall_mem_nhds (0 : ℝ) (show (0 : ℝ) < min (1 / 8) (a (r - η)) / 2 by positivity)))
  have hεx : ∀ x, |x| ≤ ε → (|L x - L 0| < 1 / 16 ∧ ∀ y ∈ B, 0 ≤ x → (g (x, y) = 0 ↔ x = a y)) ∧
      (∀ z ∈ B ×ℂ Icc (-3 : ℝ) 3, 0 ≤ x → (φ' (f (z, x)) = 1 ↔ φ (f (z, x)) = 1)) ∧
      |κ * x| < 1 / 8 ∧ |x| < a (r - η) ∧ |x| ≤ 1 := fun x hx => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hεall (by simpa [Real.dist_eq] using hx)
    have h4 : |x| ≤ min (1 / 8) (a (r - η)) / 2 := by simpa [Real.dist_eq] using h3
    have h5 : |κ * x| ≤ |x| := by
      rw [abs_mul, abs_of_pos hκ]
      exact mul_le_of_le_one_left (abs_nonneg x) hκ1
    refine ⟨h1, h2, ?_, ?_, ?_⟩ <;>
      linarith [abs_nonneg x, min_le_left (1 / 8 : ℝ) (a (r - η)),
        min_le_right (1 / 8 : ℝ) (a (r - η))]
  -- the new coordinates
  obtain ⟨ec, hecs, hecd, hec', hec⟩ :=
    exists_rayChart hγs hγd he.contDiff_profile hK hδ hε κ
  have hΦre : ∀ q, (ec q).1.re = γ q.1.re - κ * q.2 := fun q => (hec q).1
  have hΦim : ∀ q, (ec q).1.im = rayCoord δ (L q.2) q.1.re q.1.im := fun q => (hec q).2.1
  have hΦsnd : ∀ q, (ec q).2 = q.2 / ε := fun q => (hec q).2.2
  set e := ec.symm.trans f with he'
  have hinv : ∀ q, ec.symm (ec q) = q := fun q => ec.left_inv (hecs.ge (mem_univ q))
  have hpre : ∀ p ∈ e.source, ec (ec.symm p) = p := fun p hp => ec.right_inv hp.1
  -- a point of the box comes from one of the slide
  have key : ∀ p ∈ pushBox, ∃ q ∈ slideBox Λ, ec q = p ∧ q.1.re ∈ Ioo (r - 2 * η) (L 0 + 7 / 16) ∧
      q.1.im ∈ Icc (-3 : ℝ) 3 ∧ |q.2| ≤ ε ∧ q.2 = ε * p.2 := fun p hp => by
    obtain ⟨hpu, hpv, hps⟩ := hp
    set x := ε * p.2 with hx
    have hxε : |x| ≤ ε := by
      rw [hx, abs_mul, abs_of_pos hε]
      exact mul_le_of_le_one_right hε.le hps
    obtain ⟨-, -, hκx, -, hx1⟩ := hεx x hxε
    obtain ⟨hu1, hu2⟩ := abs_le.1 hpu
    obtain ⟨hκ1', hκ2'⟩ := abs_lt.1 hκx
    obtain ⟨y, hy, hyu⟩ := intermediate_value_Ioo' (show r - 2 * η ≤ L 0 + 7 / 16 by linarith)
      hγs.continuous.continuousOn (show p.1.re + κ * x ∈ Ioo (γ (L 0 + 7 / 16)) (γ (r - 2 * η)) from
        ⟨by linarith, by linarith⟩)
    obtain ⟨t, ht, htv⟩ := exists_rayCoord_eq (K := L x) (y := y) hδ (by linarith [hy.1]) hpv
    have ht3 : t ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨(⟨y, t⟩, x), hbox ⟨y, t⟩ x (Ioo_subset_Icc_self hy) ht3 hx1,
      Prod.ext (Complex.ext ?_ ?_) ?_, hy, ht3, hxε, rfl⟩
    · rw [hΦre]
      change γ y - κ * x = _
      linarith
    · rw [hΦim]
      exact htv
    · rw [hΦsnd]
      change x / ε = _
      rw [hx, mul_div_cancel_left₀ _ hε.ne']
  have hsrc : ∀ q ∈ slideBox Λ, ec q ∈ e.source ∧ e (ec q) = f q := fun q hq =>
    ⟨⟨ec.map_source (hecs.ge (mem_univ q)),
      show ec.symm (ec q) ∈ f.source by rw [hinv]; exact he.box_subset hq⟩, congrArg f (hinv q)⟩
  have hlevel : IsLevelChart P.height e := by
    refine ⟨he.isLevelChart.contMDiffOn.comp
      ((contMDiffOn_iff_contDiffOn.2 hec').mono fun p hp => hp.1) fun p hp => hp.2,
      (contMDiff_iff_contDiff.2 hecd).comp_contMDiffOn
        (he.isLevelChart.contMDiffOn_symm.mono fun y hy => hy.1),
      fun p hp => ?_, fun p hp => ?_⟩ <;>
    have h2 : p.2 = (ec.symm p).2 / ε := by rw [← hΦsnd, hpre p hp]
    · rw [h2]
      exact (he.isLevelChart.pos_iff _ hp.2).trans (div_pos_iff_of_pos_right hε).symm
    · rw [h2, div_eq_zero_iff, or_iff_left hε.ne']
      exact he.isLevelChart.eq_zero_iff _ hp.2
  -- the coordinates of what is in the slide
  have hx0 : ∀ p : ℂ × ℝ, 0 ≤ p.2 → 0 ≤ ε * p.2 := fun p => mul_nonneg hε.le
  have hcoreU : ∀ q ∈ slideBox Λ, |q.2| ≤ ε → ‖A (q.1 - L q.2)‖ ≤ 1 →
      |(ec q).1.im| < 1 / 2 ∧ (ec q).1.re ∈ Ioo (-(3 / 2) : ℝ) (-(1 / 2)) := fun q hq hqε hA => by
    obtain ⟨⟨hL, -⟩, -, hx8, -⟩ := hεx q.2 hqε
    obtain ⟨h1, h2⟩ := he.core_small _ hA
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      at h1 h2
    obtain ⟨h1, h1'⟩ := abs_lt.1 h1
    obtain ⟨hl, hl'⟩ := abs_lt.1 hL
    obtain ⟨hb, hb'⟩ := hγband q.1.re ⟨by linarith, by linarith⟩
    obtain ⟨hk, hk'⟩ := abs_lt.1 hx8
    refine ⟨?_, by rw [hΦre]; linarith, by rw [hΦre]; linarith⟩
    rw [hΦim]
    exact (abs_rayCoord_le hδ).trans_lt (by linarith)
  have hsheet : ∀ q : ℂ × ℝ, q.1.re ∈ B → |q.2| ≤ ε → 0 ≤ q.2 →
      (g (q.2, q.1.re) = 0 ↔ (ec q).1.re = 0) := fun q hy hqε hq0 => by
    obtain ⟨⟨-, hgq⟩, -, -, hxa, -⟩ := hεx q.2 hqε
    rw [hgq _ hy hq0, hΦre, sub_eq_zero]
    rw [abs_of_nonneg hq0] at hxa
    rcases lt_or_ge q.1.re (r - η) with h | h
    · refine iff_of_false ?_ ?_
      · linarith [he.antitone_top h.le]
      · have h1 := hγ h
        rw [hγa (r - η) ⟨le_rfl, by linarith⟩] at h1
        linarith [mul_lt_mul_of_pos_left hxa hκ]
    rcases le_or_gt q.1.re (r + η) with h' | h'
    · rw [hγa _ ⟨h, h'⟩]
      exact ⟨fun h => by rw [h], fun h => (mul_left_cancel₀ hκ.ne' h).symm⟩
    · refine iff_of_false ?_ ?_
      · linarith [haneg q.1.re (by linarith)]
      · have h1 := hγ h'
        rw [hγa (r + η) ⟨by linarith, le_rfl⟩] at h1
        linarith [mul_neg_of_pos_of_neg hκ (haneg (r + η) (by linarith)), mul_nonneg hκ.le hq0]
  refine ⟨fun k => δ / (2 * M.orderEmbOfFin rfl k), e, ?_, ?_⟩
  swap
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, rfl, -⟩ := key p hp
    exact ⟨q, hq, (hsrc q hq).2.symm⟩
  refine
    { isLevelChart := hlevel
      box_subset := fun p hp => ?_
      off_sutures := fun p hp hp0 => ?_
      sheet_iff := fun p hp hp0 => ?_
      favourable := fun p hp hp0 hpu => ?_
      mouth_subset := fun x hx hxc => ?_
      core_left := fun k p hp hp0 hk => ?_
      disc_narrow := fun p hp hp0 hd => ?_
      reach := fun p hp hp0 hpu hd => ?_
      injective := fun k l h => ?_
      abs_lt := fun k => ?_
      disc_iff := fun p hp hp0 hpu => ?_ }
  · obtain ⟨q, hq, rfl, -⟩ := key p hp
    exact (hsrc q hq).1
  · obtain ⟨q, hq, rfl, hy, -, -, hx⟩ := key p hp
    rw [(hsrc q hq).2]
    intro h
    exact (hC _ ((he.suture_iff q hq (by rw [hx, hp0, mul_zero])).1 h)).not_gt hy.1
  · obtain ⟨q, hq, rfl, hy, ht, hqε, hx⟩ := key p hp
    have hq0 : 0 ≤ q.2 := hx ▸ hx0 _ hp0
    rw [(hsrc q hq).2, (hεx q.2 hqε).2.1 q.1 ⟨Ioo_subset_Icc_self hy, ht⟩ hq0,
      he.sheet_iff q hq hq0]
    exact hsheet q (Ioo_subset_Icc_self hy) hqε hq0
  · obtain ⟨q, hq, rfl, -, -, -, hx⟩ := key p hp
    rw [hp0, mul_zero] at hx
    have hyr : q.1.re = r := hγ.injective (by
      rw [hγr, ← hpu, hΦre, hx, mul_zero, sub_zero])
    have hg : ∀ y ∈ Ioc r (r + η), g (0, y) ≠ 0 := fun y hy h => by
      have h1 := ((hεx 0 (by simpa using hε.le)).1.2 y ⟨by linarith [hy.1], by linarith [hy.2]⟩
        le_rfl).1 h
      linarith [haneg y hy.1]
    have hgr : g (0, r) = 0 := ((hεx 0 (by simpa using hε.le)).1.2 r ⟨by linarith, by linarith⟩
      le_rfl).2 har.symm
    have hev := eventually_nhdsWithin_iff.1 <| he.eventually_favourable hφ hη
      (fun c hc => by linarith [hC c hc]) (by rw [abs_of_pos (by linarith)]; linarith [hL0.2])
      hg hgr hfav
    have hcont : Tendsto (fun w => (ec.symm w).1.re) (𝓝 (ec q)) (𝓝 r) := by
      rw [← hyr]
      refine ((Complex.continuous_re.comp continuous_fst).tendsto q).comp ?_
      simpa only [hinv] using (ec.continuousAt_symm (hsrc q hq).1.1).tendsto
    filter_upwards [hcont.eventually hev] with w hw hwb hw0 hwu
    obtain ⟨q', hq', rfl, -, ht, -, hx'⟩ := key w hwb
    rw [hw0, mul_zero] at hx'
    rw [hinv] at hw
    have hq'e : q' = ((⟨q'.1.re, q'.1.im⟩ : ℂ), (0 : ℝ)) := Prod.ext rfl hx'
    have hlt : r < q'.1.re := hγ.lt_iff_gt.1 (by
      rw [hγr]
      rw [hΦre, hx', mul_zero, sub_zero] at hwu
      exact hwu)
    have h0 : f q' ∈ P.edge := (he.isLevelChart.eq_zero_iff q' (he.box_subset hq')).2 hx'
    rw [(hsrc q' hq').2, hedge h0, hq'e]
    exact hw hlt _ ht
  · obtain ⟨q, hq, rfl⟩ := hmouth x hx hxc
    have hq0 := (he.isLevelChart.eq_zero_iff q (he.box_subset hq)).1 hx
    obtain ⟨h1, h2, h3⟩ := hcoreU q hq (by simpa [hq0] using hε.le)
      ((hcore q hq hq0.ge).1.1 hxc)
    refine ⟨ec q, ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, ?_⟩, (hsrc q hq).2⟩
    simp [hΦsnd, hq0]
  · obtain ⟨q, hq, rfl, -, -, hqε, hx⟩ := key p hp
    rw [(hsrc q hq).2] at hk
    have hq0 : 0 ≤ q.2 := hx ▸ hx0 _ hp0
    obtain ⟨h1, -, h2⟩ := hcore q hq hq0
    obtain rfl : k = j := by_contra fun hne => (h2 k hne).not_ge hk
    exact ⟨rfl, hcoreU q hq hqε (h1.1 hk)⟩
  · obtain ⟨q, hq, rfl, hy, -, hqε, hx⟩ := key p hp
    rw [(hsrc q hq).2] at hd
    have hq0 : 0 ≤ q.2 := hx ▸ hx0 _ hp0
    obtain ⟨hqL, hqv⟩ := he.ray_bounds hdisc hδ hδM hq hq0 (by linarith [hy.1]) hd
    refine ⟨by rw [hΦim]; exact hqv, ?_⟩
    have hyL : q.1.re ≤ L 0 + 3 / 8 := by linarith [(abs_lt.1 (hεx q.2 hqε).1.1).2]
    have h1 := hγ.antitone hyL
    have h2 := (hγband (L 0 + 3 / 8) ⟨by linarith, le_rfl⟩).1
    have hx8 := (abs_lt.1 (hεx q.2 hqε).2.2.1).2
    rw [hΦre]
    linarith
  · obtain ⟨q, hq, rfl, hy, -, hqε, hx⟩ := key p hp
    rw [(hsrc q hq).2] at hd ⊢
    have hq0 : 0 < q.2 := hx ▸ mul_pos hε hp0
    obtain ⟨S, hS, hqS, hSp, p₀, hp₀, hzero⟩ := he.exists_ray_to_core
      (fun p hp h => (hcore p hp h).2.1) hdisc hδ hδM hq hq0 (by linarith [hy.1]) hd
    obtain ⟨⟨hL, -⟩, -, hx8, -⟩ := hεx q.2 hqε
    obtain ⟨hl, hl'⟩ := abs_lt.1 hL
    obtain ⟨hx8, hx8'⟩ := abs_lt.1 hx8
    rw [hΦre] at hpu
    have hbox' : ∀ p ∈ S, ec p ∈ pushBox ∧ 0 < (ec p).2 ∧ (ec p).1.re < 0 := fun p hp => by
      obtain ⟨-, hp2, h1, h2, h3, -⟩ := hSp p hp
      have hu1 := hγ.antitone h1
      have hu2 := hγ.antitone (show p.1.re ≤ L 0 + 3 / 8 by linarith)
      have hu3 := (hγband (L 0 + 3 / 8) ⟨by linarith, le_rfl⟩).1
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [hΦre, hp2, abs_le]
        constructor <;> linarith
      · rw [hΦim, hp2]
        linarith
      · rw [hΦsnd, hp2, abs_div, abs_of_pos hε, div_le_one hε]
        exact hqε
      · rw [hΦsnd, hp2]
        exact div_pos hq0 hε
      · rw [hΦre, hp2]
        linarith
    refine ⟨f p₀, hzero, ((hS.image' (f.continuousOn.mono fun p hp =>
      he.box_subset (hSp p hp).1)).joinedIn _ (mem_image_of_mem f hqS) _
        (mem_image_of_mem f hp₀)).mono ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hbox' p hp
    exact ⟨(hSp p hp).2.2.2.2.2, ec p, ⟨h1, h2, h3⟩, (hsrc p (hSp p hp).1).2⟩
  · have hm : ∀ k, (0 : ℝ) < M.orderEmbOfFin rfl k := fun k =>
      (he.slopes _ (M.orderEmbOfFin_mem rfl k)).1
    refine (M.orderEmbOfFin rfl).injective ?_
    rw [div_eq_div_iff (by linarith [hm k]) (by linarith [hm l])] at h
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hδ.ne') (by linarith)
  · have hm := hδM _ (M.orderEmbOfFin_mem rfl k)
    rw [abs_of_pos (div_pos hδ (by linarith)), div_lt_div_iff₀ (by linarith) two_pos]
    linarith
  · obtain ⟨q, hq, rfl, hy, -, hqε, hx⟩ := key p hp
    have hq0 : 0 ≤ q.2 := hx ▸ hx0 _ hp0
    obtain ⟨⟨hL, -⟩, -, hx8, -⟩ := hεx q.2 hqε
    have hyL : q.1.re < L q.2 - 5 / 16 := by
      refine lt_of_lt_of_le (not_le.1 fun hle => ?_) (show L 0 - 3 / 8 ≤ _ by
        linarith [(abs_lt.1 hL).1])
      have h1 := hγ.antitone hle
      have h2 := (hγband (L 0 - 3 / 8) ⟨le_rfl, by linarith⟩).2
      rw [hΦre] at hpu
      linarith [(abs_lt.1 hx8).1]
    rw [(hsrc q hq).2, hΦim]
    exact he.mem_iff_rayCoord hdisc hδ hδ8 hδM hq hq0 hyL

end Canon.Sutured

end
