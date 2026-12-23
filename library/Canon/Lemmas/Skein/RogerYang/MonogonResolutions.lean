/-
The monogon at the puncture of the once punctured plane and its two resolutions.
-/
import Canon.Lemmas.Diagram.CornerChart
import Canon.Lemmas.Skein.RogerYang.MonogonLinks

/-!
# The resolutions of the monogon

In the plane with the one puncture `(0, 0)` an arc runs once around the circle of centre `(0, 1)`
from the puncture back to it, leaving at the height `-1` and arriving at the height `1`.  Its
resolution on the inner side shrinks to a small flat annulus, the one on the outer side to the flat
annulus around the puncture.

## Main results

* `Skein.RogerYang.Monogon.Resolution.exists_resolution`: each resolution with its isotopy.
* `Skein.RogerYang.Monogon.Resolution.exists_monogon_links`: the monogon, its resolutions and the
  annuli.
-/

noncomputable section

namespace Skein.RogerYang.Monogon.Resolution

open scoped Manifold ContDiff
open Set Real Plane

/-- The exponential polar chart is the product of a chart centred at the puncture and the heights,
and its ball meets the line over the puncture in the vertical axis. -/
theorem isBall_chart :
    IsOrientedBall (thickenedOrientation (Manifold.Orientation.euclidean 2)) chart ∧
      ∃ (ψ : ℝ × ℝ → E2) (h : ℝ → ℝ), StrictMono h ∧ ψ (0, 0) = point 0 0 ∧
        (∀ p, chart p = (ψ (p 0, p 1), h (p 2))) ∧
        ∀ p ∈ standardBall, ((chart p).1 ∈ ({point 0 0} : Set E2) ↔ p 0 = 0 ∧ p 1 = 0) := by
  refine ⟨isOrientedBall_chart, fun x => pos 1 (exp (-x.2 / 2)) (x.1 / 2), id, strictMono_id,
    by simp [pos], fun _ => rfl, fun p hp => ⟨fun h => ?_, fun ⟨h, h'⟩ => ?_⟩⟩
  · obtain ⟨hr, k, hk⟩ := exists_int_of_pos_eq_zero zero_le_one (exp_pos _) h
    have := abs_le.1 (hp 0)
    have l1 : ((-1 : ℤ) : ℝ) < k := by push_cast; nlinarith [pi_gt_three]
    have l2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [pi_gt_three]
    have := Int.cast_lt.1 l1
    have := Int.cast_lt.1 l2
    obtain rfl : k = 0 := by omega
    rw [exp_eq_one_iff] at hr
    exact ⟨by simpa using hk, by linarith⟩
  · simp [chart, pos, h, h']

/-- A point at an angle of at most `3 / 2` from the puncture, near the height `0`, lies in the
chart's ball. -/
theorem band_mem_chart {r θ h : ℝ} {y : ℝ} (hr : r = exp (-y / 2)) (hθ : |2 * θ| ≤ 3)
    (hy : |y| ≤ 3) (hh : |h| ≤ 3) : ((pos 1 r θ, h) : E2 × ℝ) ∈ chart '' standardBall :=
  ⟨!₂[2 * θ, y, h], fun k => by fin_cases k; exacts [hθ, hy, hh],
    by simp [chart, hr]⟩

/-- The angle of a closed band at the band variable `t`. -/
theorem two_pi_mul_add_neg_pi_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    2 * π * t + -π ∈ Icc (-π) π := by
  constructor <;> nlinarith [pi_pos, ht.1, ht.2]

/-- The middle height of a resolution of the monogon at the angle `θ`. -/
def resolutionHeight (θ : ℝ) : ℝ :=
  Plane.slope (2 * θ) + 2 * smoothTransition (θ - 2)

/-- The middle height of a resolution is the standard one where `θ ≤ 2`. -/
theorem resolutionHeight_of_le {θ : ℝ} (h : θ ≤ 2) : resolutionHeight θ = Plane.slope (2 * θ) := by
  rw [resolutionHeight, smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- Past the bend the middle height of a resolution is that of the monogon. -/
theorem resolutionHeight_of_one_le {θ : ℝ} (h : 1 ≤ 2 * θ) :
    resolutionHeight θ = monogonHeight θ := by
  rw [resolutionHeight, Plane.slope, smoothTransition.one_of_one_le (by linarith), monogonHeight]
  ring

/-- Before the bend the middle height of a resolution is `1`. -/
theorem resolutionHeight_of_le_neg_one {θ : ℝ} (h : 2 * θ ≤ -1) : resolutionHeight θ = 1 := by
  rw [resolutionHeight_of_le (by linarith), Plane.slope,
    smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The monogon as a set. -/
theorem exists_link_monogon :
    ∃ L : Link ({point 0 0} : Set E2), L.1 = monogon '' bandRect := by
  refine ⟨⟨_, 0, 1, _, _, isLinkParam_monogon, rfl⟩, ?_⟩
  simp only [bandSystemSet, arcBandSet, iUnion_const]
  simp [bandSet]

/-- The monogon inside the chart's ball is the pair of standard strands. -/
theorem monogon_inter_chart :
    monogon '' bandRect ∩ chart '' standardBall =
      chart '' (({p | p 1 = 0 ∧ p 0 ≤ 0 ∧ |p 2 - 1| ≤ 1 / 4} ∪
        {p | p 1 = 0 ∧ 0 ≤ p 0 ∧ |p 2 + 1| ≤ 1 / 4}) ∩ standardBall) := by
  have hpi := pi_gt_three
  ext q
  constructor
  · rintro ⟨⟨⟨t, s⟩, ⟨⟨ht0, ht1⟩, hs0, hs1⟩, rfl⟩, p, hp, h⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only [monogon, band, chart, zero_mul, add_zero] at h1 h2
    obtain ⟨hr, k, hk⟩ := exists_int_of_pos_eq (exp_pos _) one_pos h1
    rw [exp_eq_one_iff] at hr
    have hp0 := abs_le.1 (hp 0)
    have h0 : 0 ≤ 2 * π * t := by positivity
    have h4 : 2 * π * t ≤ 2 * π := by nlinarith
    have l1 : ((-1 : ℤ) : ℝ) < k := by push_cast; nlinarith
    have l2 : (k : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; nlinarith
    have := Int.cast_lt.1 l1
    have := Int.cast_lt.1 l2
    have hk01 : k = 0 ∨ k = 1 := by omega
    refine ⟨p, ⟨?_, hp⟩, h⟩
    rcases hk01 with rfl | rfl
    · refine .inr ⟨by linarith, by push_cast at hk; linarith, ?_⟩
      push_cast at hk
      rw [h2, monogonHeight, smoothTransition.zero_of_nonpos (by linarith), abs_le]
      constructor <;> linarith
    · refine .inl ⟨by linarith, by push_cast at hk; linarith, ?_⟩
      push_cast at hk
      rw [h2, monogonHeight, smoothTransition.one_of_one_le (by linarith), abs_le]
      constructor <;> linarith
  · rintro ⟨p, ⟨hp', hp⟩, rfl⟩
    refine ⟨?_, p, hp, rfl⟩
    have hp0 := abs_le.1 (hp 0)
    rcases hp' with ⟨h1, h0, h2⟩ | ⟨h1, h0, h2⟩ <;> rw [abs_le] at h2
    · refine ⟨((2 * π + p 0 / 2) / (2 * π), 4 * (p 2 - 1)), ⟨⟨div_nonneg (by linarith) (by
        linarith), (div_le_one two_pi_pos).2 (by linarith)⟩, by linarith, by linarith⟩, ?_⟩
      have e : 2 * π * ((2 * π + p 0 / 2) / (2 * π)) = p 0 / 2 + ((1 : ℤ) : ℝ) * (2 * π) := by
        rw [mul_div_cancel₀ _ two_pi_pos.ne']
        push_cast
        ring
      simp only [monogon, band, e, zero_mul, add_zero, pos_add_int_mul_two_pi, chart, h1,
        neg_zero, zero_div, exp_zero, monogonHeight]
      rw [smoothTransition.one_of_one_le (by push_cast; linarith)]
      exact Prod.ext rfl (by dsimp only; ring)
    · refine ⟨(p 0 / 2 / (2 * π), 4 * (p 2 + 1)), ⟨⟨div_nonneg (by linarith) (by linarith),
        (div_le_one two_pi_pos).2 (by linarith)⟩, by linarith, by linarith⟩, ?_⟩
      have e : 2 * π * (p 0 / 2 / (2 * π)) = p 0 / 2 := mul_div_cancel₀ _ two_pi_pos.ne'
      simp only [monogon, band, e, zero_mul, add_zero, chart, h1, neg_zero, zero_div, exp_zero,
        monogonHeight]
      rw [smoothTransition.zero_of_nonpos (by linarith)]
      exact Prod.ext rfl (by dsimp only; ring)

/-- A resolution of the monogon and an isotopy of it to the flat annulus around `(0, 1 - κ)` of
radii `l` and `2 l`. -/
theorem exists_resolution {e κ l : ℝ} (he : |e| = 1) (hκ : κ ∈ Icc (0 : ℝ) 1) (hl : 0 < l)
    (hne : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, |s| ≤ 1 →
      (1 - τ) * exp (-e / 2) + τ * (3 * l / 2) + τ * (l / 2) * s ≠ 1 - κ * τ) :
    ∃ L L' : Link ({point 0 0} : Set E2),
      L.1 ∩ chart '' standardBall = chart '' ({p | p 1 = e * hill (p 0) ∧
        |p 2 - (1 - 2 * Real.smoothTransition ((p 0 + 1) / 2))| ≤ 1 / 4} ∩ standardBall) ∧
      (monogon '' bandRect) \ chart '' standardBall = L.1 \ chart '' standardBall ∧
      L.IsotopicB L' ∧
      L'.1 = (fun p => RibbonCurl.split ((!₂[0, 1 - κ, 0] : E3) + l • p)) '' standardAnnulus := by
  have hpi := pi_gt_three
  set θ : ℝ → ℝ := fun t => 2 * π * t + -π with hθ
  have hθs : ContDiff ℝ ∞ θ := by fun_prop
  have hRs : ContDiff ℝ ∞ fun t => exp (-(e * hill (2 * θ t)) / 2) :=
    ((contDiff_const.mul (Skein.RogerYang.Plane.contDiff_hill.comp
      (contDiff_const.mul hθs))).neg.div_const 2).exp
  have hZs : ContDiff ℝ ∞ fun t => resolutionHeight (θ t) := by
    unfold resolutionHeight
    exact (contDiff_slope.comp (contDiff_const.mul hθs)).add
      (contDiff_const.mul (smoothTransition.contDiff.comp (hθs.sub contDiff_const)))
  have hends : ∀ t : ℝ, |t| ≤ 1 / 100 → 2 * θ t ≤ -1 ∧ 3 ≤ θ (t + 1) := by
    intro t ht
    rw [abs_le] at ht
    have h1 : 2 * π * t ≤ 2 * π * (1 / 100) := mul_le_mul_of_nonneg_left ht.2 two_pi_pos.le
    have h2 : 2 * π * (-(1 / 100)) ≤ 2 * π * t := mul_le_mul_of_nonneg_left ht.1 two_pi_pos.le
    have := pi_gt_d2
    refine ⟨?_, ?_⟩ <;> simp only [hθ] <;> nlinarith
  obtain ⟨R, hR, hR1, hR'⟩ := Function.exists_contDiff_periodic_eqOn hRs (T := 1)
    (η := 1 / 100) (by norm_num) (by norm_num) fun t ht => by
      obtain ⟨h1, h2⟩ := hends t ht
      rw [Skein.RogerYang.Plane.hill_eq_zero (by nlinarith),
        Skein.RogerYang.Plane.hill_eq_zero (by nlinarith)]
  obtain ⟨Z, hZ, hZ1, hZ'⟩ := Function.exists_contDiff_periodic_eqOn hZs (T := 1)
    (η := 1 / 100) (by norm_num) (by norm_num) fun t ht => by
      obtain ⟨h1, h2⟩ := hends t ht
      rw [resolutionHeight_of_le_neg_one h1, resolutionHeight_of_one_le (by linarith),
        monogonHeight, smoothTransition.one_of_one_le (by linarith)]
      norm_num
  have hRv : ∀ t ∈ Icc (0 : ℝ) 1, R t = exp (-(e * hill (2 * θ t)) / 2) := fun t ht =>
    hR' t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hZv : ∀ t ∈ Icc (0 : ℝ) 1, Z t = resolutionHeight (θ t) := fun t ht =>
    hZ' t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hfr : ∀ t : ℝ, R t = R (Int.fract t) ∧ Z t = Z (Int.fract t) := fun t => by
    have e1 := hR1.sub_int_mul_eq (x := t) ⌊t⌋
    have e2 := hZ1.sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one] at e1 e2
    exact ⟨e1.symm, e2.symm⟩
  have hRpos : ∀ t, 0 < R t := fun t => by
    rw [(hfr t).1, hRv _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩]
    exact exp_pos _
  -- the family of bands
  set b : ℝ → ℝ × ℝ → E2 × ℝ := fun τ => band (1 - κ * τ) (-π) (τ * (l / 2)) ((1 - τ) / 4)
    (fun t => (1 - τ) * R t + τ * (3 * l / 2)) (fun t => (1 - τ) * Z t) with hb
  have hP : ∀ τ ∈ Icc (0 : ℝ) 1, IsLinkParam ({point 0 0} : Set E2) (fun _ : Fin 1 => b τ)
      (fun j : Fin 0 => j.elim0) := by
    intro τ hτ
    refine isLinkParam_band ((contDiff_const.mul hR).add contDiff_const)
      (contDiff_const.mul hZ) (fun t => by simp [hR1 t]) (fun t => by simp [hZ1 t]) ?_
      (fun t s hs => ?_) (by nlinarith [hτ.1, hτ.2, hκ.1, hκ.2]) (fun s hs => ?_)
    · rcases eq_or_ne τ 0 with rfl | h
      · exact .inr (by norm_num)
      · exact .inl (mul_ne_zero h (by positivity))
    · have hs' := abs_le.1 hs
      have h1 : 0 ≤ τ * (l / 2) * (s + 1) :=
        mul_nonneg (mul_nonneg hτ.1 (by linarith)) (by linarith)
      rcases eq_or_lt_of_le hτ.2 with rfl | h
      · nlinarith [hRpos t]
      · nlinarith [mul_pos (sub_pos.2 h) (hRpos t), mul_nonneg hτ.1 hl.le]
    · have h0 : hill (2 * θ (1 / 2)) = 1 := by
        have e0 : θ (1 / 2) = 0 := by simp only [hθ]; ring
        rw [e0]
        simp [hill, smoothTransition.one]
      simp only [hRv (1 / 2) (by norm_num), h0, mul_one]
      exact hne τ hτ s hs
  have hD : IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun u (_ : Fin 1) => b (smoothTransition u)) fun _ (j : Fin 0) => j.elim0 := by
    refine ⟨fun _ => ?_, fun j => j.elim0⟩
    have hst : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => smoothTransition p.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    have hR2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => R p.2.1 := hR.comp (by fun_prop)
    have hZ2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Z p.2.1 := hZ.comp (by fun_prop)
    simp only [hb, band]
    exact contMDiff_pos_prodMk (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hset : ∀ τ, bandSystemSet (fun _ : Fin 1 => b τ) (fun j : Fin 0 => j.elim0) =
      b τ '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
    intro τ
    simp only [bandSystemSet, arcBandSet, iUnion_of_empty, union_empty]
    ext q
    constructor
    · rintro ⟨i, t, s, hs, rfl⟩
      refine ⟨(Int.fract t, s), ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
        abs_le.1 hs⟩, ?_⟩
      obtain ⟨e1, e2⟩ := hfr t
      have e3 : 2 * π * Int.fract t + -π = 2 * π * t + -π + ((-⌊t⌋ : ℤ) : ℝ) * (2 * π) := by
        rw [← Int.self_sub_floor]
        push_cast
        ring
      simp only [hb, band, ← e1, ← e2, e3, pos_add_int_mul_two_pi]
    · rintro ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
      exact ⟨0, t, s, abs_le.2 hs, rfl⟩
  have hb0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, b 0 (t, s) =
      (pos 1 (exp (-(e * hill (2 * θ t)) / 2)) (θ t), resolutionHeight (θ t) + s / 4) := by
    intro t ht s
    simp [hb, band, hRv t ht, hZv t ht, hθ]
    ring
  have hB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, |2 * θ t| ≤ 3 →
      b 0 (t, s) ∈ chart '' standardBall := by
    intro t ht s hs h
    rw [hb0 t ht s]
    refine band_mem_chart rfl h ?_ ?_
    · rw [abs_mul, he, one_mul]
      exact (abs_le.2 ⟨le_trans (by norm_num) (smoothTransition.nonneg _),
        smoothTransition.le_one _⟩ : |hill (2 * θ t)| ≤ 1).trans (by norm_num)
    · have := abs_le.1 h
      rw [resolutionHeight_of_le (by linarith), Plane.slope, abs_le]
      constructor <;> linarith [smoothTransition.nonneg ((2 * θ t + 1) / 2),
        smoothTransition.le_one ((2 * θ t + 1) / 2), hs.1, hs.2]
  refine ⟨⟨_, 1, 0, _, _, hP 0 ⟨le_rfl, zero_le_one⟩, (hset 0).symm⟩,
    ⟨_, 1, 0, _, _, hP 1 ⟨zero_le_one, le_rfl⟩, (hset 1).symm⟩, ?_, ?_, ?_, ?_⟩
  · ext q
    constructor
    · rintro ⟨⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, p, hp, h⟩
      refine ⟨p, ⟨?_, hp⟩, h⟩
      rw [hb0 t ht s] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      obtain ⟨hr, k, hk⟩ := exists_int_of_pos_eq (exp_pos _) (exp_pos _) h1
      have hp0 := abs_le.1 (hp 0)
      have hθI := two_pi_mul_add_neg_pi_mem ht
      simp only [hθ] at hk
      have l1 : ((-1 : ℤ) : ℝ) < k := by push_cast; nlinarith [hθI.1, hθI.2]
      have l2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [hθI.1, hθI.2]
      have := Int.cast_lt.1 l1
      have := Int.cast_lt.1 l2
      obtain rfl : k = 0 := by omega
      push_cast at hk
      have e0 : 2 * θ t = p 0 := by simp only [hθ]; linarith
      rw [exp_eq_exp, e0] at hr
      dsimp only [chart] at h2
      simp only [mem_ofPred_eq]
      rw [h2, resolutionHeight_of_le (by linarith), e0]
      refine ⟨by linarith, ?_⟩
      simp only [Plane.slope, abs_le]
      constructor <;> linarith [hs.1, hs.2]
    · rintro ⟨p, ⟨⟨h1, h2⟩, hp⟩, rfl⟩
      refine ⟨?_, p, hp, rfl⟩
      have hp0 := abs_le.1 (hp 0)
      rw [abs_le] at h2
      have ht : (p 0 / 2 + π) / (2 * π) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one two_pi_pos).2 (by linarith)⟩
      refine ⟨((p 0 / 2 + π) / (2 * π), 4 * (p 2 - Plane.slope (p 0))),
        ⟨ht, by simp only [Plane.slope]; linarith, by simp only [Plane.slope]; linarith⟩, ?_⟩
      have e0 : θ ((p 0 / 2 + π) / (2 * π)) = p 0 / 2 := by
        simp only [hθ, mul_div_cancel₀ _ two_pi_pos.ne']
        ring
      rw [hb0 _ ht, e0, resolutionHeight_of_le (by linarith), mul_div_cancel₀ _ two_ne_zero,
        chart, h1]
      exact Prod.ext rfl (by dsimp only; ring)
  · ext q
    simp only [mem_sdiff]
    refine and_congr_left fun hq => ⟨?_, ?_⟩
    · rintro ⟨⟨t, s⟩, ⟨⟨ht0, ht1⟩, hs⟩, rfl⟩
      have hm : monogon (t, s) = (pos 1 1 (2 * π * t), monogonHeight (2 * π * t) + s / 4) := by
        simp [monogon, band]
        ring
      have h0 : 0 ≤ 2 * π * t := by positivity
      have h4 : 2 * π * t ≤ 2 * π := by nlinarith
      have hlow : 3 / 2 < 2 * π * t := by
        by_contra h
        rw [not_lt] at h
        refine hq ?_
        rw [hm, monogonHeight, smoothTransition.zero_of_nonpos (by linarith)]
        refine band_mem_chart (y := 0) (by simp) ?_ (by simp) ?_ <;> rw [abs_le] <;>
          constructor <;> linarith [hs.1, hs.2]
      have hhigh : 2 * π * t < 2 * π - 3 / 2 := by
        by_contra h
        rw [not_lt] at h
        refine hq ?_
        rw [hm, monogonHeight, smoothTransition.one_of_one_le (by linarith),
          show 2 * π * t = 2 * π * t - 2 * π + ((1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
          pos_add_int_mul_two_pi]
        refine band_mem_chart (y := 0) (by simp) ?_ (by simp) ?_ <;> rw [abs_le] <;>
          constructor <;> linarith [hs.1, hs.2]
      rcases le_total (2 * π * t) π with h | h
      · have ht' : t + 1 / 2 ∈ Icc (0 : ℝ) 1 := by
          constructor <;> nlinarith [pi_pos]
        refine ⟨(t + 1 / 2, s), ⟨ht', hs⟩, ?_⟩
        have e1 : θ (t + 1 / 2) = 2 * π * t := by simp only [hθ]; ring
        rw [hb0 _ ht', e1, Skein.RogerYang.Plane.hill_eq_zero (by nlinarith),
          resolutionHeight_of_one_le (by linarith), hm]
        simp
      · have ht' : t - 1 / 2 ∈ Icc (0 : ℝ) 1 := by
          constructor <;> nlinarith [pi_pos]
        refine ⟨(t - 1 / 2, s), ⟨ht', hs⟩, ?_⟩
        have e1 : θ (t - 1 / 2) = 2 * π * t + ((-1 : ℤ) : ℝ) * (2 * π) := by
          simp only [hθ]; push_cast; ring
        rw [hb0 _ ht', e1, pos_add_int_mul_two_pi,
          Skein.RogerYang.Plane.hill_eq_zero (by push_cast; nlinarith), hm,
          resolutionHeight_of_le_neg_one (by push_cast; linarith), monogonHeight,
          smoothTransition.one_of_one_le (by linarith)]
        norm_num
    · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
      have hfar : 3 < |2 * θ t| := by
        by_contra h
        exact hq (hB t ht s hs (not_lt.1 h))
      have hθI : θ t ∈ Icc (-π) π := two_pi_mul_add_neg_pi_mem ht
      rcases lt_abs.1 hfar with h | h
      · refine ⟨(t - 1 / 2, s), ⟨⟨?_, by linarith [ht.2]⟩, hs⟩, ?_⟩
        · simp only [hθ] at h
          nlinarith
        · rw [hb0 t ht, Skein.RogerYang.Plane.hill_eq_zero (by nlinarith),
            resolutionHeight_of_one_le (by linarith)]
          have e1 : 2 * π * (t - 1 / 2) = θ t := by simp only [hθ]; ring
          simp only [monogon, band, e1]
          refine Prod.ext (by simp) ?_
          dsimp only
          ring
      · refine ⟨(t + 1 / 2, s), ⟨⟨by linarith [ht.1], ?_⟩, hs⟩, ?_⟩
        · simp only [hθ] at h
          nlinarith
        · rw [hb0 t ht, Skein.RogerYang.Plane.hill_eq_zero (by nlinarith),
            resolutionHeight_of_le_neg_one (by linarith)]
          have e1 : 2 * π * (t + 1 / 2) = θ t + ((1 : ℤ) : ℝ) * (2 * π) := by
            simp only [hθ]; push_cast; ring
          simp only [monogon, band, e1, monogonHeight, add_zero, zero_mul]
          rw [smoothTransition.one_of_one_le (by push_cast; linarith [hθI.1])]
          refine Prod.ext (by simp [pos]) ?_
          dsimp only
          ring
  · refine ⟨1, 0, fun u _ => b (smoothTransition u), _, hD, fun u _ =>
      hP _ ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩, ?_, ?_⟩
    · simp only [smoothTransition.zero]
      exact (hset 0).symm
    · simp only [smoothTransition.one]
      exact (hset 1).symm
  · have hb1 : ∀ t s, b 1 (t, s) = (pos (1 - κ) (l * ((3 + s) / 2)) (θ t), 0) := fun t s => by
      simp [hb, band, hθ]
      ring_nf
    ext q
    constructor
    · rintro ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
      refine ⟨!₂[(3 + s) / 2 * sin (θ t), -((3 + s) / 2 * cos (θ t)), 0], ?_, ?_⟩
      · have hsq : (3 + s) / 2 * sin (θ t) * ((3 + s) / 2 * sin (θ t)) +
            (3 + s) / 2 * cos (θ t) * ((3 + s) / 2 * cos (θ t)) = (3 + s) / 2 * ((3 + s) / 2) := by
          linear_combination (3 + s) / 2 * ((3 + s) / 2) * sin_sq_add_cos_sq (θ t)
        refine ⟨by simp, ?_, ?_⟩ <;> simp <;> nlinarith [hs.1, hs.2]
      · rw [hb1]
        refine Prod.ext ?_ (by simp [RibbonCurl.split])
        ext i
        fin_cases i <;> simp [RibbonCurl.split, pos, point] <;> ring
    · rintro ⟨p, ⟨hp2, hp1, hp4⟩, rfl⟩
      set z : ℂ := ⟨-p 1, p 0⟩ with hz
      have hn : ‖z‖ ^ 2 = p 0 * p 0 + p 1 * p 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [hz]
        ring
      have hn1 : 1 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
      have hn2 : ‖z‖ ≤ 2 := by nlinarith [norm_nonneg z]
      have ha := Complex.arg_mem_Ioc z
      refine ⟨((z.arg + π) / (2 * π), 2 * ‖z‖ - 3),
        ⟨⟨div_nonneg (by linarith [ha.1]) (by linarith),
          (div_le_one two_pi_pos).2 (by linarith [ha.2])⟩, by linarith, by linarith⟩, ?_⟩
      have e0 : θ ((z.arg + π) / (2 * π)) = z.arg := by
        simp only [hθ, mul_div_cancel₀ _ two_pi_pos.ne']
        ring
      rw [hb1, e0, show (3 + (2 * ‖z‖ - 3)) / 2 = ‖z‖ by ring]
      refine Prod.ext ?_ (by simp [RibbonCurl.split, hp2])
      have hcos : ‖z‖ * cos z.arg = -p 1 := Complex.norm_mul_cos_arg z
      have hsin : ‖z‖ * sin z.arg = p 0 := Complex.norm_mul_sin_arg z
      ext i
      fin_cases i <;> simp [RibbonCurl.split, pos, point, mul_assoc, hcos, hsin]

/-- The monogon, its two resolutions at the puncture and the flat annuli to which these are
isotopic: a trivial loop for the resolution on the left of the higher strand, a loop around the
puncture for the other one. -/
theorem exists_monogon_links {Lp : Link ({point 0 0} : Set E2)}
    (hLp : Lp.1 = monogon '' bandRect) :
    ∃ Ll Lr T P : Link ({point 0 0} : Set E2),
      (∃ φ : E3 → E2 × ℝ,
        (IsOrientedBall (thickenedOrientation (Manifold.Orientation.euclidean 2)) φ ∧
          ∃ (ψ : ℝ × ℝ → E2) (h : ℝ → ℝ), StrictMono h ∧ ψ (0, 0) = point 0 0 ∧
            (∀ p, φ p = (ψ (p 0, p 1), h (p 2))) ∧
            ∀ p ∈ standardBall, ((φ p).1 ∈ ({point 0 0} : Set E2) ↔ p 0 = 0 ∧ p 1 = 0)) ∧
        Lp.1 ∩ φ '' standardBall = φ '' (({p | p 1 = 0 ∧ p 0 ≤ 0 ∧ |p 2 - 1| ≤ 1 / 4} ∪
          {p | p 1 = 0 ∧ 0 ≤ p 0 ∧ |p 2 + 1| ≤ 1 / 4}) ∩ standardBall) ∧
        Ll.1 ∩ φ '' standardBall = φ '' ({p | p 1 = 1 * hill (p 0) ∧
          |p 2 - (1 - 2 * Real.smoothTransition ((p 0 + 1) / 2))| ≤ 1 / 4} ∩ standardBall) ∧
        Lr.1 ∩ φ '' standardBall = φ '' ({p | p 1 = -1 * hill (p 0) ∧
          |p 2 - (1 - 2 * Real.smoothTransition ((p 0 + 1) / 2))| ≤ 1 / 4} ∩ standardBall) ∧
        Lp.1 \ φ '' standardBall = Ll.1 \ φ '' standardBall ∧
        Lp.1 \ φ '' standardBall = Lr.1 \ φ '' standardBall) ∧
      Ll.IsotopicB T ∧ Lr.IsotopicB P ∧
      (∃ φ : E3 → E2 × ℝ,
        IsOrientedBall (thickenedOrientation (Manifold.Orientation.euclidean 2)) φ ∧
        (∀ p ∈ standardBall, (φ p).1 ∉ ({point 0 0} : Set E2)) ∧
        Disjoint (φ '' standardBall) (∅ : Set (E2 × ℝ)) ∧ T.1 = ∅ ∪ φ '' standardAnnulus) ∧
      ∃ φ : E3 → E2 × ℝ,
        (IsOrientedBall (thickenedOrientation (Manifold.Orientation.euclidean 2)) φ ∧
          ∃ (ψ : ℝ × ℝ → E2) (h : ℝ → ℝ), StrictMono h ∧ ψ (0, 0) = point 0 0 ∧
            (∀ p, φ p = (ψ (p 0, p 1), h (p 2))) ∧
            ∀ p ∈ standardBall, ((φ p).1 ∈ ({point 0 0} : Set E2) ↔ p 0 = 0 ∧ p 1 = 0)) ∧
        Disjoint (φ '' standardBall) (∅ : Set (E2 × ℝ)) ∧ P.1 = ∅ ∪ φ '' standardAnnulus := by
  have hexp : exp (-1 / 2 : ℝ) < 1 := exp_lt_one_iff.2 (by norm_num)
  have hexp' : 1 < exp (-(-1) / 2 : ℝ) := one_lt_exp_iff.2 (by norm_num)
  obtain ⟨Ll, T, hl1, hl2, hl3, hT⟩ := exists_resolution (e := 1) (κ := 0) (l := 1 / 8)
    abs_one ⟨le_rfl, zero_le_one⟩ (by norm_num) fun τ hτ s hs => by
      have h1 : τ * (1 / 8 / 2) * s ≤ τ * (1 / 8 / 2) :=
        mul_le_of_le_one_right (by nlinarith [hτ.1]) (abs_le.1 hs).2
      refine ne_of_lt ?_
      rcases eq_or_lt_of_le hτ.2 with rfl | h
      · linarith
      · nlinarith [hτ.1, mul_lt_mul_of_pos_left hexp (sub_pos.2 h)]
  obtain ⟨Lr, P, hr1, hr2, hr3, hP⟩ := exists_resolution (e := -1) (κ := 1) (l := 1)
    (by norm_num) ⟨zero_le_one, le_rfl⟩ one_pos fun τ hτ s hs => by
      have h1 : τ * (1 / 2) * (-1) ≤ τ * (1 / 2) * s :=
        mul_le_mul_of_nonneg_left (abs_le.1 hs).1 (by linarith [hτ.1])
      refine ne_of_gt ?_
      rcases eq_or_lt_of_le hτ.2 with rfl | h
      · linarith
      · nlinarith [hτ.1, mul_lt_mul_of_pos_left hexp' (sub_pos.2 h)]
  refine ⟨Ll, Lr, T, P, ⟨chart, isBall_chart, ?_, hl1, hr1, ?_, ?_⟩, hl3, hr3,
    ⟨_, isOrientedBall_splitEuclidean.comp_affine_of_injective RibbonCurl.injective_split
      (!₂[0, 1 - 0, 0] : E3) (by norm_num : (0 : ℝ) < 1 / 8), fun p hp h => ?_,
      disjoint_empty _, hT.trans (empty_union _).symm⟩,
    ⟨RibbonCurl.split, ⟨isOrientedBall_splitEuclidean, fun x => point x.1 x.2, id, strictMono_id,
      rfl, fun p => rfl, fun p _ => point_eq_iff⟩, disjoint_empty _, ?_⟩⟩
  · rw [hLp, monogon_inter_chart]
  · rw [hLp, hl2]
  · rw [hLp, hr2]
  · have := (point_eq_iff.1 (h : point _ _ = point 0 0)).2
    simp at this
    linarith [(abs_le.1 (hp 1)).1]
  · refine hP.trans ((Eq.trans ?_ (empty_union _).symm))
    congr 1
    funext p
    congr 1
    ext i
    fin_cases i <;> simp

end Skein.RogerYang.Monogon.Resolution

end
