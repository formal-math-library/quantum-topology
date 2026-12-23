/-
The standard surface of genus two off a circle, unrolled.
-/
import Canon.Lemmas.Port.Topology.Plane.BandStraightening
import Canon.Lemmas.Surface.GenusTwoHumphries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Real.Sign

/-!
# The standard surface of genus two off the right hole, unrolled

Off the circle of the right hole the standard surface of genus two is the double of an annulus
less two discs, so the plane less the points `(k + 1/2, n + 1/2)` modulo `2ℤ × ℤ`: the first
coordinate runs from the left hole to the outer seam and back, the second round the left hole,
the left section of the plane `y = 0` being the level lines. Near the centre of the right hole the
point of the annulus is straightened to a linear function of the coordinates, and on the lower
sheet given a half turn, so that small circles round two adjacent centres run alike to the hole.

## Main results

* `Manifold3.SeifertIsotopy.GenusTwoUnroll.image_unroll`
* `Manifold3.SeifertIsotopy.GenusTwoUnroll.unroll_eq_iff`
* `Manifold3.SeifertIsotopy.isConnected_compl_cutCurves`
-/

open Set Function Topology Metric
open Surface Surface.GenusTwo
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The centres of the unit squares. -/
def squareCentres : Set (ℝ × ℝ) :=
  {z | ∃ k n : ℤ, z = ((k : ℝ) + 1 / 2, (n : ℝ) + 1 / 2)}

namespace GenusTwoUnroll

/-- The distance from the centre of the left hole to the outer seam in a direction. -/
def exitRadius (e : Circle) : ℝ :=
  (e : ℂ).re / 2 + Real.sqrt ((e : ℂ).re ^ 2 / 4 + 3 / 4)

/-- The direction of a second coordinate. -/
def direction (v : ℝ) : Circle :=
  Circle.exp (2 * π * v - π)

/-- The height between the left hole and the outer seam of a first coordinate. -/
def level (u : ℝ) : ℝ :=
  Real.arccos (Real.cos (π * u)) / π

/-- The part of the ray of a level. -/
def share (s : ℝ) : ℝ :=
  s + s * (1 - s) / 2

/-- The distance from the centre of the left hole. -/
def radius (x : ℝ × ℝ) : ℝ :=
  1 / 6 + share (level x.1) * (exitRadius (direction x.2) - 1 / 6)

/-- The point of the ray in the annulus between the left hole and the outer seam. -/
def rayPoint (x : ℝ × ℝ) : ℂ :=
  -1 / 2 + (radius x : ℂ) * (direction x.2 : ℂ)

/-- The widened distance from the centre of the right hole. -/
def widen (t : ℝ) : ℝ :=
  max t (1 / 6 + t / 3)

/-- The map opening the centre of the right hole into its circle. -/
def openHole (p : ℂ) : ℂ :=
  1 / 2 + ((widen ‖p - 1 / 2‖ / ‖p - 1 / 2‖ : ℝ) : ℂ) * (p - 1 / 2)

theorem continuous_direction : Continuous direction := by
  unfold direction
  fun_prop

theorem continuous_exitRadius : Continuous exitRadius := by
  unfold exitRadius
  fun_prop

theorem continuous_level : Continuous level := by
  unfold level
  fun_prop

theorem continuous_rayPoint : Continuous rayPoint := by
  have := continuous_direction
  have := continuous_exitRadius
  have := continuous_level
  unfold rayPoint radius share
  fun_prop

theorem level_mem (u : ℝ) : level u ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩

theorem share_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : share s ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hs
  unfold share
  constructor <;> nlinarith

theorem share_injOn : InjOn share (Icc 0 1) := by
  rintro s ⟨hs0, hs1⟩ t ⟨ht0, ht1⟩ h
  unfold share at h
  have hm : (s - t) * (3 - s - t) = 0 := by linear_combination 2 * h
  rcases mul_eq_zero.1 hm with h' | h' <;> linarith

theorem re_mem (e : Circle) : (e : ℂ).re ∈ Icc (-1 : ℝ) 1 := by
  have := re_sq_add_im_sq e
  constructor <;> nlinarith [sq_nonneg (e : ℂ).im]

theorem exitRadius_ge (e : Circle) : 1 / 2 ≤ exitRadius e := by
  obtain ⟨h1, h2⟩ := re_mem e
  unfold exitRadius
  have h : (1 - (e : ℂ).re) / 2 ≤ Real.sqrt ((e : ℂ).re ^ 2 / 4 + 3 / 4) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

/-- The exit is on the outer seam, the far intersection of the ray with it. -/
theorem norm_sq_ray (e : Circle) (ρ : ℝ) :
    (-1 / 2 + ρ * (e : ℂ).re) ^ 2 + (ρ * (e : ℂ).im) ^ 2 - 1 =
      (ρ - exitRadius e) * (ρ - ((e : ℂ).re - exitRadius e)) := by
  have h1 := re_sq_add_im_sq e
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ (e : ℂ).re ^ 2 / 4 + 3 / 4 by positivity)
  unfold exitRadius
  linear_combination ρ ^ 2 * h1 + h2

theorem far_root_neg (e : Circle) : (e : ℂ).re - exitRadius e < 0 := by
  unfold exitRadius
  have h : (e : ℂ).re / 2 < Real.sqrt ((e : ℂ).re ^ 2 / 4 + 3 / 4) := by
    rcases le_or_gt 0 ((e : ℂ).re) with h | h
    · exact Real.lt_sqrt_of_sq_lt (by nlinarith)
    · have := Real.sqrt_nonneg ((e : ℂ).re ^ 2 / 4 + 3 / 4)
      linarith
  linarith

theorem radius_mem (x : ℝ × ℝ) : radius x ∈ Icc (1 / 6 : ℝ) (exitRadius (direction x.2)) := by
  obtain ⟨h0, h1⟩ := share_mem (level_mem x.1)
  have hR := exitRadius_ge (direction x.2)
  unfold radius
  constructor <;> nlinarith

/-- The ray point avoids the left hole and stays in the disc. -/
theorem rayPoint_mem (x : ℝ × ℝ) :
    1 / 36 ≤ ((rayPoint x).re + 1 / 2) ^ 2 + (rayPoint x).im ^ 2 ∧
      (rayPoint x).re ^ 2 + (rayPoint x).im ^ 2 ≤ 1 := by
  obtain ⟨h0, h1⟩ := radius_mem x
  have hre : (rayPoint x).re = -1 / 2 + radius x * (direction x.2 : ℂ).re := by
    simp [rayPoint]
  have him : (rayPoint x).im = radius x * (direction x.2 : ℂ).im := by simp [rayPoint]
  have hu := re_sq_add_im_sq (direction x.2)
  have hr := norm_sq_ray (direction x.2) (radius x)
  have hn := far_root_neg (direction x.2)
  rw [hre, him]
  refine ⟨?_, ?_⟩
  · have : (-1 / 2 + radius x * (direction x.2 : ℂ).re + 1 / 2) ^ 2 +
        (radius x * (direction x.2 : ℂ).im) ^ 2 = radius x ^ 2 := by
      linear_combination radius x ^ 2 * hu
    nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.2 h1)
      (show (0 : ℝ) ≤ radius x - ((direction x.2 : ℂ).re - exitRadius (direction x.2)) by linarith)]

theorem widen_eq_self {t : ℝ} (h : 1 / 4 ≤ t) : widen t = t :=
  max_eq_left (by linarith)

theorem widen_gt {t : ℝ} (h : 0 < t) : 1 / 6 < widen t := by
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  linarith

theorem widen_lt {t : ℝ} (h : t < 1 / 4) : widen t < 1 / 4 :=
  max_lt h (by linarith)

theorem widen_strictMono : StrictMono widen := fun a b h =>
  max_lt_max h (by linarith)

theorem openHole_of_far {p : ℂ} (h : 1 / 4 ≤ ‖p - 1 / 2‖) : openHole p = p := by
  have h0 : ‖p - 1 / 2‖ ≠ 0 := by linarith
  rw [openHole, widen_eq_self h, div_self h0]
  push_cast
  ring

theorem norm_openHole_sub {p : ℂ} (h : p ≠ 1 / 2) :
    ‖openHole p - 1 / 2‖ = widen ‖p - 1 / 2‖ := by
  have h0 : 0 < ‖p - 1 / 2‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  have hw := widen_gt h0
  rw [openHole, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h0.ne']

theorem continuousOn_openHole : ContinuousOn openHole {(1 / 2 : ℂ)}ᶜ := by
  unfold openHole widen
  refine continuousOn_const.add (ContinuousOn.mul ?_ (by fun_prop))
  refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
  intro p hp
  exact norm_ne_zero_iff.2 (sub_ne_zero.2 hp)

theorem sq_norm_sub_half (w : ℂ) : ‖w - 1 / 2‖ ^ 2 = (w.re - 1 / 2) ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- Near the right hole the plane is inside the disc and far from the left hole. -/
theorem bounds_of_near {w : ℂ} (h : ‖w - 1 / 2‖ < 1 / 4) :
    w.re ^ 2 + w.im ^ 2 < 1 ∧ 1 / 36 < (w.re + 1 / 2) ^ 2 + w.im ^ 2 ∧ 1 / 4 < w.re := by
  have h2 := sq_norm_sub_half w
  have h0 := norm_nonneg (w - 1 / 2)
  have hre : |w.re - 1 / 2| ≤ ‖w - 1 / 2‖ := by simpa using Complex.abs_re_le_norm (w - 1 / 2)
  obtain ⟨ha, hb⟩ := abs_le.1 hre
  have hr : 1 / 4 < w.re := by linarith
  exact ⟨by nlinarith, by nlinarith, hr⟩

theorem sin_eq_zero_of_level {u : ℝ} (h : level u = 0 ∨ level u = 1) : Real.sin (π * u) = 0 := by
  have hc : Real.cos (π * u) ^ 2 = 1 := by
    have hcos : Real.cos (π * u) = Real.cos (π * level u) := by
      rw [level, mul_div_cancel₀ _ Real.pi_ne_zero,
        Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)]
    rcases h with h | h <;> rw [hcos, h] <;> simp
  have := Real.sin_sq_add_cos_sq (π * u)
  exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)

theorem level_eq_of_cos {u w : ℝ} (h : Real.cos (π * u) = Real.cos (π * w)) :
    level u = level w := by
  rw [level, level, h]

theorem cos_eq_of_level {u w : ℝ} (h : level u = level w) :
    Real.cos (π * u) = Real.cos (π * w) := by
  rw [level, level, div_left_inj' Real.pi_ne_zero] at h
  rw [← Real.cos_arccos (Real.neg_one_le_cos (π * u)) (Real.cos_le_one _), h,
    Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)]

theorem rayPoint_eq_half_iff (x : ℝ × ℝ) : rayPoint x = 1 / 2 ↔ x ∈ squareCentres := by
  constructor
  · intro h
    have hre : -1 / 2 + radius x * (direction x.2 : ℂ).re = 1 / 2 := by
      simpa [rayPoint] using congrArg Complex.re h
    have him : radius x * (direction x.2 : ℂ).im = 0 := by
      simpa [rayPoint] using congrArg Complex.im h
    have hr := (radius_mem x).1
    have hd : (direction x.2 : ℂ).im = 0 := (mul_eq_zero.1 him).resolve_left (by linarith)
    have hu := re_sq_add_im_sq (direction x.2)
    rw [hd] at hu
    have hd1 : (direction x.2 : ℂ).re = 1 := by nlinarith
    have he : direction x.2 = 1 := Circle.ext (Complex.ext (by simpa using hd1) (by simpa using hd))
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 he
    have hv : x.2 = (n : ℝ) + 1 / 2 := by
      have hpi := Real.pi_pos
      have h0 : (x.2 - ((n : ℝ) + 1 / 2)) * (2 * π) = 0 := by linear_combination hn
      linarith [(mul_eq_zero.1 h0).resolve_right (by positivity)]
    have hE : exitRadius (direction x.2) = 3 / 2 := by
      rw [he]; unfold exitRadius
      norm_num [Real.sqrt_one]
    have hs : share (level x.1) = share (1 / 2) := by
      rw [hd1] at hre
      unfold radius at hre
      rw [hE] at hre
      unfold share at hre ⊢
      linarith
    have hl := share_injOn (level_mem x.1) ⟨by norm_num, by norm_num⟩ hs
    have hc : Real.cos (π * x.1) = 0 := by
      rw [← Real.cos_arccos (Real.neg_one_le_cos (π * x.1)) (Real.cos_le_one _),
        show Real.arccos (Real.cos (π * x.1)) = π * level x.1 by
          rw [level, mul_div_cancel₀ _ Real.pi_ne_zero], hl,
        show π * (1 / 2) = π / 2 by ring, Real.cos_pi_div_two]
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hc
    refine ⟨k, n, Prod.ext ?_ hv⟩
    have h0 : (x.1 - ((k : ℝ) + 1 / 2)) * π = 0 := by linear_combination hk
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right Real.pi_ne_zero)
  · rintro ⟨k, n, rfl⟩
    have he : direction ((n : ℝ) + 1 / 2) = 1 :=
      Circle.exp_eq_one.2 ⟨n, by ring⟩
    have hE : exitRadius (1 : Circle) = 3 / 2 := by
      unfold exitRadius; norm_num [Real.sqrt_one]
    have hc : Real.cos (π * ((k : ℝ) + 1 / 2)) = 0 := Real.cos_eq_zero_iff.2 ⟨k, by ring⟩
    have hl : level ((k : ℝ) + 1 / 2) = 1 / 2 := by
      rw [level, hc, Real.arccos_zero]; field_simp
    simp only [rayPoint, radius, he, hE, hl, share]
    norm_num

/-- Where the sign vanishes the ray point is on a seam, far from the right hole. -/
theorem seam_ray {x : ℝ × ℝ} (h0 : Real.sin (π * x.1) = 0) :
    1 / 4 ≤ ‖rayPoint x - 1 / 2‖ ∧ prof (rayPoint x) = 0 := by
  have hl : level x.1 = 0 ∨ level x.1 = 1 := by
    rcases Real.sin_eq_zero_iff_cos_eq.1 h0 with h | h
    · left; rw [level, h, Real.arccos_one, zero_div]
    · right; rw [level, h, Real.arccos_neg_one, div_self Real.pi_ne_zero]
  have hu := re_sq_add_im_sq (direction x.2)
  have hre : (rayPoint x).re = -1 / 2 + radius x * (direction x.2 : ℂ).re := by
    simp [rayPoint]
  have him : (rayPoint x).im = radius x * (direction x.2 : ℂ).im := by simp [rayPoint]
  have hfar : 1 / 4 ≤ ‖rayPoint x - 1 / 2‖ := by
    by_contra h
    obtain ⟨hb1, hb2, -⟩ := bounds_of_near (not_le.1 h)
    rw [hre, him] at hb1 hb2
    rcases hl with hl | hl
    · rw [show radius x = 1 / 6 by simp [radius, share, hl]] at hb2
      nlinarith
    · have hr := norm_sq_ray (direction x.2) (radius x)
      rw [show radius x = exitRadius (direction x.2) by simp [radius, share, hl]] at hb1 hr
      nlinarith
  refine ⟨hfar, ?_⟩
  unfold prof
  rcases hl with h | h
  · refine mul_eq_zero_of_right _ (mul_eq_zero_of_left ?_ _)
    rw [hre, him, show radius x = 1 / 6 by simp [radius, share, h]]
    linear_combination (1 / 36) * hu
  · refine mul_eq_zero_of_left ?_ _
    rw [hre, him, show radius x = exitRadius (direction x.2) by simp [radius, share, h]]
    linear_combination -norm_sq_ray (direction x.2) (exitRadius (direction x.2))

theorem rayPoint_inj {x y : ℝ × ℝ} (h : rayPoint x = rayPoint y) :
    level x.1 = level y.1 ∧ ∃ m : ℤ, y.2 = x.2 + m := by
  have hr : ∀ z : ℝ × ℝ, ‖rayPoint z + 1 / 2‖ = radius z := fun z => by
    rw [rayPoint, show (-1 / 2 : ℂ) + (radius z : ℂ) * (direction z.2 : ℂ) + 1 / 2 =
      (radius z : ℂ) * (direction z.2 : ℂ) by ring, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by linarith [(radius_mem z).1])]
  have hrad : radius x = radius y := by rw [← hr, ← hr, h]
  have hd : direction x.2 = direction y.2 := by
    have hne : (radius x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [(radius_mem x).1])
    simp only [rayPoint, ← hrad, add_right_inj] at h
    exact Circle.ext (mul_left_cancel₀ hne h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hd.symm
  refine ⟨share_injOn (level_mem _) (level_mem _) ?_, m, ?_⟩
  · have h1 := hrad
    unfold radius at h1
    rw [← hd] at h1
    refine mul_right_cancel₀ (b := exitRadius (direction x.2) - 1 / 6) ?_ (by linarith)
    linarith [exitRadius_ge (direction x.2)]
  · have h0 : (y.2 - (x.2 + m)) * (2 * π) = 0 := by linear_combination hm
    linarith [(mul_eq_zero.1 h0).resolve_right (by positivity)]

/-- A plane map supported near the right hole that makes the ray point linear near its centre. -/
theorem exists_straightening : ∃ (P : ℂ ≃ₜ ℂ) (L : ℂ ≃L[ℝ] ℂ) (r : ℝ), 0 < r ∧ r < 1 / 4 ∧
    P (1 / 2) = 1 / 2 ∧ (∀ p : ℂ, 1 / 4 ≤ ‖p - 1 / 2‖ → P p = p) ∧
    ∀ z : ℂ, ‖z‖ ≤ r → P (rayPoint (1 / 2 + z.re, 1 / 2 + z.im)) = 1 / 2 + L z := by
  let F : ℂ → ℂ := fun z => rayPoint (1 / 2 + z.re, 1 / 2 + z.im)
  have hF : Continuous F := continuous_rayPoint.comp (by fun_prop)
  have hF0 : F 0 = 1 / 2 := (rayPoint_eq_half_iff _).2 ⟨0, 0, by simp⟩
  obtain ⟨e, he, hball⟩ := Metric.continuousAt_iff.1 hF.continuousAt (1 / 4) (by norm_num)
  set ρ := min (e / 4) (1 / 16)
  have hρ : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hscale : ∀ z ∈ closedBall (0 : ℂ) 2, ‖(ρ : ℂ) * z‖ < e ∧ ‖(ρ : ℂ) * z‖ < 1 / 4 := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    have h1 := min_le_left (e / 4) (1 / 16 : ℝ)
    have h2 := min_le_right (e / 4) (1 / 16 : ℝ)
    constructor <;> nlinarith [norm_nonneg z]
  have hinj : InjOn (fun z => F (ρ * z)) (closedBall 0 2) := by
    intro z hz w hw h
    obtain ⟨hl, m, hm⟩ := rayPoint_inj h
    simp only at hl hm
    obtain ⟨a1, a2⟩ := abs_le.1 ((Complex.abs_re_le_norm _).trans (hscale z hz).2.le)
    obtain ⟨b1, b2⟩ := abs_le.1 ((Complex.abs_re_le_norm _).trans (hscale w hw).2.le)
    obtain ⟨c1, c2⟩ := abs_le.1 ((Complex.abs_im_le_norm _).trans (hscale z hz).2.le)
    obtain ⟨d1, d2⟩ := abs_le.1 ((Complex.abs_im_le_norm _).trans (hscale w hw).2.le)
    have hlev : ∀ a : ℝ, a ∈ Icc (0 : ℝ) 1 → level a = a := fun a ha => by
      rw [level, Real.arccos_cos (mul_nonneg Real.pi_pos.le ha.1)
        (mul_le_of_le_one_right Real.pi_pos.le ha.2), mul_div_cancel_left₀ _ Real.pi_ne_zero]
    rw [hlev _ ⟨by linarith, by linarith⟩, hlev _ ⟨by linarith, by linarith⟩] at hl
    have h1 : (-1 : ℝ) < m := by linarith
    have h2 : (m : ℝ) < 1 := by linarith
    have h1' : -1 < m := by exact_mod_cast h1
    have h2' : m < 1 := by exact_mod_cast h2
    obtain rfl : m = 0 := by omega
    have hzw : (ρ : ℂ) * z = ρ * w :=
      Complex.ext (by linarith) (by push_cast at hm; linarith)
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') hzw
  obtain ⟨P, L, hP, hL⟩ := Port.exists_homeomorph_straighten_disc
    (G := fun z => F (ρ * z)) (hF.comp (by fun_prop)).continuousOn hinj
  simp only [mul_zero, hF0] at hL
  have hne : (ρ : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne')
  refine ⟨P, (ContinuousLinearEquiv.smulLeft (Units.mk0 ρ⁻¹ (inv_ne_zero hρ.ne'))).trans L, ρ, hρ,
    (min_le_right _ _).trans_lt (by norm_num), ?_, fun p hp => hP p ?_, fun z hz => ?_⟩
  · simpa [hF0] using hL 0 (by norm_num)
  · rintro ⟨z, hz, rfl⟩
    have := hball (x := (ρ : ℂ) * z)
      (by rw [dist_zero_right]; exact (hscale z (ball_subset_closedBall hz)).1)
    rw [hF0, dist_eq_norm] at this
    linarith
  · have hz' : ρ⁻¹ • z ∈ closedBall (0 : ℂ) (3 / 2) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le),
        inv_mul_le_iff₀ hρ]
      linarith
    have := hL _ hz'
    rw [show (ρ : ℂ) * (ρ⁻¹ • z) = z by
      rw [Complex.real_smul, ← mul_assoc, Complex.ofReal_inv,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne'), one_mul]] at this
    exact this

/-- The straightening near the right hole. -/
def straighten : ℂ ≃ₜ ℂ :=
  exists_straightening.choose

/-- Its linear part in the coordinates. -/
def linearPart : ℂ ≃L[ℝ] ℂ :=
  exists_straightening.choose_spec.choose

/-- The radius within which it is linear. -/
def linearRadius : ℝ :=
  exists_straightening.choose_spec.choose_spec.choose

theorem straightening_spec : 0 < linearRadius ∧ linearRadius < 1 / 4 ∧
    straighten (1 / 2) = 1 / 2 ∧ (∀ p : ℂ, 1 / 4 ≤ ‖p - 1 / 2‖ → straighten p = p) ∧
    ∀ z : ℂ, ‖z‖ ≤ linearRadius →
      straighten (rayPoint (1 / 2 + z.re, 1 / 2 + z.im)) = 1 / 2 + linearPart z :=
  exists_straightening.choose_spec.choose_spec.choose_spec

/-- The angle of the half turn at a distance from the centre of the right hole. -/
def turnAngle (t : ℝ) : ℝ :=
  π * max 0 (min 1 ((1 / 4 - t) * 8))

/-- The half turn about the centre of the right hole, still outside radius `1/4`. -/
def turn : ℂ ≃ₜ ℂ where
  toFun p := 1 / 2 + (Circle.exp (turnAngle ‖p - 1 / 2‖) : ℂ) * (p - 1 / 2)
  invFun p := 1 / 2 + (Circle.exp (-turnAngle ‖p - 1 / 2‖) : ℂ) * (p - 1 / 2)
  left_inv p := by
    simp only [add_sub_cancel_left, norm_mul, Circle.norm_coe, one_mul, ← mul_assoc,
      ← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, Circle.coe_one,
      add_sub_cancel]
  right_inv p := by
    simp only [add_sub_cancel_left, norm_mul, Circle.norm_coe, one_mul, ← mul_assoc,
      ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, Circle.coe_one,
      add_sub_cancel]
  continuous_toFun := by unfold turnAngle; fun_prop
  continuous_invFun := by unfold turnAngle; fun_prop

theorem turn_of_far {p : ℂ} (h : 1 / 4 ≤ ‖p - 1 / 2‖) : turn p = p := by
  show 1 / 2 + (Circle.exp (turnAngle ‖p - 1 / 2‖) : ℂ) * (p - 1 / 2) = p
  rw [turnAngle, max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero, Circle.exp_zero,
    Circle.coe_one, one_mul, add_sub_cancel]

theorem turn_of_near {p : ℂ} (h : ‖p - 1 / 2‖ ≤ 1 / 8) : turn p = 1 / 2 - (p - 1 / 2) := by
  show 1 / 2 + (Circle.exp (turnAngle ‖p - 1 / 2‖) : ℂ) * (p - 1 / 2) = _
  rw [turnAngle, min_eq_left (by linarith), max_eq_right zero_le_one, mul_one, Circle.coe_exp,
    Complex.exp_pi_mul_I]
  ring

/-- The point of the annulus, straightened, and turned on the lower sheet. -/
def annulusPoint (x : ℝ × ℝ) : ℂ :=
  if 0 ≤ Real.sin (π * x.1) then straighten (rayPoint x) else turn (straighten (rayPoint x))

/-- A homeomorphism fixed away from the right hole keeps its neighbourhood. -/
theorem norm_lt_iff_of_fixed {e : ℂ ≃ₜ ℂ} (he : ∀ p : ℂ, 1 / 4 ≤ ‖p - 1 / 2‖ → e p = p) (p : ℂ) :
    ‖e p - 1 / 2‖ < 1 / 4 ↔ ‖p - 1 / 2‖ < 1 / 4 := by
  constructor <;> intro h
  · by_contra hp
    rw [he p (not_lt.1 hp)] at h
    exact hp h
  · by_contra hp
    rw [e.injective (he _ (not_lt.1 hp))] at hp
    exact hp h

theorem annulusPoint_far_iff (x : ℝ × ℝ) :
    1 / 4 ≤ ‖annulusPoint x - 1 / 2‖ ↔ 1 / 4 ≤ ‖rayPoint x - 1 / 2‖ := by
  rw [← not_lt, ← not_lt, annulusPoint]
  split_ifs
  · rw [norm_lt_iff_of_fixed straightening_spec.2.2.2.1]
  · rw [norm_lt_iff_of_fixed fun p => turn_of_far, norm_lt_iff_of_fixed straightening_spec.2.2.2.1]

theorem annulusPoint_of_far {x : ℝ × ℝ} (h : 1 / 4 ≤ ‖rayPoint x - 1 / 2‖) :
    annulusPoint x = rayPoint x := by
  rw [annulusPoint, straightening_spec.2.2.2.1 _ h, turn_of_far h, ite_self]

theorem continuous_annulusPoint : Continuous annulusPoint := by
  have := continuous_rayPoint
  have hs : Continuous fun x : ℝ × ℝ => Real.sin (π * x.1) := by fun_prop
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const hs fun x hx => ?_
  have hfar := (seam_ray hx.symm).1
  rw [straightening_spec.2.2.2.1 _ hfar, turn_of_far hfar]

theorem annulusPoint_eq_half_iff (x : ℝ × ℝ) : annulusPoint x = 1 / 2 ↔ x ∈ squareCentres := by
  obtain ⟨-, -, hfix, -, -⟩ := straightening_spec
  have ht : turn (1 / 2) = 1 / 2 := by rw [turn_of_near (by simp)]; simp
  rw [← rayPoint_eq_half_iff, annulusPoint]
  split_ifs
  · exact ⟨fun h => straighten.injective (h.trans hfix.symm), fun h => by rw [h, hfix]⟩
  · exact ⟨fun h => straighten.injective ((turn.injective (h.trans ht.symm)).trans hfix.symm),
      fun h => by rw [h, hfix, ht]⟩

/-- The annulus point avoids the left hole and stays in the disc. -/
theorem annulusPoint_mem (x : ℝ × ℝ) :
    1 / 36 ≤ ((annulusPoint x).re + 1 / 2) ^ 2 + (annulusPoint x).im ^ 2 ∧
      (annulusPoint x).re ^ 2 + (annulusPoint x).im ^ 2 ≤ 1 := by
  rcases lt_or_ge ‖annulusPoint x - 1 / 2‖ (1 / 4) with h | h
  · exact ⟨(bounds_of_near h).2.1.le, (bounds_of_near h).1.le⟩
  · rw [annulusPoint_of_far ((annulusPoint_far_iff x).1 h)]
    exact rayPoint_mem x

/-- The point of the plane under a pair of coordinates. -/
def planePoint (x : ℝ × ℝ) : ℂ :=
  openHole (annulusPoint x)

/-- The coordinates of the point. -/
def point (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(planePoint x).re, (planePoint x).im,
    Real.sign (Real.sin (π * x.1)) * Real.sqrt (prof (planePoint x))]

/-- The point of the surface, where there is one. -/
def unroll (x : ℝ × ℝ) : Surface.standard 2 :=
  haveI := Classical.propDecidable (point x ∈ Surface.standard 2)
  if h : point x ∈ Surface.standard 2 then ⟨point x, h⟩ else outerLoop 1

/-- The profile of a point of the plane under the annulus. -/
theorem planePoint_spec {x : ℝ × ℝ} (hx : annulusPoint x ≠ 1 / 2) :
    1 / 6 < ‖planePoint x - 1 / 2‖ ∧ 0 ≤ prof (planePoint x) ∧
      (prof (planePoint x) = 0 → planePoint x = rayPoint x ∧
        (radius x = 1 / 6 ∨ radius x = exitRadius (direction x.2))) := by
  have hpos : 0 < ‖annulusPoint x - 1 / 2‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hn : ‖planePoint x - 1 / 2‖ = widen ‖annulusPoint x - 1 / 2‖ := norm_openHole_sub hx
  have h6 : 1 / 6 < ‖planePoint x - 1 / 2‖ := hn ▸ widen_gt hpos
  refine ⟨h6, ?_⟩
  rcases lt_or_ge ‖annulusPoint x - 1 / 2‖ (1 / 4) with h | h
  · have hb := bounds_of_near (w := planePoint x) (hn ▸ widen_lt h)
    have hp : 0 < prof (planePoint x) := (prof_pos_iff _).2 ⟨hb.1, hb.2.1, by
      rw [← sq_norm_sub_half]; nlinarith⟩
    exact ⟨hp.le, fun h0 => absurd h0 hp.ne'⟩
  · have he : planePoint x = annulusPoint x := openHole_of_far h
    obtain ⟨h1, h2⟩ := annulusPoint_mem x
    have h3 : 1 / 36 < ((annulusPoint x).re - 1 / 2) ^ 2 + (annulusPoint x).im ^ 2 := by
      rw [← sq_norm_sub_half]; nlinarith
    have hA : annulusPoint x = rayPoint x := annulusPoint_of_far ((annulusPoint_far_iff x).1 h)
    refine ⟨?_, fun h0 => ⟨he.trans hA, ?_⟩⟩
    · rw [he]
      exact prof_nonneg_of (x := (annulusPoint x).re) (y := (annulusPoint x).im) (by linarith) h1
        h3.le
    · rw [he, hA] at h0
      rw [hA] at h3
      have hu := re_sq_add_im_sq (direction x.2)
      have hre : (rayPoint x).re = -1 / 2 + radius x * (direction x.2 : ℂ).re := by
        simp [rayPoint]
      have him : (rayPoint x).im = radius x * (direction x.2 : ℂ).im := by simp [rayPoint]
      unfold prof at h0
      rcases mul_eq_zero.1 h0 with h0 | h0
      · right
        rw [hre, him] at h0
        have hr := norm_sq_ray (direction x.2) (radius x)
        have hz : (radius x - exitRadius (direction x.2)) *
            (radius x - ((direction x.2 : ℂ).re - exitRadius (direction x.2))) = 0 := by linarith
        have := far_root_neg (direction x.2)
        have := (radius_mem x).1
        rcases mul_eq_zero.1 hz with hz | hz <;> linarith
      · left
        rcases mul_eq_zero.1 h0 with h0 | h0
        · rw [hre, him] at h0
          have hsq : radius x ^ 2 = (1 / 6) ^ 2 := by linear_combination h0 - radius x ^ 2 * hu
          exact (pow_left_inj₀ (by linarith [(radius_mem x).1]) (by norm_num) two_ne_zero).1 hsq
        · linarith

/-- A point whose profile vanishes has no sign. -/
theorem sin_eq_zero_of_prof {x : ℝ × ℝ} (hx : annulusPoint x ≠ 1 / 2)
    (h0 : prof (planePoint x) = 0) : Real.sin (π * x.1) = 0 := by
  refine sin_eq_zero_of_level ?_
  obtain ⟨-, h⟩ := (planePoint_spec hx).2.2 h0
  have hR := exitRadius_ge (direction x.2)
  have hl := level_mem x.1
  rcases h with h | h
  · left
    refine share_injOn hl ⟨le_rfl, zero_le_one⟩ ?_
    have : share (level x.1) * (exitRadius (direction x.2) - 1 / 6) = 0 := by
      unfold radius at h; linarith
    rw [(mul_eq_zero.1 this).resolve_right (by linarith)]
    simp [share]
  · right
    refine share_injOn hl ⟨zero_le_one, le_rfl⟩ ?_
    have : (share (level x.1) - 1) * (exitRadius (direction x.2) - 1 / 6) = 0 := by
      unfold radius at h; linarith
    rw [sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (by linarith))]
    simp [share]

/-- Where the sign vanishes the annulus point is on a seam, far from the right hole. -/
theorem seam_of_sin {x : ℝ × ℝ} (h0 : Real.sin (π * x.1) = 0) :
    1 / 4 ≤ ‖annulusPoint x - 1 / 2‖ ∧ prof (planePoint x) = 0 := by
  obtain ⟨hfar, hz⟩ := seam_ray h0
  rw [planePoint, annulusPoint_of_far hfar, openHole_of_far hfar]
  exact ⟨hfar, hz⟩

theorem mem_standard_point {x : ℝ × ℝ} (hx : annulusPoint x ≠ 1 / 2) :
    point x ∈ Surface.standard 2 := by
  rw [mem_iff]
  show (Real.sign (Real.sin (π * x.1)) * Real.sqrt (prof (planePoint x))) ^ 2 = prof (planePoint x)
  rw [mul_pow, Real.sq_sqrt (planePoint_spec hx).2.1]
  rcases Real.sign_apply_eq (Real.sin (π * x.1)) with h | h | h
  · rw [h]; norm_num
  · rw [h, (seam_of_sin (Real.sign_eq_zero_iff.1 h)).2, mul_zero]
  · rw [h]; norm_num

theorem coe_unroll {x : ℝ × ℝ} (hx : annulusPoint x ≠ 1 / 2) :
    (unroll x : EuclideanSpace ℝ (Fin 3)) = point x := by
  rw [unroll, dif_pos (mem_standard_point hx)]

theorem proj_unroll {x : ℝ × ℝ} (hx : annulusPoint x ≠ 1 / 2) :
    proj (unroll x) = planePoint x := by
  apply Complex.ext
  · show (unroll x : EuclideanSpace ℝ (Fin 3)) 0 = _
    rw [coe_unroll hx]; rfl
  · show (unroll x : EuclideanSpace ℝ (Fin 3)) 1 = _
    rw [coe_unroll hx]; rfl

theorem continuousOn_unroll : ContinuousOn unroll squareCentresᶜ := by
  have hne : ∀ x ∈ squareCentresᶜ, annulusPoint x ≠ 1 / 2 := fun x hx h =>
    hx ((annulusPoint_eq_half_iff x).1 h)
  have hP : ContinuousOn planePoint squareCentresᶜ :=
    continuousOn_openHole.comp continuous_annulusPoint.continuousOn fun x hx => hne x hx
  have hs : ContinuousOn (fun x : ℝ × ℝ =>
      Real.sign (Real.sin (π * x.1)) * Real.sqrt (prof (planePoint x))) squareCentresᶜ := by
    intro x hx
    have hq : ContinuousWithinAt (fun y => Real.sqrt (prof (planePoint y))) squareCentresᶜ x :=
      (Real.continuous_sqrt.comp continuous_prof).continuousAt.comp_continuousWithinAt (hP x hx)
    by_cases h0 : Real.sin (π * x.1) = 0
    · have hz : Real.sqrt (prof (planePoint x)) = 0 := by
        rw [(seam_of_sin h0).2, Real.sqrt_zero]
      have hq' := hq.tendsto
      rw [hz] at hq'
      show Filter.Tendsto _ _ (𝓝 (_ * Real.sqrt (prof (planePoint x))))
      rw [hz, mul_zero]
      refine squeeze_zero_norm (fun y => ?_) hq'
      rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_of_le_one_left (Real.sqrt_nonneg _) ?_
      rcases Real.sign_apply_eq (Real.sin (π * y.1)) with h | h | h <;> simp [h]
    · have hc : ContinuousAt (fun y : ℝ × ℝ => Real.sign (Real.sin (π * y.1))) x := by
        have hc : Continuous fun y : ℝ × ℝ => Real.sin (π * y.1) := by fun_prop
        rcases lt_or_gt_of_ne h0 with h | h
        · exact (continuousAt_const (y := (-1 : ℝ))).congr
            ((hc.continuousAt.eventually_lt continuousAt_const h).mono fun y hy =>
              (Real.sign_of_neg hy).symm)
        · exact (continuousAt_const (y := (1 : ℝ))).congr
            ((continuousAt_const.eventually_lt hc.continuousAt h).mono fun y hy =>
              (Real.sign_of_pos hy).symm)
      exact hc.continuousWithinAt.mul hq
  have hpt : ContinuousOn point squareCentresᶜ := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    · simpa [Function.comp_def] using Complex.continuous_re.comp_continuousOn hP
    · simpa [Function.comp_def] using Complex.continuous_im.comp_continuousOn hP
    · simpa using hs
  rw [continuousOn_iff_continuous_domRestrict]
  have : squareCentresᶜ.domRestrict unroll =
      fun x : (squareCentresᶜ : Set (ℝ × ℝ)) =>
        (⟨point x, mem_standard_point (hne x x.2)⟩ : Surface.standard 2) := by
    funext x
    exact Subtype.ext (coe_unroll (hne x x.2))
  rw [this]
  exact (continuousOn_iff_continuous_domRestrict.1 hpt).subtype_mk _

theorem unroll_eq_iff {x y : ℝ × ℝ} (hx : x ∉ squareCentres) (hy : y ∉ squareCentres) :
    unroll x = unroll y ↔ ∃ i j : ℤ, y = x + (2 * (i : ℝ), (j : ℝ)) := by
  have hx' : annulusPoint x ≠ 1 / 2 := fun h => hx ((annulusPoint_eq_half_iff x).1 h)
  have hy' : annulusPoint y ≠ 1 / 2 := fun h => hy ((annulusPoint_eq_half_iff y).1 h)
  constructor
  · intro h
    have hp : planePoint x = planePoint y := by rw [← proj_unroll hx', h, proj_unroll hy']
    have hn : ‖annulusPoint x - 1 / 2‖ = ‖annulusPoint y - 1 / 2‖ := by
      refine widen_strictMono.injective ?_
      rw [← norm_openHole_sub hx', ← norm_openHole_sub hy']
      exact congrArg (fun w : ℂ => ‖w - 1 / 2‖) hp
    have hA : annulusPoint x = annulusPoint y := by
      have h0 : 0 < ‖annulusPoint x - 1 / 2‖ := norm_pos_iff.2 (sub_ne_zero.2 hx')
      have hw : ((widen ‖annulusPoint x - 1 / 2‖ / ‖annulusPoint x - 1 / 2‖ : ℝ) : ℂ) ≠ 0 := by
        have := widen_gt h0
        exact Complex.ofReal_ne_zero.2 (by positivity)
      simp only [planePoint, openHole, ← hn, add_right_inj] at hp
      exact sub_left_inj.1 (mul_left_cancel₀ hw hp)
    have hz : Real.sign (Real.sin (π * x.1)) * Real.sqrt (prof (planePoint x)) =
        Real.sign (Real.sin (π * y.1)) * Real.sqrt (prof (planePoint y)) := by
      have h2 := congrArg (fun q : Surface.standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 2) h
      simp only [coe_unroll hx', coe_unroll hy'] at h2
      simpa [point] using h2
    have hsign : Real.sign (Real.sin (π * x.1)) = Real.sign (Real.sin (π * y.1)) := by
      rcases (planePoint_spec hx').2.1.lt_or_eq with hp0 | hp0
      · rw [← hp] at hz
        exact mul_right_cancel₀ (Real.sqrt_ne_zero'.2 hp0) hz
      · rw [sin_eq_zero_of_prof hx' hp0.symm, sin_eq_zero_of_prof hy' (hp ▸ hp0.symm)]
    have hbranch : 0 ≤ Real.sin (π * x.1) ↔ 0 ≤ Real.sin (π * y.1) := by
      constructor <;> intro h0 <;> by_contra h1
      · have := Real.sign_of_neg (not_le.1 h1)
        rcases h0.lt_or_eq with h0 | h0
        · rw [Real.sign_of_pos h0] at hsign; linarith
        · rw [← h0, Real.sign_zero] at hsign; linarith
      · have := Real.sign_of_neg (not_le.1 h1)
        rcases h0.lt_or_eq with h0 | h0
        · rw [Real.sign_of_pos h0] at hsign; linarith
        · rw [← h0, Real.sign_zero] at hsign; linarith
    have hray : rayPoint x = rayPoint y := by
      have h1 := hA
      simp only [annulusPoint, hbranch] at h1
      split_ifs at h1
      · exact straighten.injective h1
      · exact straighten.injective (turn.injective h1)
    obtain ⟨hl, m, hv⟩ := rayPoint_inj hray
    have hc := cos_eq_of_level hl
    have hs : Real.sin (π * x.1) = Real.sin (π * y.1) := by
      have hsq : Real.sin (π * x.1) ^ 2 = Real.sin (π * y.1) ^ 2 := by
        rw [Real.sin_sq, Real.sin_sq, hc]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h' | h'
      · exact h'
      rw [h', Real.sign_neg] at hsign
      have : Real.sign (Real.sin (π * y.1)) = 0 := by linarith
      rw [h', Real.sign_eq_zero_iff.1 this, neg_zero]
    obtain ⟨i, hi⟩ : ∃ i : ℤ, π * y.1 = π * x.1 + i * (2 * π) := by
      refine Circle.exp_eq_exp.1 (Circle.ext ?_)
      apply Complex.ext
      · rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_re, hc]
      · rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
          Complex.exp_ofReal_mul_I_im, hs]
    refine ⟨i, m, Prod.ext ?_ hv⟩
    have h0 : (y.1 - (x.1 + 2 * i)) * π = 0 := by linear_combination hi
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right Real.pi_ne_zero)
  · rintro ⟨i, j, rfl⟩
    have hu : π * (x + (2 * (i : ℝ), (j : ℝ))).1 = π * x.1 + i * (2 * π) := by
      simp only [Prod.fst_add]; ring
    have hd : direction (x + (2 * (i : ℝ), (j : ℝ))).2 = direction x.2 :=
      Circle.exp_eq_exp.2 ⟨j, by simp only [Prod.snd_add]; ring⟩
    have hl : level (x + (2 * (i : ℝ), (j : ℝ))).1 = level x.1 :=
      level_eq_of_cos (by rw [hu, Real.cos_add_int_mul_two_pi])
    have hp : planePoint (x + (2 * (i : ℝ), (j : ℝ))) = planePoint x := by
      simp only [planePoint, annulusPoint, rayPoint, radius, hd, hl, hu, Real.sin_add_int_mul_two_pi]
    refine Subtype.ext ?_
    rw [coe_unroll hx', coe_unroll hy', point, point, hp, hu, Real.sin_add_int_mul_two_pi]

/-- The distance to the centre of the right hole before it was opened. -/
def holeDistance (q : Surface.standard 2) : ℝ :=
  min ‖proj q - 1 / 2‖ (3 * ‖proj q - 1 / 2‖ - 1 / 2)

theorem holeDistance_unroll {x : ℝ × ℝ} (hx : x ∉ squareCentres) :
    holeDistance (unroll x) = ‖annulusPoint x - 1 / 2‖ := by
  have hx' : annulusPoint x ≠ 1 / 2 := fun h => hx ((annulusPoint_eq_half_iff x).1 h)
  rw [holeDistance, proj_unroll hx', planePoint, norm_openHole_sub hx', widen]
  set t := ‖annulusPoint x - 1 / 2‖
  rcases le_total t (1 / 4) with h | h
  · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    ring
  · rw [max_eq_left (by linarith), min_eq_left (by linarith)]

/-- The rays fill the disc off the left hole. -/
theorem exists_rayPoint_eq {p : ℂ} (hp1 : 1 / 36 ≤ (p.re + 1 / 2) ^ 2 + p.im ^ 2)
    (hp2 : p.re ^ 2 + p.im ^ 2 ≤ 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ v, ∀ u : ℝ, (u = s ∨ u = -s) → rayPoint (u, v) = p := by
  set ρ := ‖p + 1 / 2‖
  have hρ : ρ ^ 2 = (p.re + 1 / 2) ^ 2 + p.im ^ 2 := by
    simp only [ρ]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have hρ6 : 1 / 6 ≤ ρ := by nlinarith [norm_nonneg (p + 1 / 2), hp1]
  have hρ0 : (ρ : ℝ) ≠ 0 := by linarith
  set φ := Complex.arg (p + 1 / 2)
  set v := φ / (2 * π) + 1 / 2
  have hdir : direction v = Circle.exp φ := by
    refine congrArg Circle.exp ?_
    simp only [v]
    field_simp
    ring
  have hpe : -1 / 2 + (ρ : ℂ) * (direction v : ℂ) = p := by
    rw [hdir, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
    ring
  have hpre : p.re = -1 / 2 + ρ * (direction v : ℂ).re := by rw [← hpe]; simp
  have hpim : p.im = ρ * (direction v : ℂ).im := by rw [← hpe]; simp
  set R := exitRadius (direction v)
  have hR := exitRadius_ge (direction v)
  have hρR : ρ ≤ R := by
    have hray := norm_sq_ray (direction v) ρ
    rw [← hpre, ← hpim] at hray
    have hn := far_root_neg (direction v)
    by_contra h
    rw [not_le] at h
    nlinarith [hp2]
  obtain ⟨s, hs, hsv⟩ : ∃ s ∈ Icc (0 : ℝ) 1, share s = (ρ - 1 / 6) / (R - 1 / 6) :=
    intermediate_value_Icc zero_le_one (by unfold share; fun_prop : Continuous share).continuousOn
      ⟨by simp only [share]; norm_num; exact div_nonneg (by linarith) (by linarith),
        by simp only [share]; norm_num; exact (div_le_one (by linarith)).2 (by linarith)⟩
  have hlev : ∀ u : ℝ, (u = s ∨ u = -s) → level u = s := by
    intro u hu
    rw [level, show Real.cos (π * u) = Real.cos (π * s) by
      rcases hu with rfl | rfl <;> simp [Real.cos_neg],
      Real.arccos_cos (mul_nonneg Real.pi_pos.le hs.1) (mul_le_of_le_one_right Real.pi_pos.le hs.2),
      mul_div_cancel_left₀ _ Real.pi_ne_zero]
  have hann : ∀ u : ℝ, (u = s ∨ u = -s) → rayPoint (u, v) = p := by
    intro u hu
    rw [rayPoint, radius, hlev u hu, hsv, div_mul_cancel₀ _ (by linarith : R - 1 / 6 ≠ 0)]
    push_cast
    simpa using hpe
  exact ⟨s, hs, v, hann⟩

theorem image_unroll : unroll '' squareCentresᶜ = (range (holeLoop 2 1))ᶜ := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩ hq
    have hx' : annulusPoint x ≠ 1 / 2 := fun h => hx ((annulusPoint_eq_half_iff x).1 h)
    have h := ((mem_range_holeLoop_iff 1 _).1 hq).2
    rw [holeCentre_one] at h
    have h6 := (planePoint_spec hx').1
    rw [← proj_unroll hx'] at h6
    have hsq := sq_norm_sub_half (proj (unroll x))
    simp only [proj] at hsq h6
    nlinarith
  · intro hq
    set w := proj q with hw
    obtain ⟨hd, hl, hr⟩ := sheet_bounds q
    have hz := sq_height q
    rw [← hw] at hz
    have hr' : 1 / 36 ≤ ‖w - 1 / 2‖ ^ 2 := by rw [sq_norm_sub_half]; exact hr
    have h6 : 1 / 6 < ‖w - 1 / 2‖ := by
      by_contra h
      rw [not_lt] at h
      have he : ‖w - 1 / 2‖ ^ 2 = 1 / 36 := le_antisymm (by nlinarith [norm_nonneg (w - 1 / 2)]) hr'
      refine hq ((mem_range_holeLoop_iff 1 q).2 ⟨?_, ?_⟩)
      · have : prof w = 0 := by
          rw [sq_norm_sub_half] at he
          unfold prof
          rw [he]
          ring
        rw [this] at hz
        exact pow_eq_zero_iff two_ne_zero |>.1 hz
      · rw [holeCentre_one]
        rw [sq_norm_sub_half] at he
        exact he
    set t' := ‖w - 1 / 2‖
    set t := min t' (3 * t' - 1 / 2)
    have ht : 0 < t := lt_min (by linarith) (by linarith)
    set p : ℂ := 1 / 2 + ((t / t' : ℝ) : ℂ) * (w - 1 / 2)
    have hpn : ‖p - 1 / 2‖ = t := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact div_mul_cancel₀ _ (by linarith)
    have hwid : widen t = t' := by
      simp only [t, widen]
      rcases le_total t' (1 / 4) with h | h
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
      · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    have hopen : openHole p = w := by
      rw [openHole, hpn, hwid, add_sub_cancel_left, ← mul_assoc, ← Complex.ofReal_mul,
        show t' / t * (t / t') = 1 by
          rw [div_mul_div_cancel₀ ht.ne', div_self (by linarith : t' ≠ 0)],
        Complex.ofReal_one, one_mul, add_sub_cancel]
    have hp : 1 / 36 ≤ (p.re + 1 / 2) ^ 2 + p.im ^ 2 ∧ p.re ^ 2 + p.im ^ 2 ≤ 1 := by
      rcases lt_or_ge ‖p - 1 / 2‖ (1 / 4) with h | h
      · exact ⟨(bounds_of_near h).2.1.le, (bounds_of_near h).1.le⟩
      · rw [openHole_of_far h] at hopen
        rw [hopen]
        exact ⟨hl, by simp only [hw, proj]; linarith⟩
    obtain ⟨Q, hQfix, hQ⟩ : ∃ Q : ℂ ≃ₜ ℂ, (∀ p : ℂ, 1 / 4 ≤ ‖p - 1 / 2‖ → Q p = p) ∧
        ∀ p : ℂ, Q p = if 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2 then straighten p
          else turn (straighten p) := by
      obtain ⟨-, -, -, hS, -⟩ := straightening_spec
      by_cases h : 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2
      · exact ⟨straighten, hS, fun p => by rw [if_pos h]⟩
      · refine ⟨straighten.trans turn, fun p hp => ?_, fun p => by rw [if_neg h]; rfl⟩
        show turn (straighten p) = p
        rw [hS p hp, turn_of_far hp]
    set p' := Q.symm p
    have hQp : Q p' = p := Q.apply_symm_apply p
    have hp : 1 / 36 ≤ (p'.re + 1 / 2) ^ 2 + p'.im ^ 2 ∧ p'.re ^ 2 + p'.im ^ 2 ≤ 1 := by
      rcases lt_or_ge ‖p' - 1 / 2‖ (1 / 4) with h | h
      · exact ⟨(bounds_of_near h).2.1.le, (bounds_of_near h).1.le⟩
      · rw [← hQfix p' h, hQp]; exact hp
    clear_value p'
    obtain ⟨s, hs, v, hann⟩ := exists_rayPoint_eq hp.1 hp.2
    have hpne : p ≠ 1 / 2 := fun h => by
      rw [h, sub_self, norm_zero] at hpn; linarith
    obtain ⟨u, hu, hsgn, hA⟩ : ∃ u : ℝ, (u = s ∨ u = -s) ∧
        Real.sign (Real.sin (π * u)) * Real.sqrt (prof w) = (q : EuclideanSpace ℝ (Fin 3)) 2 ∧
        annulusPoint (u, v) = p := by
      by_cases h0 : prof w = 0
      · rw [h0] at hz
        have hz0 : (q : EuclideanSpace ℝ (Fin 3)) 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 hz
        have hfar : 1 / 4 ≤ ‖p - 1 / 2‖ := by
          by_contra h
          have h' : ‖w - 1 / 2‖ < 1 / 4 := by
            rw [← hopen, norm_openHole_sub hpne]; exact widen_lt (not_le.1 h)
          have := (prof_pos_iff w).2 ⟨(bounds_of_near h').1, (bounds_of_near h').2.1,
            by rw [← sq_norm_sub_half]; nlinarith⟩
          linarith
        have hpp : p' = p := by
          rw [← Q.injective.eq_iff, hQp, hQfix p hfar]
        refine ⟨s, Or.inl rfl, by rw [h0, hz0]; simp, ?_⟩
        rw [annulusPoint_of_far (by rw [hann s (Or.inl rfl), hpp]; exact hfar),
          hann s (Or.inl rfl), hpp]
      have hne0 : (q : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 := fun h => h0 (by rw [← hz, h]; ring)
      have hsin : Real.sin (π * s) ≠ 0 := fun h => h0 (by
        obtain ⟨hfar, hp0⟩ := seam_ray (x := (s, v)) h
        rw [hann s (Or.inl rfl)] at hfar hp0
        have hpp : p = p' := hQp.symm.trans (hQfix p' hfar)
        rw [← hopen, hpp, openHole_of_far hfar]
        exact hp0)
      have hpos : 0 < Real.sin (π * s) := lt_of_le_of_ne
        (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hs.1)
          (mul_le_of_le_one_right Real.pi_pos.le hs.2)) hsin.symm
      rcases lt_or_gt_of_ne hne0 with h | h
      · have hneg : Real.sin (π * -s) < 0 := by
          rw [mul_neg, Real.sin_neg]; exact neg_neg_of_pos hpos
        refine ⟨-s, Or.inr rfl, ?_, ?_⟩
        · rw [Real.sign_of_neg hneg, ← hz, Real.sqrt_sq_eq_abs, abs_of_neg h]
          ring
        · rw [annulusPoint, if_neg (not_le.2 hneg), hann _ (Or.inr rfl), ← hQp, hQ,
            if_neg (not_le.2 h)]
      · refine ⟨s, Or.inl rfl, ?_, ?_⟩
        · rw [Real.sign_of_pos hpos, ← hz, Real.sqrt_sq h.le, one_mul]
        · rw [annulusPoint, if_pos hpos.le, hann _ (Or.inl rfl), ← hQp, hQ, if_pos h.le]
    have hne : annulusPoint (u, v) ≠ 1 / 2 := by rw [hA]; exact hpne
    refine ⟨(u, v), fun h => hne ((annulusPoint_eq_half_iff _).2 h), Subtype.ext ?_⟩
    rw [coe_unroll hne]
    have hpp : planePoint (u, v) = w := by rw [planePoint, hA, hopen]
    refine vec3_ext ?_ ?_ ?_
    · show (planePoint (u, v)).re = _
      rw [hpp, hw]; rfl
    · show (planePoint (u, v)).im = _
      rw [hpp, hw]; rfl
    · show Real.sign (Real.sin (π * u)) * Real.sqrt (prof (planePoint (u, v))) = _
      rw [hpp, hsgn]

theorem mem_section_iff {x : ℝ × ℝ} (hx : x ∉ squareCentres) :
    unroll x ∈ axisSection (-1) (-2 / 3) ↔ ∃ n : ℤ, x.2 = n := by
  have hx' : annulusPoint x ≠ 1 / 2 := fun h => hx ((annulusPoint_eq_half_iff x).1 h)
  have hr := radius_mem x
  show ((unroll x : EuclideanSpace ℝ (Fin 3)) 1 = 0 ∧
    -1 ≤ (unroll x : EuclideanSpace ℝ (Fin 3)) 0 ∧
      (unroll x : EuclideanSpace ℝ (Fin 3)) 0 ≤ -2 / 3) ↔ _
  rw [coe_unroll hx']
  show ((planePoint x).im = 0 ∧ -1 ≤ (planePoint x).re ∧ (planePoint x).re ≤ -2 / 3) ↔ _
  constructor
  · rintro ⟨him, -, hre⟩
    have hfar : 1 / 4 ≤ ‖annulusPoint x - 1 / 2‖ := by
      by_contra h
      rw [not_le] at h
      have := (bounds_of_near (w := planePoint x)
        ((norm_openHole_sub hx').trans_lt (widen_lt h))).2.2
      linarith
    rw [planePoint, openHole_of_far hfar,
      annulusPoint_of_far ((annulusPoint_far_iff x).1 hfar)] at him hre
    have hre' : -1 / 2 + radius x * (direction x.2 : ℂ).re ≤ -2 / 3 := by
      simpa [rayPoint] using hre
    have him' : radius x * (direction x.2 : ℂ).im = 0 := by simpa [rayPoint] using him
    have hd : (direction x.2 : ℂ).im = 0 := (mul_eq_zero.1 him').resolve_left (by linarith [hr.1])
    have hu := re_sq_add_im_sq (direction x.2)
    rw [hd] at hu
    have hd1 : (direction x.2 : ℂ).re = -1 := by nlinarith [hr.1]
    have he : direction x.2 = Circle.exp π :=
      Circle.ext (Complex.ext (by simpa using hd1) (by simpa using hd))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    refine ⟨m + 1, ?_⟩
    have h0 : (x.2 - ((m : ℝ) + 1)) * (2 * π) = 0 := by linear_combination hm
    push_cast
    linarith [(mul_eq_zero.1 h0).resolve_right (by positivity)]
  · rintro ⟨n, hn⟩
    have hd : direction x.2 = Circle.exp π := Circle.exp_eq_exp.2 ⟨n - 1, by
      rw [hn]; push_cast; ring⟩
    have hR : exitRadius (direction x.2) = 1 / 2 := by
      rw [hd]; unfold exitRadius
      norm_num [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.sqrt_one]
    have hA : rayPoint x = ((-1 / 2 - radius x : ℝ) : ℂ) := by
      rw [rayPoint, hd, Circle.coe_exp, Complex.exp_pi_mul_I]
      push_cast
      ring
    rw [hR] at hr
    have hfar : 1 / 4 ≤ ‖annulusPoint x - 1 / 2‖ := by
      rw [annulusPoint_far_iff, hA, show ((-1 / 2 - radius x : ℝ) : ℂ) - 1 / 2 = ((-1 - radius x : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hr.1])]
      linarith [hr.1]
    rw [planePoint, openHole_of_far hfar, annulusPoint_of_far ((annulusPoint_far_iff x).1 hfar),
      hA]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; linarith [hr.2],
      by rw [Complex.ofReal_re]; linarith [hr.1]⟩

/-- The box of one period. -/
def periodBox : Set (ℝ × ℝ) :=
  Icc (-1) 1 ×ˢ Icc 0 1

theorem exists_periodBox (x : ℝ × ℝ) :
    ∃ i j : ℤ, x + (2 * (i : ℝ), (j : ℝ)) ∈ periodBox := by
  refine ⟨-⌊(x.1 + 1) / 2⌋, -⌊x.2⌋, ?_, ?_⟩ <;>
    simp only [Prod.fst_add, Prod.snd_add, mem_Icc] <;> push_cast
  · constructor <;> linarith [Int.floor_le ((x.1 + 1) / 2), Int.lt_floor_add_one ((x.1 + 1) / 2)]
  · constructor <;> linarith [Int.floor_le x.2, Int.lt_floor_add_one x.2]

theorem squareCentres_add_iff (x : ℝ × ℝ) (i j : ℤ) :
    x + (2 * (i : ℝ), (j : ℝ)) ∈ squareCentres ↔ x ∈ squareCentres := by
  constructor
  · rintro ⟨k, n, h⟩
    refine ⟨k - 2 * i, n - j, ?_⟩
    rw [Prod.ext_iff] at h ⊢
    simp only [Prod.fst_add, Prod.snd_add] at h
    push_cast
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · rintro ⟨k, n, rfl⟩
    refine ⟨k + 2 * i, n + j, ?_⟩
    ext <;> simp <;> ring

/-- A closed periodic set off the centres of the squares has compact image. -/
theorem isCompact_image_unroll_of_periodic {S : Set (ℝ × ℝ)} (hcl : IsClosed S)
    (hsub : S ⊆ squareCentresᶜ)
    (hper : ∀ z ∈ S, ∀ i j : ℤ, z + (2 * (i : ℝ), (j : ℝ)) ∈ S) :
    IsCompact (unroll '' S) := by
  have himg : unroll '' S = unroll '' (S ∩ periodBox) := by
    refine (image_mono inter_subset_left).antisymm' ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, j, hij⟩ := exists_periodBox z
    exact ⟨_, ⟨hper z hz i j, hij⟩,
      ((unroll_eq_iff (hsub hz) (hsub (hper z hz i j))).2 ⟨i, j, rfl⟩).symm⟩
  rw [himg]
  exact (((isCompact_Icc.prod isCompact_Icc).inter_left hcl)).image_of_continuousOn
    (continuousOn_unroll.mono fun z hz => hsub hz.1)

theorem isOpen_image_unroll {U : Set (ℝ × ℝ)} (hU : U ⊆ squareCentresᶜ) (hUo : IsOpen U) :
    IsOpen (unroll '' U) := by
  have hd : Continuous holeDistance := by
    have := continuous_proj
    unfold holeDistance
    fun_prop
  set V := ⋃ (i : ℤ) (j : ℤ), (fun z : ℝ × ℝ => z + (2 * (i : ℝ), (j : ℝ))) ⁻¹' U
  have hV : IsOpen V := isOpen_iUnion fun i => isOpen_iUnion fun j => hUo.preimage (by fun_prop)
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, hx, rfl⟩
  have hxc : x ∉ squareCentres := hU hx
  set δ := ‖annulusPoint x - 1 / 2‖ / 2
  have hδ : 0 < δ := half_pos (norm_pos_iff.2
    (sub_ne_zero.2 fun h => hxc ((annulusPoint_eq_half_iff x).1 h)))
  set K := (periodBox ∩ {z | δ ≤ ‖annulusPoint z - 1 / 2‖}) \ V
  have hKsub : K ⊆ squareCentresᶜ := fun z hz h => by
    have := hz.1.2
    rw [mem_ofPred_eq, (annulusPoint_eq_half_iff z).2 h, sub_self, norm_zero] at this
    linarith
  have hK : IsCompact K := by
    refine (((isCompact_Icc.prod isCompact_Icc).inter_right ?_)).diff hV
    exact isClosed_le continuous_const ((continuous_annulusPoint.sub continuous_const).norm)
  have hKc : IsClosed (unroll '' K) :=
    (hK.image_of_continuousOn (continuousOn_unroll.mono hKsub)).isClosed
  refine ⟨({q | δ < holeDistance q} ∩ (range (holeLoop 2 1))ᶜ) \ unroll '' K, ?_,
    (((isOpen_lt continuous_const hd).inter
      (isCompact_range (holeLoop 2 1).continuous).isClosed.isOpen_compl).sdiff hKc),
    ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rintro q ⟨⟨hq, hqr⟩, hqK⟩
    rw [← image_unroll] at hqr
    obtain ⟨z, hz, rfl⟩ := hqr
    obtain ⟨i, j, hij⟩ := exists_periodBox z
    set z' := z + (2 * (i : ℝ), (j : ℝ))
    have hz' : z' ∉ squareCentres := fun h => hz ((squareCentres_add_iff z i j).1 h)
    have heq : unroll z = unroll z' := (unroll_eq_iff hz hz').2 ⟨i, j, rfl⟩
    by_cases hV' : z' ∈ V
    · simp only [V, mem_iUnion, mem_preimage] at hV'
      obtain ⟨i', j', hU'⟩ := hV'
      exact ⟨_, hU', (heq.trans ((unroll_eq_iff hz' (hU hU')).2 ⟨i', j', rfl⟩)).symm⟩
    · refine absurd ⟨z', ⟨⟨hij, ?_⟩, hV'⟩, heq.symm⟩ hqK
      show δ ≤ ‖annulusPoint z' - 1 / 2‖
      rw [← holeDistance_unroll hz', ← heq]
      exact hq.le
  · show δ < holeDistance (unroll x)
    rw [holeDistance_unroll hxc]
    simp only [δ] at hδ ⊢
    linarith
  · rw [← image_unroll]
    exact mem_image_of_mem _ hxc
  · rintro ⟨z, hz, he⟩
    obtain ⟨i, j, hij⟩ := (unroll_eq_iff (hKsub hz) hxc).1 he
    refine hz.2 (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, ?_⟩⟩)
    show z + _ ∈ U
    rwa [← hij]

end GenusTwoUnroll

/-- The left section and the circle of the right hole are disjoint and do not separate. -/
theorem isConnected_compl_cutCurves :
    Disjoint (axisSection (-1) (-2 / 3)) (range (holeLoop 2 1)) ∧
      IsConnected (axisSection (-1) (-2 / 3) ∪ range (holeLoop 2 1))ᶜ := by
  have hd : Disjoint (axisSection (-1) (-2 / 3)) (range (holeLoop 2 1)) :=
    (disjoint_holeLoop_axisSection 1 (Or.inl (by rw [holeCentre_one]; norm_num))).symm
  refine ⟨hd, isConnected_compl_of_subset_axis_or_holes
    ((isClosed_axisSection _ _).union (isCompact_range (holeLoop 2 1).continuous).isClosed)
    ?_ (q₀ := outerLoop 1) ?_ ?_⟩
  · rintro p (⟨h, -⟩ | h) hy
    · exact absurd h hy
    · have := ((mem_range_holeLoop_iff 1 p).1 h).2
      rw [holeCentre_one] at this
      exact Or.inr this
  · show (outerParam 1) 1 = 0
    simp [outerParam]
  · rintro (⟨-, -, h⟩ | h)
    · have h' : (outerParam 1) 0 ≤ -2 / 3 := h
      norm_num [outerParam] at h'
    · have := ((mem_range_holeLoop_iff 1 _).1 h).2
      rw [holeCentre_one] at this
      norm_num [outerLoop, outerParam] at this

end Manifold3.SeifertIsotopy

end
