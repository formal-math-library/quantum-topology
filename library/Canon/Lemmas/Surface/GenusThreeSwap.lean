/-
Curves on the surface of genus three with the sides of the last handle exchanged.
-/
import Canon.Lemmas.Surface.GenusThreeSheets
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The last handle of genus three turned round

On `Surface.standard 3` take small circles below about the three holes, circles above and below
round the first two, and circles above and below round all three.  They cross the sections between
the holes as meridians and joining curves of three handles do.  The upper circle round two holes,
the small circle about the third and the lower circle round all three bound on either side a piece
with another of the curves in it: the sides of the last handle are exchanged.

## Main definitions

* `Surface.GenusThree.small`, `Surface.GenusThree.roundTwo`, `Surface.GenusThree.roundAll`,
  `Surface.GenusThree.middle`: the curves.

## Main results

* `Surface.GenusThree.exists_mem_component`: the pieces are met.
* `Surface.GenusThree.exists_mem_component_first`: they are met by the curves of the first two
  handles, or the circle round all, without the help of the lower circle round two holes.
-/

noncomputable section

open Topology Set

namespace Surface.GenusThree

/-- The centres of the holes. -/
def centre : Fin 3 → ℝ := ![-2 / 3, 0, 2 / 3]

/-- The small circle below about a hole. -/
def small (i : Fin 3) : Set (standard 3) := circle false (centre i : ℂ) (1 / 5)

/-- The circle on a side round the first two holes. -/
def roundTwo (s : Bool) : Set (standard 3) := circle s ((-1 / 3 : ℝ) : ℂ) (3 / 5)

/-- The circle on a side round all holes. -/
def roundAll (s : Bool) : Set (standard 3) := circle s ((0 : ℝ) : ℂ) (97 / 100)

/-- The sections after the three holes. -/
def middle : Fin 3 → Set (standard 3) :=
  ![axisSection (-5 / 9) (-1 / 9), axisSection (1 / 9) (5 / 9), axisSection (7 / 9) 1]

/-- The squared distance to a real point. -/
theorem dist_sq (w : ℂ) (c : ℝ) : dist w (c : ℂ) ^ 2 = (w.re - c) ^ 2 + w.im ^ 2 := by
  rw [dist_eq_norm, GenusTwo.norm_sub_ofReal_sq]

/-- Where the small circles are, the profile is positive. -/
theorem prof_pos_small (i : Fin 3) {w : ℂ} (hw : dist w (centre i : ℂ) = 1 / 5) : 0 < prof w := by
  have e := dist_sq w (centre i)
  rw [hw] at e
  have hx := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg w.im] :
    (w.re - centre i) ^ 2 ≤ (1 / 5) ^ 2) (by norm_num))
  fin_cases i <;> simp [centre] at e hx <;>
    refine (prof_sign w).2 ?_ ?_ ?_ ?_ <;> nlinarith

/-- Where the circles round two holes are, the profile is positive. -/
theorem prof_pos_roundTwo {w : ℂ} (hw : dist w ((-1 / 3 : ℝ) : ℂ) = 3 / 5) : 0 < prof w := by
  have e := dist_sq w (-1 / 3)
  rw [hw] at e
  have hx := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg w.im] :
    (w.re - (-1 / 3)) ^ 2 ≤ (3 / 5) ^ 2) (by norm_num))
  refine (prof_sign w).2 ?_ ?_ ?_ ?_ <;> nlinarith

/-- In a ring inside the rim the profile is positive. -/
theorem prof_pos_ring {w : ℂ} {r : ℝ} (h₁ : 9 / 10 ≤ r) (h₂ : r < 1)
    (hw : dist w ((0 : ℝ) : ℂ) = r) : 0 < prof w := by
  have e := dist_sq w 0
  rw [hw, sub_zero] at e
  have hx := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg w.im] :
    w.re ^ 2 ≤ r ^ 2) (by linarith))
  refine (prof_sign w).2 ?_ ?_ ?_ ?_ <;> nlinarith

/-- The three sections are simple closed curves. -/
theorem isSimpleClosedCurve_middle : ∀ i, IsSimpleClosedCurve (middle i) := by
  intro i
  fin_cases i
  · exact isSimpleClosedCurve_axisSection (m := -1 / 3) (h := 2 / 9) (by norm_num) (by norm_num)
      (by norm_num)
      (R := fun x => (1 - x ^ 2) * (-(x + 7 / 9)) * (x - 1 / 9) * ((x - 2 / 3) ^ 2 - 1 / 81))
      (by fun_prop) (fun x h1 h2 => mul_pos (mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (by nlinarith) (by linarith)) (by linarith)) (by nlinarith))
      (fun x => by simp only [prof]; ring)
  · exact isSimpleClosedCurve_axisSection (m := 1 / 3) (h := 2 / 9) (by norm_num) (by norm_num)
      (by norm_num)
      (R := fun x => (1 - x ^ 2) * (x + 1 / 9) * (7 / 9 - x) * ((x + 2 / 3) ^ 2 - 1 / 81))
      (by fun_prop) (fun x h1 h2 => mul_pos (mul_pos (mul_pos (by nlinarith) (by linarith))
        (by linarith)) (by nlinarith))
      (fun x => by simp only [prof]; ring)
  · exact isSimpleClosedCurve_axisSection (m := 8 / 9) (h := 1 / 9) (by norm_num) (by norm_num)
      (by norm_num)
      (R := fun x => (1 + x) * (x - 5 / 9) * ((x + 2 / 3) ^ 2 - 1 / 81) * (x ^ 2 - 1 / 81))
      (by fun_prop) (fun x h1 h2 => mul_pos (mul_pos (mul_pos (by linarith) (by linarith))
        (by nlinarith)) (by nlinarith))
      (fun x => by simp only [prof]; ring)

/-- Circles in sheets are disjoint if in different sheets, or nested, or apart. -/
theorem disjoint_circle {s t : Bool} {c d : ℝ} {r u : ℝ}
    (h : s ≠ t ∨ |c - d| < |r - u| ∨ r + u < |c - d|) :
    Disjoint (circle s (c : ℂ) r) (circle t (d : ℂ) u) :=
  disjoint_left.2 fun q hq hq' => by
    rcases h with h | h | h
    · have h1 : 0 < (if s then 1 else -1) * (q : EuclideanSpace ℝ (Fin 3)) 2 := hq.1
      have h2 : 0 < (if t then 1 else -1) * (q : EuclideanSpace ℝ (Fin 3)) 2 := hq'.1
      cases s <;> cases t <;> simp at h h1 h2 <;> linarith
    · have hcd : dist (c : ℂ) (d : ℂ) = |c - d| := by
        rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h1 := abs_dist_sub_le (c : ℂ) (d : ℂ) (proj q)
      rw [dist_comm _ (proj q), hq.2, dist_comm _ (proj q), hq'.2, hcd] at h1
      linarith
    · have hcd : dist (c : ℂ) (d : ℂ) = |c - d| := by
        rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h1 := dist_triangle_left (c : ℂ) (d : ℂ) (proj q)
      rw [hq.2, hq'.2, hcd] at h1
      linarith

/-! ### Reaching a further curve -/

/-- The three curves of the first side at the last handle. -/
def side : Set (standard 3) := roundTwo true ∪ small 2 ∪ roundAll false

/-- Curves off `side`. -/
def others : Set (standard 3) := small 0 ∪ small 1 ∪ roundTwo false ∪ roundAll true

/-- The point over `w` on side `s` is joined off `side` to one of the other curves. -/
def Reaches (s : Bool) (w : ℂ) : Prop :=
  ∃ h : 0 ≤ prof w, (connectedComponentIn sideᶜ (lift s ⟨w, h⟩) ∩ others).Nonempty

/-- Off the three circles over which `side` lies. -/
def Clear (s : Bool) (w : ℂ) : Prop :=
  if s then dist w ((-1 / 3 : ℝ) : ℂ) ≠ 3 / 5
  else dist w ((2 / 3 : ℝ) : ℂ) ≠ 1 / 5 ∧ dist w ((0 : ℝ) : ℂ) ≠ 97 / 100

/-- A point over a clear point is off `side`. -/
theorem lift_notMem_side {s : Bool} {w : ℂ} (h : 0 ≤ prof w) (hc : Clear s w) :
    lift s ⟨w, h⟩ ∉ side := by
  have hs : ∀ t c r, lift s ⟨w, h⟩ ∈ circle t c r → t = s ∧ dist w c = r := fun t c r hm => by
    refine ⟨?_, by simpa using hm.2⟩
    have h1 : 0 < (if t then 1 else -1) * ((if s then 1 else -1) * √(prof w)) := hm.1
    have h2 := Real.sqrt_nonneg (prof w)
    cases s <;> cases t <;> simp at h1 ⊢ <;> linarith
  rintro ((hm | hm) | hm)
  · obtain ⟨rfl, e⟩ := hs _ _ _ hm
    exact hc e
  · obtain ⟨rfl, e⟩ := hs _ _ _ hm
    exact hc.1 (by simpa [centre] using e)
  · obtain ⟨rfl, e⟩ := hs _ _ _ hm
    exact hc.2 e

/-- Reaching spreads over connected clear sets of the region. -/
theorem Reaches.spread {s : Bool} {K : Set ℂ} {v w : ℂ} (hv : v ∈ K) (hw : w ∈ K)
    (hK : IsPreconnected K) (hKc : ∀ u ∈ K, 0 ≤ prof u ∧ Clear s u) (h : Reaches s v) :
    Reaches s w := by
  obtain ⟨hv0, hne⟩ := h
  refine ⟨(hKc w hw).1, ?_⟩
  have : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.1 hK
  let f : K → standard 3 := fun u => lift s ⟨u.1, (hKc u.1 u.2).1⟩
  have hf : Continuous f := (continuous_lift s).comp (continuous_subtype_val.subtype_mk _)
  have hsub := (isPreconnected_range hf).subset_connectedComponentIn (mem_range_self ⟨w, hw⟩)
    (F := sideᶜ) (range_subset_iff.2 fun u => lift_notMem_side _ (hKc u.1 u.2).2)
  exact connectedComponentIn_eq (hsub (mem_range_self ⟨v, hv⟩)) ▸ hne

/-- On a seam both sides are one. -/
theorem Reaches.flip {s t : Bool} {w : ℂ} (h0 : prof w = 0) (h : Reaches s w) : Reaches t w := by
  obtain ⟨hw, hne⟩ := h
  refine ⟨hw, ?_⟩
  have e : lift t ⟨w, hw⟩ = lift s ⟨w, hw⟩ :=
    Subtype.ext (GenusTwo.vec3_ext rfl rfl (by simp [height_lift, h0]))
  rwa [e]

/-- A point over one of the other curves reaches it. -/
theorem reaches_of_circle {s : Bool} {c : ℂ} {r : ℝ} {w : ℂ} (hw : 0 < prof w)
    (hd : dist w c = r) (hc : Clear s w) (hU : circle s c r ⊆ others) : Reaches s w := by
  refine ⟨hw.le, _, mem_connectedComponentIn (lift_notMem_side hw.le hc), hU ⟨?_, by simpa⟩⟩
  show 0 < (if s then 1 else -1) * ((if s then 1 else -1) * √(prof w))
  have := Real.sqrt_pos.2 hw
  cases s <;> simpa

/-- A squared distance along a segment is bounded by those at its ends. -/
theorem sq_add_sq_lt {a x y ρ d M : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ d) (hd : 0 < d) (ha : a ^ 2 < M)
    (he : (a + d * x) ^ 2 + (d * y) ^ 2 < M) : (a + ρ * x) ^ 2 + (ρ * y) ^ 2 < M := by
  obtain ⟨t, rfl⟩ : ∃ t, ρ = t * d := ⟨ρ / d, (div_mul_cancel₀ ρ hd.ne').symm⟩
  have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_left h0 hd
  have ht1 : t ≤ 1 := le_of_mul_le_mul_right (by linarith) hd
  have key : (a + t * d * x) ^ 2 + (t * d * y) ^ 2 = (1 - t) * a ^ 2 +
      t * ((a + d * x) ^ 2 + (d * y) ^ 2) - t * (1 - t) * ((d * x) ^ 2 + (d * y) ^ 2) := by ring
  have h1 := mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1))
    (add_nonneg (sq_nonneg (d * x)) (sq_nonneg (d * y)))
  rcases ht0.lt_or_eq with ht | rfl
  · nlinarith [mul_le_mul_of_nonneg_left ha.le (sub_nonneg.2 ht1), mul_lt_mul_of_pos_left he ht]
  · linarith

/-- From an ordinate away from the axis up to a given height the squares grow. -/
theorem exists_away {y Y : ℝ} (h : |y| ≤ Y) :
    ∃ y', y' ^ 2 = Y ^ 2 ∧ ∀ z ∈ uIcc y y', y ^ 2 ≤ z ^ 2 ∧ z ^ 2 ≤ Y ^ 2 := by
  obtain ⟨a1, a2⟩ := abs_le.1 h
  rcases le_total 0 y with hy | hy
  · refine ⟨Y, rfl, fun z hz => ?_⟩
    obtain ⟨h1, h2⟩ := uIcc_of_le a2 ▸ hz
    exact ⟨pow_le_pow_left₀ hy h1 2, pow_le_pow_left₀ (hy.trans h1) h2 2⟩
  · refine ⟨-Y, neg_sq Y, fun z hz => ?_⟩
    obtain ⟨h1, h2⟩ := uIcc_of_ge a1 ▸ hz
    constructor <;> rw [sq_le_sq, abs_of_nonpos (by linarith : z ≤ 0)]
    · rw [abs_of_nonpos hy]; linarith
    · rw [abs_of_nonneg ((abs_nonneg y).trans h)]; linarith

/-- Near the rim the profile is non-negative and the circle round two holes is far. -/
theorem rim_bounds {x y : ℝ} (h₁ : (97 / 100) ^ 2 ≤ x ^ 2 + y ^ 2) (h₂ : x ^ 2 + y ^ 2 ≤ 1) :
    0 ≤ prof ⟨x, y⟩ ∧ (3 / 5) ^ 2 < (x - (-1 / 3)) ^ 2 + y ^ 2 := by
  have hx := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y] : x ^ 2 ≤ 1 ^ 2)
    zero_le_one)
  exact ⟨(prof_sign _).1.2 ⟨h₂, by linarith, by linarith, by linarith⟩, by linarith⟩

/-- A point of squared distance above that of the circle round two holes is outside it. -/
theorem lt_dist_of_sq {v : ℂ} (hv : (3 / 5 : ℝ) ^ 2 < (v.re - (-1 / 3)) ^ 2 + v.im ^ 2) :
    3 / 5 < dist v ((-1 / 3 : ℝ) : ℂ) :=
  lt_of_pow_lt_pow_left₀ 2 dist_nonneg (dist_sq v (-1 / 3) ▸ hv)

/-- A point above on the circle round all holes and outside that round two reaches the former. -/
theorem reaches_roundAll {v : ℂ} (hv : 3 / 5 < dist v ((-1 / 3 : ℝ) : ℂ))
    (hv' : dist v ((0 : ℝ) : ℂ) = 97 / 100) : Reaches true v :=
  reaches_of_circle (prof_pos_ring (by norm_num) (by norm_num) hv') hv' hv.ne'
    fun _ hq => .inr hq

/-- Above, a point near the rim reaches the circle round all holes. -/
theorem reaches_upper_far {w : ℂ} (hw : w.re ^ 2 + w.im ^ 2 ≤ 1)
    (hn : (97 / 100) ^ 2 ≤ w.re ^ 2 + w.im ^ 2) : Reaches true w := by
  set r := √(w.re ^ 2 + w.im ^ 2) with hr
  have hr2 : r ^ 2 = w.re ^ 2 + w.im ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : 97 / 100 ≤ r := Real.le_sqrt_of_sq_le hn
  have key : ∀ u ∈ (fun t : ℝ => t • w) '' Icc (97 / 100 / r) 1,
      0 ≤ prof u ∧ 3 / 5 < dist u ((-1 / 3 : ℝ) : ℂ) := by
    rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩
    have h1' : 97 / 100 ≤ t * r := (div_le_iff₀ (by linarith)).1 h1
    have ht : 0 ≤ t := le_trans (by positivity) h1
    have e : t • w = ⟨t * w.re, t * w.im⟩ := Complex.ext (by simp) (by simp)
    have hsq : (t * w.re) ^ 2 + (t * w.im) ^ 2 = (t * r) ^ 2 := by
      linear_combination -(t ^ 2) * hr2
    have hr1 : r ≤ 1 := Real.sqrt_le_one.2 hw
    obtain ⟨a, b⟩ := rim_bounds (x := t * w.re) (y := t * w.im)
      (hsq ▸ pow_le_pow_left₀ (by norm_num) h1' 2)
      (hsq ▸ pow_le_one₀ (by positivity) (mul_le_one₀ h2 (by linarith) hr1))
    show 0 ≤ prof (t • w) ∧ 3 / 5 < dist (t • w) _
    rw [e]
    exact ⟨a, lt_dist_of_sq b⟩
  have hk : 97 / 100 / r ≤ 1 := (div_le_one (by linarith)).2 hr0
  refine Reaches.spread (K := (fun t : ℝ => t • w) '' Icc (97 / 100 / r) 1)
    ⟨_, left_mem_Icc.2 hk, rfl⟩ ⟨1, right_mem_Icc.2 hk, one_smul ℝ w⟩
    (isPreconnected_Icc.image _ (by fun_prop : Continuous fun t : ℝ => t • w).continuousOn)
    (fun u hu => ⟨(key u hu).1, (key u hu).2.ne'⟩)
    (reaches_roundAll (key _ ⟨_, left_mem_Icc.2 hk, rfl⟩).2 ?_)
  rw [Complex.ofReal_zero, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    show ‖w‖ = r by rw [hr, ← GenusTwo.norm_sq_eq, Real.sqrt_sq (norm_nonneg _)],
    div_mul_cancel₀ _ (by linarith)]

/-- Outside the circle round two holes, a point above reaches the circle round all. -/
theorem reaches_upper_outside {w : ℂ} (hw : 0 ≤ prof w)
    (hd : 3 / 5 < dist w ((-1 / 3 : ℝ) : ℂ)) : Reaches true w := by
  obtain ⟨b1, b2, b3, b4⟩ := (prof_sign w).1.1 hw
  have hd2 : (3 / 5 : ℝ) ^ 2 < (w.re - (-1 / 3)) ^ 2 + w.im ^ 2 :=
    dist_sq w (-1 / 3) ▸ pow_lt_pow_left₀ hd (by norm_num) two_ne_zero
  rcases le_or_gt ((97 / 100) ^ 2) (w.re ^ 2 + w.im ^ 2) with hn | hn
  · exact reaches_upper_far b1 hn
  set Y := √((97 / 100) ^ 2 - w.re ^ 2) with hY
  have hY2 : Y ^ 2 = (97 / 100) ^ 2 - w.re ^ 2 := Real.sq_sqrt (by linarith [sq_nonneg w.im])
  have hYw : |w.im| ≤ Y := abs_le_of_sq_le_sq (by linarith) (Real.sqrt_nonneg _)
  obtain ⟨y', hy', hmono⟩ := exists_away hYw
  have hcont : Continuous fun y : ℝ => (⟨w.re, y⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  refine Reaches.spread (K := (fun y : ℝ => (⟨w.re, y⟩ : ℂ)) '' uIcc w.im y')
    ⟨y', right_mem_uIcc, rfl⟩ ⟨w.im, left_mem_uIcc, Complex.eta w⟩
    (isPreconnected_uIcc.image _ hcont.continuousOn) ?_ (reaches_roundAll ?_ ?_)
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨m1, m2⟩ := hmono y hy
    exact ⟨(prof_sign _).1.2 ⟨by simp only; linarith, by simp only; linarith,
      by simp only; linarith, by simp only; linarith⟩,
      (lt_dist_of_sq (by simp only; linarith)).ne'⟩
  · exact lt_dist_of_sq (by simp only; linarith [(hmono y' right_mem_uIcc).1])
  · refine (pow_left_inj₀ dist_nonneg (by norm_num) two_ne_zero).1 ?_
    rw [dist_sq]
    simp only [hy', hY2]
    ring

/-- Along a ray from a centre of a hole, up to a point inside the circle round two holes, the
profile is non-negative from the rim on. -/
theorem ray_bounds {c x y ρ d : ℝ}
    (hre : c = -2 / 3 ∧ c + d * x ≤ -1 / 3 ∨ c = 0 ∧ -1 / 3 ≤ c + d * x)
    (hu : x ^ 2 + y ^ 2 = 1) (hd : 1 / 9 ≤ d) (h1 : 1 / 9 ≤ ρ) (h2 : ρ ≤ max d (1 / 5))
    (he : (c + d * x - (-1 / 3)) ^ 2 + (d * y) ^ 2 < (3 / 5) ^ 2) :
    (c + ρ * x - (-1 / 3)) ^ 2 + (ρ * y) ^ 2 < (3 / 5) ^ 2 ∧
      0 ≤ prof ⟨c + ρ * x, ρ * y⟩ := by
  have hx := abs_le.1 (abs_le_of_sq_le_sq (by linarith [sq_nonneg y] : x ^ 2 ≤ 1 ^ 2) zero_le_one)
  have hρ0 : (0 : ℝ) ≤ ρ := by linarith
  have hxl := mul_le_mul_of_nonneg_left hx.1 hρ0
  have hxr := mul_le_mul_of_nonneg_left hx.2 hρ0
  have hρ : ρ ^ 2 = (ρ * x) ^ 2 + (ρ * y) ^ 2 := by linear_combination -(ρ ^ 2) * hu
  have hρ2 := pow_le_pow_left₀ (by norm_num) h1 2
  have hca : (c + 1 / 3) ^ 2 = 1 / 9 := by
    rcases hre with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hR : (c + ρ * x - (-1 / 3)) ^ 2 + (ρ * y) ^ 2 < (3 / 5) ^ 2 := by
    rcases le_max_iff.1 h2 with h2 | h2
    · have := sq_add_sq_lt (a := c + 1 / 3) (x := x) (y := y) (M := (3 / 5) ^ 2) hρ0 h2
        (by linarith) (by rw [hca]; norm_num) (by linarith)
      linarith
    · have := pow_le_pow_left₀ hρ0 h2 2
      rcases hre with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> linarith
  have hxb := abs_lt.1 (abs_lt_of_sq_lt_sq
    (by linarith [sq_nonneg (ρ * y)] : (c + ρ * x - (-1 / 3)) ^ 2 < (3 / 5) ^ 2) (by norm_num))
  have hy0 := sq_nonneg (ρ * y)
  refine ⟨hR, (prof_sign _).1.2 ?_⟩
  simp only
  rcases hre with ⟨rfl, hre⟩ | ⟨rfl, hre⟩
  · have hre' : ρ * x ≤ 1 / 3 := by
      rcases le_max_iff.1 h2 with h2 | h2
      · rcases le_total x 0 with hx' | hx'
        · linarith [mul_nonpos_of_nonneg_of_nonpos hρ0 hx']
        · linarith [mul_le_mul_of_nonneg_right h2 hx']
      · linarith
    have hX2 : 1 / 9 ≤ (-2 / 3 + ρ * x) ^ 2 := by
      rw [show (1 : ℝ) / 9 = (1 / 3) ^ 2 by norm_num, sq_le_sq, abs_of_pos (by norm_num : (0:ℝ) <
          1/3),
        abs_of_nonpos (by linarith)]
      linarith
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hre' : -1 / 3 ≤ ρ * x := by
      rcases le_max_iff.1 h2 with h2 | h2
      · rcases le_total 0 x with hx' | hx'
        · linarith [mul_nonneg hρ0 hx']
        · linarith [mul_le_mul_of_nonpos_right h2 hx']
      · linarith
    have hX2 : 1 / 9 ≤ (ρ * x + 2 / 3) ^ 2 := by
      rw [show (1 : ℝ) / 9 = (1 / 3) ^ 2 by norm_num]
      exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have hX3 : 1 / 9 ≤ (ρ * x - 2 / 3) ^ 2 := by
      rw [show (1 : ℝ) / 9 = (1 / 3) ^ 2 by norm_num, sq_le_sq, abs_of_pos (by norm_num : (0:ℝ) <
          1/3),
        abs_of_nonpos (by linarith)]
      linarith
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Inside the circle round two holes both sides are clear. -/
theorem clear_inside (t : Bool) (v : ℂ) (hv : dist v ((-1 / 3 : ℝ) : ℂ) < 3 / 5) : Clear t v := by
  cases t
  · have h2 := pow_lt_pow_left₀ hv dist_nonneg two_ne_zero
    rw [dist_sq] at h2
    have hx := abs_lt.1 (abs_lt_of_sq_lt_sq
      (by linarith [sq_nonneg v.im] : (v.re - (-1 / 3)) ^ 2 < (3 / 5) ^ 2) (by norm_num))
    refine ⟨fun e => ?_, fun e => ?_⟩ <;>
    · have e2 := congrArg (· ^ 2) e
      simp only [dist_sq] at e2
      nlinarith
  · exact hv.ne

/-- Inside the circle round two holes, a point reaches a small circle. -/
theorem reaches_inside (s : Bool) {w : ℂ} (hw : 0 ≤ prof w)
    (hd : dist w ((-1 / 3 : ℝ) : ℂ) < 3 / 5) : Reaches s w := by
  obtain ⟨i, c, hci, hci', hside⟩ : ∃ (i : Fin 3) (c : ℝ), centre i = c ∧ i ≠ 2 ∧
      (c = -2 / 3 ∧ w.re ≤ -1 / 3 ∨ c = 0 ∧ -1 / 3 ≤ w.re) := by
    rcases le_total w.re (-1 / 3) with h | h
    · exact ⟨0, _, rfl, by decide, .inl ⟨rfl, h⟩⟩
    · exact ⟨1, _, rfl, by decide, .inr ⟨rfl, h⟩⟩
  obtain ⟨b1, b2, b3, b4⟩ := (prof_sign w).1.1 hw
  set d := dist w (c : ℂ) with hdef
  have hd2 := dist_sq w c
  rw [← hdef] at hd2
  have hd0 : 1 / 9 ≤ d := by
    refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
    rw [hd2]
    rcases hside with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num <;> linarith
  set u : ℂ := (1 / d) • (w - c) with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, ← hdef]
    field_simp
  let P : ℝ → ℂ := fun ρ => (c : ℂ) + ρ • u
  have hPd : ∀ ρ, 0 ≤ ρ → dist (P ρ) (c : ℂ) = ρ := fun ρ h => by
    simp [P, dist_eq_norm, hun, abs_of_nonneg h]
  have hPw : P d = w := by
    simp only [P, hu, smul_smul]
    rw [mul_one_div_cancel (by linarith), one_smul]
    ring
  have hPcont : Continuous P := by fun_prop
  have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
    rw [← GenusTwo.norm_sq_eq, hun, one_pow]
  have e1 : ∀ ρ, (P ρ).re = c + ρ * u.re := fun ρ => by simp [P]
  have e2 : ∀ ρ, (P ρ).im = ρ * u.im := fun ρ => by simp [P]
  have hm : ∀ ρ, 1 / 9 ≤ ρ → ρ ≤ max d (1 / 5) →
      dist (P ρ) ((-1 / 3 : ℝ) : ℂ) < 3 / 5 ∧ 0 ≤ prof (P ρ) := by
    intro ρ h1 h2
    have hw2 := pow_lt_pow_left₀ hd dist_nonneg two_ne_zero
    rw [← hPw, dist_sq, e1, e2] at hw2
    have hre : c = -2 / 3 ∧ c + d * u.re ≤ -1 / 3 ∨ c = 0 ∧ -1 / 3 ≤ c + d * u.re := by
      rw [← e1 d, hPw]; exact hside
    obtain ⟨a, b⟩ := ray_bounds hre hu2 hd0 h1 h2 hw2
    refine ⟨lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rwa [dist_sq, e1, e2]), ?_⟩
    rwa [show P ρ = ⟨c + ρ * u.re, ρ * u.im⟩ from Complex.ext (e1 ρ) (e2 ρ)]
  have clear : ∀ t v, dist v ((-1 / 3 : ℝ) : ℂ) < 3 / 5 → Clear t v := clear_inside
  have rim : ∀ t, Reaches t (P (1 / 9)) := fun t => by
    refine Reaches.flip (s := false) ?_ ?_
    · have e := dist_sq (P (1 / 9)) c
      rw [hPd _ (by norm_num)] at e
      unfold prof
      rcases hside with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rw [show ((P (1 / 9)).re + 2 / 3) ^ 2 + (P (1 / 9)).im ^ 2 - 1 / 81 = 0 by
          linear_combination -e]
        ring
      · rw [show (P (1 / 9)).re ^ 2 + (P (1 / 9)).im ^ 2 - 1 / 81 = 0 by
          linear_combination -e]
        ring
    · refine Reaches.spread (K := P '' Icc (1 / 9) (1 / 5)) (v := P (1 / 5)) ⟨1 / 5, by norm_num,
          rfl⟩ ⟨1 / 9, by norm_num, rfl⟩
        (isPreconnected_Icc.image P hPcont.continuousOn (s := Icc (1 / 9) (1 / 5))) ?_ ?_
      · rintro _ ⟨ρ, hρ, rfl⟩
        obtain ⟨h1, h2⟩ := hm ρ hρ.1 (hρ.2.trans (le_max_right _ _))
        exact ⟨h2, clear _ _ h1⟩
      · obtain ⟨h1, -⟩ := hm (1 / 5) (by norm_num) (le_max_right _ _)
        refine reaches_of_circle (prof_pos_small i (hci.symm ▸ hPd _ (by norm_num)))
          (hPd _ (by norm_num)) (clear _ _ h1) fun q hq => ?_
        fin_cases i
        · exact .inl (.inl (.inl (by subst hci; exact hq : q ∈ small 0)))
        · exact .inl (.inl (.inr (by subst hci; exact hq : q ∈ small 1)))
        · exact absurd rfl hci'
  refine Reaches.spread (K := P '' Icc (1 / 9) d) (v := P (1 / 9)) ⟨1 / 9, ⟨le_rfl, hd0⟩, rfl⟩ ⟨d,
      ⟨hd0, le_rfl⟩, hPw⟩
    (isPreconnected_Icc.image P hPcont.continuousOn (s := Icc (1 / 9) d)) ?_ (rim s)
  rintro _ ⟨ρ, hρ, rfl⟩
  obtain ⟨h1, h2⟩ := hm ρ hρ.1 (hρ.2.trans (le_max_left _ _))
  exact ⟨h2, clear _ _ h1⟩

/-- Below, off the small circle about the third hole, near the rim means clear. -/
theorem clear_lower {v : ℂ} (h1 : (1 / 5) ^ 2 < (v.re - 2 / 3) ^ 2 + v.im ^ 2)
    (h2 : v.re ^ 2 + v.im ^ 2 < (97 / 100) ^ 2) : Clear false v :=
  ⟨fun e => by have := dist_sq v (2 / 3); rw [e] at this; linarith,
    fun e => by have := dist_sq v 0; rw [e, sub_zero] at this; linarith⟩

/-- Below, a point of the circle of radius `19/20` reaches the lower circle round two holes. -/
theorem reaches_lower_ring {v : ℂ} (hv : v.re ^ 2 + v.im ^ 2 = (19 / 20) ^ 2) :
    Reaches false v := by
  have hmem : ∀ u : ℂ, u.re ^ 2 + u.im ^ 2 = (19 / 20) ^ 2 →
      u ∈ Metric.sphere ((0 : ℝ) : ℂ) (19 / 20) := fun u hu => by
    rw [Metric.mem_sphere, Complex.ofReal_zero, dist_zero_right,
      ← pow_left_inj₀ (norm_nonneg u) (by norm_num) two_ne_zero, GenusTwo.norm_sq_eq, hu]
  refine Reaches.spread (K := Metric.sphere ((0 : ℝ) : ℂ) (19 / 20)) (v := ((-19 / 20 : ℝ) : ℂ))
    (hmem _ (by norm_num [Complex.ofReal_re, Complex.ofReal_im])) (hmem v hv)
    (isConnected_sphere (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) _
      (by norm_num)).isPreconnected ?_ ?_
  · intro u hu
    have hu' : dist u ((0 : ℝ) : ℂ) = 19 / 20 := hu
    have e := dist_sq u 0
    rw [hu', sub_zero] at e
    have hx := abs_le.1 (abs_le_of_sq_le_sq (by linarith [sq_nonneg u.im] :
      u.re ^ 2 ≤ (19 / 20) ^ 2) (by norm_num))
    exact ⟨(prof_pos_ring (by norm_num) (by norm_num) hu').le,
      clear_lower (by linarith) (by linarith)⟩
  · refine Reaches.spread (K := (fun x : ℝ => (x : ℂ)) '' Icc (-19 / 20) (-14 / 15))
      (v := ((-14 / 15 : ℝ) : ℂ)) ⟨_, ⟨by norm_num, le_rfl⟩, rfl⟩ ⟨_, ⟨le_rfl, by norm_num⟩, rfl⟩
      (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn) ?_ ?_
    · rintro _ ⟨x, ⟨x1, x2⟩, rfl⟩
      have hx : 196 / 225 ≤ x ^ 2 ∧ x ^ 2 ≤ (19 / 20) ^ 2 := ⟨by nlinarith, by nlinarith⟩
      refine ⟨(prof_sign _).1.2 ?_, clear_lower ?_ ?_⟩ <;>
        simp only [Complex.ofReal_re, Complex.ofReal_im] <;>
        first | nlinarith | exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · have hd : dist (((-14 / 15 : ℝ)) : ℂ) ((-1 / 3 : ℝ) : ℂ) = 3 / 5 := by
        rw [← pow_left_inj₀ dist_nonneg (by norm_num) two_ne_zero, dist_sq, Complex.ofReal_re,
          Complex.ofReal_im]
        norm_num
      exact reaches_of_circle (prof_pos_roundTwo hd) hd
        (clear_lower (by norm_num [Complex.ofReal_re, Complex.ofReal_im])
          (by norm_num [Complex.ofReal_re, Complex.ofReal_im])) fun _ hq => .inl (.inr hq)

/-- Below, a point off the circles over which `side` lies reaches another curve. -/
theorem reaches_lower {w : ℂ} (hw : 0 < prof w) (hc : Clear false w) : Reaches false w := by
  obtain ⟨b1, b2, b3, b4⟩ := (prof_sign w).1.1 hw.le
  rcases lt_trichotomy (dist w ((-1 / 3 : ℝ) : ℂ)) (3 / 5) with hd | hd | hd
  · exact reaches_inside false hw.le hd
  · exact reaches_of_circle hw hd hc fun _ hq => .inl (.inr hq)
  have hd2 := pow_lt_pow_left₀ hd (by norm_num) two_ne_zero
  rw [dist_sq] at hd2
  set S := w.re ^ 2 + w.im ^ 2 with hS
  set r := √S with hr
  have hr2 : r ^ 2 = S := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hscale : ∀ t : ℝ, (t • w).re ^ 2 + (t • w).im ^ 2 = (t * r) ^ 2 := fun t => by
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
    rw [mul_pow t r, hr2, hS]; ring
  rcases lt_trichotomy ((dist w ((2 / 3 : ℝ) : ℂ))) (1 / 5) with h3 | h3 | h3
  · -- radially to the rim of the third hole, then above
    set δ := dist w ((2 / 3 : ℝ) : ℂ) with hδ
    have hδ2 := dist_sq w (2 / 3)
    rw [← hδ] at hδ2
    have hδ0 : 1 / 9 ≤ δ := le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg (by linarith)
    have key : ∀ v ∈ (fun t : ℝ => ((2 / 3 : ℝ) : ℂ) + t • (w - ((2 / 3 : ℝ) : ℂ))) ''
        Icc (1 / 9 / δ) 1, 0 ≤ prof v ∧ Clear false v ∧ 3 / 5 < dist v ((-1 / 3 : ℝ) : ℂ) ∧
          dist v ((2 / 3 : ℝ) : ℂ) ≤ δ := by
      rintro _ ⟨t, ⟨t1, t2⟩, rfl⟩
      have ht : 0 ≤ t := le_trans (by positivity) t1
      have h1 : 1 / 9 ≤ t * δ := (div_le_iff₀ (by linarith)).1 t1
      set v := ((2 / 3 : ℝ) : ℂ) + t • (w - ((2 / 3 : ℝ) : ℂ)) with hv
      have hvd : dist v ((2 / 3 : ℝ) : ℂ) = t * δ := by
        rw [hv, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht, ← dist_eq_norm]
      have hle : t * δ ≤ δ := mul_le_of_le_one_left dist_nonneg t2
      have e := dist_sq v (2 / 3)
      rw [hvd] at e
      have e1 := pow_le_pow_left₀ (by norm_num) h1 2
      have e2 : (t * δ) ^ 2 < (1 / 5) ^ 2 :=
          pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
      have hx := abs_lt.1 (abs_lt_of_sq_lt_sq (by linarith [sq_nonneg v.im] :
        (v.re - 2 / 3) ^ 2 < (1 / 5) ^ 2) (by norm_num))
      exact ⟨(prof_sign v).1.2 ⟨by linarith, by linarith, by linarith, by linarith⟩,
        ⟨by rw [hvd]; linarith, fun e' => by
          have := dist_sq v 0
          rw [e', sub_zero] at this
          linarith⟩, lt_dist_of_sq (by linarith), hvd.le.trans hle⟩
    have hk : 1 / 9 / δ ≤ 1 := (div_le_one (by linarith)).2 hδ0
    refine Reaches.spread (K := (fun t : ℝ => ((2 / 3 : ℝ) : ℂ) + t • (w - ((2 / 3 : ℝ) : ℂ))) ''
        Icc (1 / 9 / δ) 1) ⟨_, left_mem_Icc.2 hk, rfl⟩
      ⟨1, right_mem_Icc.2 hk, by simp⟩
      (isPreconnected_Icc.image _ (by fun_prop : Continuous fun t : ℝ =>
        ((2 / 3 : ℝ) : ℂ) + t • (w - ((2 / 3 : ℝ) : ℂ))).continuousOn)
      (fun u hu => ⟨(key u hu).1, (key u hu).2.1⟩) ?_
    obtain ⟨ha, -, hb, -⟩ := key _ ⟨_, left_mem_Icc.2 hk, rfl⟩
    refine Reaches.flip ?_ (reaches_upper_outside ha hb)
    have e := dist_sq (((2 / 3 : ℝ) : ℂ) + (1 / 9 / δ) • (w - ((2 / 3 : ℝ) : ℂ))) (2 / 3)
    rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm,
      ← hδ, div_mul_cancel₀ _ (by linarith)] at e
    simp only [prof]
    rw [show (_ - (2 / 3 : ℝ)) ^ 2 + _ - 1 / 81 = 0 from by linear_combination -e]
    ring
  · exact absurd h3 hc.1
  have h32 := pow_lt_pow_left₀ h3 (by norm_num) two_ne_zero
  rw [dist_sq] at h32
  rcases lt_trichotomy S ((97 / 100) ^ 2) with hS' | hS' | hS'
  · rcases le_total ((19 / 20) ^ 2) S with hS'' | hS''
    · -- radially in to the circle of radius `19/20`
      have hr1 : 19 / 20 ≤ r := Real.le_sqrt_of_sq_le hS''
      have hk : 19 / 20 / r ≤ 1 := (div_le_one (by linarith)).2 hr1
      have hr97 : r < 97 / 100 := (Real.sqrt_lt' (by norm_num)).2 hS'
      refine Reaches.spread (K := (fun t : ℝ => t • w) '' Icc (19 / 20 / r) 1)
        ⟨_, left_mem_Icc.2 hk, rfl⟩ ⟨1, right_mem_Icc.2 hk, one_smul ℝ w⟩
        (isPreconnected_Icc.image _ (by fun_prop : Continuous fun t : ℝ => t • w).continuousOn) ?_
        (reaches_lower_ring (by rw [hscale, div_mul_cancel₀ _ (by linarith)]))
      rintro _ ⟨t, ⟨t1, t2⟩, rfl⟩
      have ht : 0 ≤ t := le_trans (by positivity) t1
      have h1 : 19 / 20 ≤ t * r := (div_le_iff₀ (by linarith)).1 t1
      have e1 := pow_le_pow_left₀ (by norm_num) h1 2
      have e2 : (t * r) ^ 2 < (97 / 100) ^ 2 :=
        pow_lt_pow_left₀ ((mul_le_of_le_one_left hr0 t2).trans_lt hr97) (by linarith) two_ne_zero
      have e := hscale t
      have hx := abs_lt.1 (abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (t • w).im] :
        (t • w).re ^ 2 < (97 / 100) ^ 2) (by norm_num))
      exact ⟨(prof_sign _).1.2 ⟨by linarith, by linarith, by linarith, by linarith⟩,
        clear_lower (by linarith) (by linarith)⟩
    · -- away from the axis to that circle
      set Y := √((19 / 20) ^ 2 - w.re ^ 2) with hY
      have hY2 : Y ^ 2 = (19 / 20) ^ 2 - w.re ^ 2 :=
        Real.sq_sqrt (by linarith [sq_nonneg w.im])
      have hYw : |w.im| ≤ Y := abs_le_of_sq_le_sq (by linarith) (Real.sqrt_nonneg _)
      obtain ⟨y', hy', hmono⟩ : ∃ y', y' ^ 2 = Y ^ 2 ∧
          ∀ y ∈ uIcc w.im y', w.im ^ 2 ≤ y ^ 2 ∧ y ^ 2 ≤ Y ^ 2 := exists_away hYw
      have hcont : Continuous fun y : ℝ => (⟨w.re, y⟩ : ℂ) :=
        Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
      refine Reaches.spread (K := (fun y : ℝ => (⟨w.re, y⟩ : ℂ)) '' uIcc w.im y')
        ⟨y', right_mem_uIcc, rfl⟩ ⟨w.im, left_mem_uIcc, Complex.eta w⟩
        (isPreconnected_uIcc.image _ hcont.continuousOn) ?_
        (reaches_lower_ring (by simp only; linarith))
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨m1, m2⟩ := hmono y hy
      exact ⟨(prof_sign _).1.2 ⟨by simp only; linarith, by simp only; linarith,
        by simp only; linarith, by simp only; linarith⟩,
        clear_lower (by simp only; linarith) (by simp only; linarith)⟩
  · refine absurd ?_ hc.2
    rw [← pow_left_inj₀ dist_nonneg (by norm_num) two_ne_zero, dist_sq, sub_zero]
    exact hS'
  · -- radially out to the rim, then above
    have hr1 : 97 / 100 < r := Real.lt_sqrt_of_sq_lt hS'
    have hr1' : r ≤ 1 := Real.sqrt_le_one.2 b1
    have hk : 1 ≤ 1 / r := (le_div_iff₀ (by linarith)).2 (by linarith)
    have hrim := hscale (1 / r)
    rw [div_mul_cancel₀ _ (by linarith), one_pow] at hrim
    refine Reaches.spread (K := (fun t : ℝ => t • w) '' Icc 1 (1 / r))
      ⟨_, right_mem_Icc.2 hk, rfl⟩ ⟨1, left_mem_Icc.2 hk, one_smul ℝ w⟩
      (isPreconnected_Icc.image _ (by fun_prop : Continuous fun t : ℝ => t • w).continuousOn) ?_
      (Reaches.flip ?_ (reaches_upper_far hrim.le (by linarith)))
    · rintro _ ⟨t, ⟨t1, t2⟩, rfl⟩
      have e := hscale t
      have e1 : (97 / 100) ^ 2 < (t * r) ^ 2 := pow_lt_pow_left₀
        (hr1.trans_le (le_mul_of_one_le_left hr0 t1)) (by norm_num) two_ne_zero
      have e2 : (t * r) ^ 2 ≤ 1 :=
        pow_le_one₀ (by positivity) ((le_div_iff₀ (by linarith)).1 t2)
      have hx := abs_le.1 (abs_le_of_sq_le_sq (by linarith [sq_nonneg (t • w).im] :
        (t • w).re ^ 2 ≤ 1 ^ 2) zero_le_one)
      exact ⟨(rim_bounds (e1.le.trans e.ge) (e.le.trans e2)).1,
        ⟨fun e' => by have := dist_sq (t • w) (2 / 3); rw [e'] at this; linarith,
          fun e' => by have := dist_sq (t • w) 0; rw [e', sub_zero] at this; linarith⟩⟩
    · simp only [prof]
      rw [show 1 - ((1 / r) • w).re ^ 2 - ((1 / r) • w).im ^ 2 = 0 by linarith]
      ring

/-- Every piece that the upper circle round two holes, the small circle about the third and the
lower circle round all cut off holds a point of another curve. -/
theorem exists_mem_component {x : standard 3} (hx : x ∉ side) :
    (connectedComponentIn sideᶜ x ∩ others).Nonempty := by
  obtain ⟨s, hs, hw, hR⟩ : ∃ s : Bool,
      0 ≤ (if s then 1 else -1) * (x : EuclideanSpace ℝ (Fin 3)) 2 ∧
      0 ≤ prof (proj x) ∧ Reaches s (proj x) := by
    have hP := prof_proj_nonneg x
    rcases lt_trichotomy ((x : EuclideanSpace ℝ (Fin 3)) 2) 0 with hz | hz | hz
    · have hxs : x ∈ sheet false := show (0 : ℝ) < _ by simpa using hz
      refine ⟨false, by simpa using hz.le, hP, reaches_lower ((sheetProj false) ⟨x, hxs⟩).2
        ⟨fun e => hx (.inl (.inr ⟨hxs, by simpa [centre] using e⟩)),
          fun e => hx (.inr ⟨hxs, e⟩)⟩⟩
    · have h0 : prof (proj x) = 0 := by rw [← sq_height, hz]; ring
      refine ⟨true, by simp [hz], hP, ?_⟩
      rcases lt_trichotomy (dist (proj x) ((-1 / 3 : ℝ) : ℂ)) (3 / 5) with h | h | h
      exacts [reaches_inside true hP h, absurd h0 (prof_pos_roundTwo h).ne',
        reaches_upper_outside hP h]
    · have hxs : x ∈ sheet true := show (0 : ℝ) < _ by simpa using hz
      refine ⟨true, by simpa using hz.le, hP, ?_⟩
      rcases lt_trichotomy (dist (proj x) ((-1 / 3 : ℝ) : ℂ)) (3 / 5) with h | h | h
      exacts [reaches_inside true hP h, absurd (.inl (.inl ⟨hxs, h⟩)) hx,
        reaches_upper_outside hP h]
  obtain ⟨h, hne⟩ := hR
  rwa [lift_proj hs] at hne

/-- Every piece cut off by `side` holds a point of the small circle about the first or the second
hole or of the upper circle round all holes. -/
theorem exists_mem_component_first {x : standard 3} (hx : x ∉ side) :
    (connectedComponentIn sideᶜ x ∩ (small 0 ∪ small 1 ∪ roundAll true)).Nonempty := by
  obtain ⟨y, hy, ((h | h) | h) | h⟩ := exists_mem_component hx
  · exact ⟨y, hy, .inl (.inl h)⟩
  · exact ⟨y, hy, .inl (.inr h)⟩
  swap
  · exact ⟨y, hy, .inr h⟩
  -- along the lower circle round two holes and the axis to the small circle about the first
  set c : ℂ := ((-1 / 3 : ℝ) : ℂ)
  set S := (fun t : ℝ => (t : ℂ)) '' Icc (-14 / 15) (-13 / 15)
  have hdist : ∀ t : ℝ, dist (t : ℂ) c = |t - (-1 / 3)| := fun t => by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hK : ∀ u ∈ Metric.sphere c (3 / 5) ∪ S, 0 ≤ prof u ∧ dist u c ≤ 3 / 5 := by
    rintro u (hu | ⟨t, ⟨t1, t2⟩, rfl⟩)
    · exact ⟨(prof_pos_roundTwo hu).le, (Metric.mem_sphere.1 hu).le⟩
    · refine ⟨(prof_sign _).1.2 ?_, ?_⟩
      · simp only [Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
      · rw [hdist, abs_le]; constructor <;> linarith
  have hclear : ∀ u ∈ Metric.sphere c (3 / 5) ∪ S, Clear false u := fun u hu => by
    have hd := (hK u hu).2
    have h1 := dist_triangle_left ((2 / 3 : ℝ) : ℂ) c u
    have h2 := dist_triangle u c ((0 : ℝ) : ℂ)
    rw [hdist] at h1
    rw [dist_comm c ((0 : ℝ) : ℂ), hdist] at h2
    norm_num [abs_of_nonneg] at h1 h2
    refine ⟨fun e => ?_, fun e => ?_⟩ <;> norm_num at e
    exacts [by linarith, by linarith only [e, h2, hd]]
  have hmem : ((-14 / 15 : ℝ) : ℂ) ∈ Metric.sphere c (3 / 5) := by
    rw [Metric.mem_sphere, hdist]; norm_num [abs_of_nonpos]
  have hKc : IsPreconnected (Metric.sphere c (3 / 5) ∪ S) :=
    IsPreconnected.union _ hmem ⟨-14 / 15, by norm_num, rfl⟩
      (isConnected_sphere (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) _
        (by norm_num)).isPreconnected
      (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn)
  have : PreconnectedSpace (Metric.sphere c (3 / 5) ∪ S : Set ℂ) :=
    isPreconnected_iff_preconnectedSpace.1 hKc
  let f : (Metric.sphere c (3 / 5) ∪ S : Set ℂ) → standard 3 :=
    fun u => lift false ⟨u.1, (hK u.1 u.2).1⟩
  have hf : Continuous f := (continuous_lift false).comp (continuous_subtype_val.subtype_mk _)
  have hfy : f ⟨proj y, .inl h.2⟩ = y := lift_proj (by simpa using (show (0 : ℝ) < _ from h.1).le)
  have hsub := (isPreconnected_range hf).subset_connectedComponentIn (mem_range_self ⟨_, .inl h.2⟩)
    (F := sideᶜ) (range_subset_iff.2 fun u => lift_notMem_side _ (hclear u.1 u.2))
  rw [hfy, ← connectedComponentIn_eq hy] at hsub
  have ht : ((-13 / 15 : ℝ) : ℂ) ∈ S := ⟨_, by norm_num, rfl⟩
  refine ⟨_, hsub (mem_range_self ⟨_, .inr ht⟩), .inl (.inl ⟨?_, ?_⟩)⟩
  · have hp := prof_pos_small 0 (w := ((-13 / 15 : ℝ) : ℂ)) (by
      rw [show centre 0 = -2 / 3 from rfl, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
      norm_num)
    show (0 : ℝ) < _
    simpa [f, height_lift] using Real.sqrt_pos.2 hp
  · simp only [f, proj_lift]
    rw [show centre 0 = -2 / 3 from rfl, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
    norm_num

end Surface.GenusThree
