/-
The colourings of the turning trefoil by the dihedral quandle of order three.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.Strip

/-!
# The functions that obey the rule

A function on the plane of angle and parameter with values in `ℤ/3` that is constant near each
point off the lower decker set and obeys the rule along the double curves is `C + d * colourShift`.
It is found from the strips: the rule at three exact points, with parameters `-√3`, `√3` and `0`,
and the joins at the branch parameters fix all of them.

## Main results

* `SurfaceKnot.TwistSpun.eq_add_mul_colourShift`: the classification.
-/

noncomputable section

open Real Set Filter Topology

namespace SurfaceKnot.TwistSpun

/-- The rule of a colouring of the turning trefoil, read just below and just above a point of a
double curve. -/
def ObeysRule (F : ℝ × ℝ → ZMod 3) : Prop :=
  ∀ φ t w : ℝ, IsBelow φ t w → cubic t ^ 2 < 1 →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (φ - ε, t) + F (φ + ε, t) + F (φ, w) = 0

theorem chordGap_lt_two_pi {t : ℝ} (ht : |t| ∈ Ioo (cubicRoot 2) 2) :
    chordGap t ∈ Ioo 0 (2 * π) := by
  rcases lt_trichotomy |t| (cubicRoot 1) with h | h | h
  · have := chordGap_mem_one ⟨ht.1, h⟩
    constructor <;> linarith [this.1, this.2, pi_pos]
  · rw [← chordGap_abs, h, chordGap_cubicRoot_one]
    constructor <;> linarith [pi_pos]
  · have := chordGap_mem_zero ⟨h, ht.2⟩
    constructor <;> linarith [this.1, this.2, pi_pos]

theorem chordGap_lt_three_pi {t : ℝ} (ht : |t| ∈ Ioo (cubicRoot 4) 2) :
    chordGap t ∈ Ioo 0 (3 * π) := by
  rcases lt_trichotomy |t| (cubicRoot 2) with h | h | h
  · have := chordGap_mem_two ⟨ht.1, h⟩
    constructor <;> linarith [this.1, this.2, pi_pos]
  · rw [← chordGap_abs, h, chordGap_cubicRoot_two]
    constructor <;> linarith [pi_pos]
  · have := chordGap_lt_two_pi ⟨h, ht.2⟩
    constructor <;> linarith [this.1, this.2, pi_pos]

theorem chordGap_gt_two_pi {t : ℝ} (ht : |t| < cubicRoot 2) :
    chordGap t ∈ Ioo (2 * π) (4 * π) := by
  rcases lt_trichotomy |t| (cubicRoot 4) with h | h | h
  · have := chordGap_mem_three h
    constructor <;> linarith [this.1, this.2, pi_pos]
  · rw [← chordGap_abs, h, chordGap_cubicRoot_four]
    constructor <;> linarith [pi_pos]
  · have := chordGap_mem_two ⟨h, ht⟩
    constructor <;> linarith [this.1, this.2, pi_pos]

/-- The parameters at which a strip of the given difference is present. -/
theorem InStrip.param_mem {m i : ℤ} {q : ℝ × ℝ} (h : InStrip m i q)
    (ht : q.2 ∈ Ioo (-2 : ℝ) 2) :
    (m = 0 ∧ cubicRoot 2 < |q.2|) ∨ (m = 1 ∧ cubicRoot 4 < |q.2|) ∨
      (m = 2 ∧ |q.2| < cubicRoot 2) ∨ (m = 3 ∧ |q.2| < cubicRoot 4) := by
  obtain ⟨a, b⟩ := h.gap_mem
  rw [deckerPlus_sub_deckerMinus] at a b
  set t := q.2
  have h4 := cubicRoot_four_mem
  have h2 := one_lt_cubicRoot_two
  have habs : |t| < 2 := abs_lt.2 ht
  have hflag : (cubicRoot 2 ≤ |t| → (if t ∈ Ico (-1 : ℝ) 1 then π else 0) = 0) ∧
      0 ≤ (if t ∈ Ico (-1 : ℝ) 1 then π else 0) ∧ (if t ∈ Ico (-1 : ℝ) 1 then π else 0) ≤ π ∧
      (|t| < 1 → (if t ∈ Ico (-1 : ℝ) 1 then π else 0) = π) := by
    refine ⟨fun h' => if_neg fun hh => ?_, by split_ifs <;> linarith [pi_pos],
      by split_ifs <;> linarith [pi_pos],
      fun h' => if_pos ⟨(abs_lt.1 h').1.le, (abs_lt.1 h').2⟩⟩
    have := abs_le.2 ⟨hh.1, hh.2.le⟩
    linarith
  obtain ⟨f0, f1, f2, f3⟩ := hflag
  have hpi := pi_pos
  have hm : ∀ {x y : ℤ}, 2 * π * (x : ℝ) < 2 * π * (y : ℝ) → x < y := fun {x y} e => by
    have := (mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 * π)).1 e
    exact_mod_cast this
  rcases lt_trichotomy |t| (cubicRoot 2) with c2 | c2 | c2
  · have g := chordGap_gt_two_pi c2
    rcases lt_trichotomy |t| (cubicRoot 4) with c4 | c4 | c4
    · have g' := chordGap_mem_three c4
      rw [f3 (c4.trans h4.2)] at a b
      have u : m - 1 < 3 := hm (by push_cast; linarith [g'.2])
      have l : 2 < m + 1 := hm (by push_cast; linarith [g'.1])
      rcases (by omega : m = 2 ∨ m = 3) with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, c2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, c4⟩))
    · rw [← chordGap_abs, c4, chordGap_cubicRoot_four, f3 (c4 ▸ h4.2)] at a b
      have u : m - 1 < 2 := hm (by push_cast; linarith)
      have l : 2 < m + 1 := hm (by push_cast; linarith)
      exact Or.inr (Or.inr (Or.inl ⟨by omega, c2⟩))
    · have g' := chordGap_mem_two ⟨c4, c2⟩
      have u : m - 1 < 2 := hm (by push_cast; linarith [g'.2])
      have l : 1 < m + 1 := hm (by push_cast; linarith [g'.1])
      rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, c4⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, c2⟩))
  · rw [← chordGap_abs, c2, chordGap_cubicRoot_two, f0 c2.ge] at a b
    have u : m - 1 < 1 := hm (by push_cast; linarith)
    have l : 1 < m + 1 := hm (by push_cast; linarith)
    exact Or.inr (Or.inl ⟨by omega, by linarith [h4.2]⟩)
  · have g := chordGap_lt_two_pi ⟨c2, habs⟩
    rw [f0 c2.le] at a b
    have u : m - 1 < 1 := hm (by push_cast; linarith [g.2])
    have l : 0 < m + 1 := hm (by push_cast; linarith [g.1])
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · exact Or.inl ⟨rfl, c2⟩
    · exact Or.inr (Or.inl ⟨rfl, by linarith [h4.2]⟩)

theorem inStrip_of_mem {m i : ℤ} {φ t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2) (h1 : t ≠ 1) (h2 : t ≠ -1)
    (hp : φ - deckerPlus t ∈ Ioo (2 * π * i) (2 * π * (i + 1)))
    (hm : φ - deckerMinus t ∈ Ioo (2 * π * (i + m)) (2 * π * (i + m + 1))) : InStrip m i (φ, t) :=
  (inStrip_iff ht h1 h2).2 ⟨hp, by push_cast; exact hm⟩

theorem cubicRoot_two_lt_two : cubicRoot 2 < 2 := cubicRoot_two_lt_one.trans cubicRoot_one_lt

/-- A strip of difference `m` is present at the parameter `t`. -/
def IsBand (m : ℤ) (t : ℝ) : Prop :=
  t ∈ Ioo (-2 : ℝ) 2 ∧ ((m = 0 ∧ cubicRoot 2 < |t|) ∨ (m = 1 ∧ cubicRoot 4 < |t|) ∨
    (m = 2 ∧ |t| < cubicRoot 2) ∨ (m = 3 ∧ |t| < cubicRoot 4))

theorem deckerGap_mem {m : ℤ} {t : ℝ} (h : IsBand m t) :
    deckerPlus t - deckerMinus t ∈ Ioo (2 * π * (m - 1)) (2 * π * (m + 1)) := by
  obtain ⟨ht, h⟩ := h
  obtain ⟨h41, h42⟩ := cubicRoot_four_mem
  have hc2 := one_lt_cubicRoot_two
  have habs : |t| < 2 := abs_lt.2 ht
  rw [deckerPlus_sub_deckerMinus]
  have f0 : 0 ≤ (if t ∈ Ico (-1 : ℝ) 1 then π else 0) ∧
      (if t ∈ Ico (-1 : ℝ) 1 then π else 0) ≤ π := by
    split_ifs <;> constructor <;> linarith [pi_pos]
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have g := chordGap_lt_two_pi ⟨h, habs⟩
    rw [if_neg fun hh => by linarith [abs_le.2 ⟨hh.1, hh.2.le⟩]]
    push_cast; constructor <;> linarith [g.1, g.2]
  · have g := chordGap_lt_three_pi ⟨h, habs⟩
    push_cast; constructor <;> linarith [g.1, g.2, f0.1, f0.2]
  · have g := chordGap_gt_two_pi h
    push_cast; constructor <;> linarith [g.1, g.2, f0.1, f0.2, pi_pos]
  · have g := chordGap_mem_three h
    rw [if_pos ⟨(abs_lt.1 (h.trans h42)).1.le, (abs_lt.1 (h.trans h42)).2⟩]
    push_cast; constructor <;> linarith [g.1, g.2]

theorem eventually_small {a b : ℝ} (ha : a < b) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < b - a :=
  (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (sub_pos.2 ha)))

theorem sqrt_three_mem : cubicRoot 2 < √3 ∧ √3 < 2 ∧ 1 < √3 := by
  have h3 : √3 < 2 := by rw [sqrt_lt' two_pos]; norm_num
  have h1 : (1 : ℝ) < √3 := by rw [lt_sqrt zero_le_one]; norm_num
  refine ⟨?_, h3, h1⟩
  have := strictMonoOn_cubic.lt_iff_lt (show cubicRoot 2 ∈ Ici (1 : ℝ) from one_lt_cubicRoot_two.le)
    (show √3 ∈ Ici (1 : ℝ) from h1.le)
  rw [cubic_cubicRoot_two] at this
  refine this.1 ?_
  simp only [cubic]
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- The decker angles at the parameters `√3`, `-√3` and `0`. -/
theorem decker_values :
    (deckerPlus √3 = 5 * π / 3 ∧ deckerMinus √3 = 0) ∧
      (deckerPlus (-√3) = π ∧ deckerMinus (-√3) = -(2 * π / 3)) ∧
      (deckerPlus 0 = 8 * π / 3 ∧ deckerMinus 0 = -(5 * π / 3)) := by
  obtain ⟨-, h3, h1⟩ := sqrt_three_mem
  have hs := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  obtain ⟨a1, a2⟩ := thirdLeft_eq (a := √3) (b := -√3) (c := 0) (by ring) (by nlinarith)
    (neg_nonpos.2 (sqrt_nonneg 3))
  obtain ⟨b1, b2⟩ := thirdLeft_eq (a := -√3) (b := 0) (c := √3) (by ring) (by nlinarith)
    (sqrt_nonneg 3)
  obtain ⟨c1, c2⟩ := thirdLeft_eq (a := 0) (b := -√3) (c := √3) (by ring) (by nlinarith)
    (neg_le_self (sqrt_nonneg 3))
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [deckerPlus, a1, if_neg (by linarith), chordAngle_neg, chordAngle_sqrt_three]; ring
  · rw [deckerMinus, a2, if_neg (by linarith), chordAngle_zero, add_zero]
  · rw [deckerPlus, b1, if_pos (by linarith), chordAngle_zero, zero_add]
  · rw [deckerMinus, b2, if_pos (by linarith), chordAngle_sqrt_three]; ring
  · rw [deckerPlus, c1, if_pos (by norm_num), chordAngle_neg, chordAngle_sqrt_three]; ring
  · rw [deckerMinus, c2, if_neg (by norm_num), chordAngle_sqrt_three, add_zero]

theorem deckerGap_branch :
    deckerPlus (-1) - deckerMinus (-1) ∈ Ioo (3 * π) (4 * π) ∧
      deckerPlus 1 - deckerMinus 1 ∈ Ioo (2 * π) (3 * π) := by
  have h := chordGap_mem_two (t := (1 : ℝ))
    (by rw [abs_one]; exact ⟨cubicRoot_four_mem.2, one_lt_cubicRoot_two⟩)
  constructor
  · rw [deckerPlus_sub_deckerMinus, chordGap_neg, if_pos ⟨le_rfl, by norm_num⟩]
    constructor <;> linarith [h.1, h.2]
  · rw [deckerPlus_sub_deckerMinus, if_neg (by simp), add_zero]
    exact h

variable {F : ℝ × ℝ → ZMod 3}

theorem IsConstNear.eq_of_band (hF : IsConstNear F) {a b : ℝ} (h1 : b ≤ 1 ∨ 1 ≤ a)
    (h2 : b ≤ -1 ∨ -1 ≤ a) {m i : ℤ} (hJ : ∀ t ∈ Ioo a b, IsBand m t) {p q : ℝ × ℝ}
    (hp : InStrip m i p) (hq : InStrip m i q) (hpJ : p.2 ∈ Ioo a b) (hqJ : q.2 ∈ Ioo a b) :
    F p = F q :=
  hF.eq_of_strip isPreconnected_Ioo (fun t ht => Ioo_subset_Icc_self (hJ t ht).1)
    (fun h => by rcases h1 with h1 | h1 <;> linarith [h.1, h.2])
    (fun h => by rcases h2 with h2 | h2 <;> linarith [h.1, h.2])
    (fun t ht => deckerGap_mem (hJ t ht)) hp hq hpJ hqJ

section bands

variable (hF : IsConstNear F) {i : ℤ} {p q : ℝ × ℝ}

include hF

theorem IsConstNear.eq_left_zero (hp : InStrip 0 i p) (hq : InStrip 0 i q)
    (hpJ : p.2 ∈ Ioo (-2) (-cubicRoot 2)) (hqJ : q.2 ∈ Ioo (-2) (-cubicRoot 2)) : F p = F q := by
  have := one_lt_cubicRoot_two
  exact hF.eq_of_band (Or.inl (by linarith)) (Or.inl (by linarith)) (fun t ht =>
    ⟨⟨ht.1, by linarith [ht.2]⟩, Or.inl ⟨rfl, by linarith [ht.2, neg_le_abs t]⟩⟩) hp hq hpJ hqJ

theorem IsConstNear.eq_right_zero (hp : InStrip 0 i p) (hq : InStrip 0 i q)
    (hpJ : p.2 ∈ Ioo (cubicRoot 2) 2) (hqJ : q.2 ∈ Ioo (cubicRoot 2) 2) : F p = F q := by
  have := one_lt_cubicRoot_two
  exact hF.eq_of_band (Or.inr (by linarith)) (Or.inr (by linarith)) (fun t ht =>
    ⟨⟨by linarith [ht.1], ht.2⟩, Or.inl ⟨rfl, ht.1.trans_le (le_abs_self t)⟩⟩) hp hq hpJ hqJ

theorem IsConstNear.eq_one (hp : InStrip 1 i p) (hq : InStrip 1 i q) {a b : ℝ}
    (hab : (-2 ≤ a ∧ b ≤ -1) ∨ (-1 ≤ a ∧ b ≤ -cubicRoot 4) ∨ (cubicRoot 4 ≤ a ∧ b ≤ 1) ∨
      (1 ≤ a ∧ b ≤ 2))
    (hpJ : p.2 ∈ Ioo a b) (hqJ : q.2 ∈ Ioo a b) : F p = F q := by
  obtain ⟨h41, h42⟩ := cubicRoot_four_mem
  refine hF.eq_of_band ?_ ?_ (fun t ht => ⟨⟨?_, ?_⟩, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩) hp hq hpJ hqJ
  · rcases hab with h | h | h | h <;> first | exact Or.inl (by linarith) | exact Or.inr (by
      linarith)
  · rcases hab with h | h | h | h <;> first | exact Or.inl (by linarith) | exact Or.inr (by
      linarith)
  all_goals rcases hab with h | h | h | h <;>
    linarith [ht.1, ht.2, neg_le_abs t, le_abs_self t]

theorem IsConstNear.eq_two (hp : InStrip 2 i p) (hq : InStrip 2 i q) {a b : ℝ}
    (hab : (-cubicRoot 2 ≤ a ∧ b ≤ -1) ∨ (-1 ≤ a ∧ b ≤ 1) ∨ (1 ≤ a ∧ b ≤ cubicRoot 2))
    (hpJ : p.2 ∈ Ioo a b) (hqJ : q.2 ∈ Ioo a b) : F p = F q := by
  have := one_lt_cubicRoot_two
  have := cubicRoot_two_lt_two
  refine hF.eq_of_band ?_ ?_
    (fun t ht => ⟨⟨?_, ?_⟩, Or.inr (Or.inr (Or.inl ⟨rfl, abs_lt.2 ⟨?_, ?_⟩⟩))⟩) hp hq hpJ hqJ
  · rcases hab with h | h | h <;> first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  · rcases hab with h | h | h <;> first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  all_goals rcases hab with h | h | h <;> linarith [ht.1, ht.2]

theorem IsConstNear.eq_three (hp : InStrip 3 i p) (hq : InStrip 3 i q)
    (hpJ : p.2 ∈ Ioo (-cubicRoot 4) (cubicRoot 4))
    (hqJ : q.2 ∈ Ioo (-cubicRoot 4) (cubicRoot 4)) : F p = F q := by
  obtain ⟨h41, h42⟩ := cubicRoot_four_mem
  exact hF.eq_of_band (Or.inl h42.le) (Or.inr (by linarith)) (fun t ht =>
    ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, Or.inr (Or.inr (Or.inr ⟨rfl, abs_lt.2 ht⟩))⟩)
    hp hq hpJ hqJ

/-- A function that vanishes beyond the first end vanishes on the first strip of difference
zero. -/
theorem IsConstNear.eq_zero_left (hout : ∀ q : ℝ × ℝ, q.2 < -2 → F q = 0) (hp : InStrip 0 i p)
    (hpJ : p.2 ∈ Ioo (-2) (-cubicRoot 2)) : F p = 0 := by
  obtain ⟨hr2, h3, h31⟩ := sqrt_three_mem
  have hc2 := one_lt_cubicRoot_two
  obtain ⟨h41, h42⟩ := cubicRoot_four_mem
  have hc12 := cubicRoot_two_lt_two
  have hpi := pi_pos
  have hs : √(12 - 3 * (-2 : ℝ) ^ 2) = 0 := by norm_num
  have e2 : deckerPlus (-2) = π / 4 ∧ deckerMinus (-2) = π / 4 := by
    have a : thirdLeft (-2) = 1 ∧ thirdRight (-2) = 1 := by
      simp [thirdLeft, thirdRight]; norm_num
    constructor
    · rw [deckerPlus, a.1, chordAngle_one, if_pos (by norm_num)]; ring
    · rw [deckerMinus, a.2, chordAngle_one, if_pos (by norm_num)]; ring
  set φ := π / 4 + π + 2 * π * i
  have hp2 : φ - deckerPlus (-2) ∈ Ioo (2 * π * i) (2 * π * (i + 1)) := by
    rw [e2.1]; constructor <;> simp only [φ] <;> linarith
  have hm2 : φ - deckerMinus (-2) ∈
      Ioo (2 * π * (i + 0 : ℤ)) (2 * π * ((i + 0 : ℤ) + 1)) := by
    rw [e2.2, add_zero]; constructor <;> simp only [φ] <;> linarith
  have hn := (inStrip_iff ⟨le_rfl, by norm_num⟩ (by norm_num) (by norm_num)).2 ⟨hp2, hm2⟩
  have hev : ∀ᶠ t in 𝓝 (-2 : ℝ), F (φ, t) = F (φ, -2) ∧
      φ - deckerPlus t ∈ Ioo (2 * π * i) (2 * π * (i + 1)) ∧
      φ - deckerMinus t ∈ Ioo (2 * π * (i + 0 : ℤ)) (2 * π * ((i + 0 : ℤ) + 1)) ∧
      t < -cubicRoot 2 :=
    (((continuous_const.prodMk continuous_id).tendsto _).eventually (hF _ hn.1)).and
      (((continuousAt_const.sub (continuousAt_deckerPlus (by norm_num))).eventually
        (isOpen_Ioo.mem_nhds hp2)).and
      (((continuousAt_const.sub (continuousAt_deckerMinus (by norm_num))).eventually
        (isOpen_Ioo.mem_nhds hm2)).and (eventually_lt_nhds (by linarith))))
  obtain ⟨s, ⟨hFs, -⟩, hs'⟩ := ((eventually_nhdsWithin_of_eventually_nhds hev).and
    (eventually_mem_nhdsWithin (s := Iio (-2 : ℝ)))).exists
  obtain ⟨t, ⟨hFt, hpt, hmt, htc⟩, ht⟩ := ((eventually_nhdsWithin_of_eventually_nhds hev).and
    (eventually_mem_nhdsWithin (s := Ioi (-2 : ℝ)))).exists
  have ht' : -2 < t := ht
  rw [hF.eq_left_zero hp ((inStrip_iff ⟨ht'.le, by linarith⟩ (by linarith) (by linarith)).2 ⟨hpt,
      hmt⟩) hpJ
    ⟨ht', htc⟩, hFt, ← hFs]
  exact hout _ hs'

/-- The strips on the two sides of the parameter `-1` join. -/
theorem IsConstNear.joinLeft (i : ℤ) {j j' : ℤ}
    (hj : j = 2 ∧ j' = 1 ∨ j = 1 ∧ j' = 1 ∨ j = 2 ∧ j' = 2) :
    ∃ p q : ℝ × ℝ, p.2 ∈ Ioo (-cubicRoot 2) (-1) ∧ q.2 ∈ Ioo (-1) (-cubicRoot 4) ∧
      InStrip j' i p ∧ InStrip j i q ∧ F p = F q := by
  obtain ⟨hr2, h3, h31⟩ := sqrt_three_mem
  have hc2 := one_lt_cubicRoot_two
  obtain ⟨h41, h42⟩ := cubicRoot_four_mem
  have hc12 := cubicRoot_two_lt_two
  have hpi := pi_pos
  obtain ⟨hgap, -⟩ := deckerGap_branch
  set δ := deckerPlus (-1) - deckerMinus (-1)
  have hU : Ioo (-cubicRoot 2) (-cubicRoot 4) ∈ 𝓝 (-1 : ℝ) :=
    Ioo_mem_nhds (by linarith) (by linarith [h42])
  -- `a` is `φ - deckerMinus (-1) - 2πi`
  obtain ⟨a, ha, hR', hL'⟩ : ∃ a, a - δ ∈ Ioo 0 (2 * π) ∧
      a ∈ Ioo (2 * π * j) (2 * π * (j + 1)) ∧
      a - π ∈ Ioo (2 * π * j') (2 * π * (j' + 1)) := by
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨9 * π / 2, ?_, ?_, ?_⟩ <;> push_cast <;> constructor <;> linarith [hgap.1, hgap.2]
    · refine ⟨(4 * π + δ) / 2, ?_, ?_, ?_⟩ <;> push_cast <;> constructor <;>
        linarith [hgap.1, hgap.2]
    · refine ⟨(7 * π + δ) / 2, ?_, ?_, ?_⟩ <;> push_cast <;> constructor <;>
        linarith [hgap.1, hgap.2]
  obtain ⟨p, q, hp, hq, hps, hqs, he⟩ := hF.exists_neg_one
    (φ := deckerMinus (-1) + a + 2 * π * i) (i := i) (j := j) (j' := j')
    (by simp only [δ] at ha; constructor <;> linarith [ha.1, ha.2])
    (by push_cast; constructor <;> linarith [hR'.1, hR'.2])
    (by push_cast; constructor <;> linarith [hL'.1, hL'.2]) _ hU
  exact ⟨p, q, ⟨hp.1.1, hp.2.2⟩, ⟨hq.2.1, hq.1.2⟩, hps, hqs, he⟩

/-- The strips on the two sides of the parameter `1` join. -/
theorem IsConstNear.joinRight (j : ℤ) {i i' : ℤ}
    (hi : i' = j - 2 ∧ i = j - 2 ∨ i' = j - 2 ∧ i = j - 1 ∨ i' = j - 1 ∧ i = j - 1) :
    ∃ p q : ℝ × ℝ, p.2 ∈ Ioo (cubicRoot 4) 1 ∧ q.2 ∈ Ioo 1 (cubicRoot 2) ∧
      InStrip (j - i') i' p ∧ InStrip (j - i) i q ∧ F p = F q := by
  obtain ⟨hr2, h3, h31⟩ := sqrt_three_mem
  have hc2 := one_lt_cubicRoot_two
  obtain ⟨h41, h42⟩ := cubicRoot_four_mem
  have hc12 := cubicRoot_two_lt_two
  have hpi := pi_pos
  obtain ⟨-, hgap1⟩ := deckerGap_branch
  set δ := deckerPlus 1 - deckerMinus 1
  have hU : Ioo (cubicRoot 4) (cubicRoot 2) ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds h42 hc2
  -- `a` is `φ - deckerMinus 1 - 2πj`
  obtain ⟨a, ha, hR', hL'⟩ : ∃ a, a ∈ Ioo 0 (2 * π) ∧
      a + 2 * π * j - δ ∈ Ioo (2 * π * i) (2 * π * (i + 1)) ∧
      a + 2 * π * j - δ - π ∈ Ioo (2 * π * i') (2 * π * (i' + 1)) := by
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨(δ - 2 * π) / 2, ?_, ?_, ?_⟩ <;> push_cast <;> constructor <;>
        linarith [hgap1.1, hgap1.2]
    · refine ⟨δ - 3 * π / 2, ?_, ?_, ?_⟩ <;> push_cast <;> constructor <;>
        linarith [hgap1.1, hgap1.2]
    · refine ⟨(δ + π) / 2, ?_, ?_, ?_⟩ <;> push_cast <;> constructor <;>
        linarith [hgap1.1, hgap1.2]
  obtain ⟨p, q, hp, hq, hps, hqs, he⟩ := hF.exists_one
    (φ := deckerMinus 1 + a + 2 * π * j) (i := i) (i' := i') (j := j)
    (by constructor <;> linarith [ha.1, ha.2])
    (by simp only [δ] at hR'; constructor <;> linarith [hR'.1, hR'.2])
    (by simp only [δ] at hL'; constructor <;> linarith [hL'.1, hL'.2]) _ hU
  exact ⟨p, q, ⟨hp.1.1, hp.2.2⟩, ⟨hq.2.1, hq.1.2⟩, hps, hqs, he⟩

end bands

section rules

variable (hF : IsConstNear F) (hR : ObeysRule F) (hout : ∀ q : ℝ × ℝ, q.2 < -2 → F q = 0)

include hF hR hout

theorem IsConstNear.step (k : ℤ) : ∃ p p' : ℝ × ℝ, InStrip 1 k p ∧ p.2 ∈ Ioo (-2) (-1) ∧
    InStrip 1 (k + 1) p' ∧ p'.2 ∈ Ioo (-2) (-1) ∧ F p + F p' = 0 := by
  obtain ⟨hr2, h3, h31⟩ := sqrt_three_mem
  have hc2 := one_lt_cubicRoot_two
  obtain ⟨h41, h42⟩ := cubicRoot_four_mem
  have hc12 := cubicRoot_two_lt_two
  have hpi := pi_pos
  obtain ⟨⟨p3, m3⟩, ⟨p3', m3'⟩, p0, m0⟩ := decker_values
  have hI3 : √3 ∈ Icc (-2 : ℝ) 2 := ⟨by linarith, h3.le⟩
  have hI3' : -√3 ∈ Icc (-2 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hne3 : √3 ≠ 1 ∧ √3 ≠ -1 := ⟨h31.ne', by intro h; linarith⟩
  have hne3' : -√3 ≠ 1 ∧ -√3 ≠ -1 := ⟨by intro h; linarith, by intro h; linarith⟩
  have hJ3 : (-√3) ∈ Ioo (-2 : ℝ) (-1) := ⟨by linarith, by linarith⟩
  have hcub : cubic √3 = 0 ∧ cubic (-√3) = 0 ∧ cubic 0 = 0 := by
    have hs := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have : cubic √3 = 0 := by simp only [cubic]; linear_combination √3 * hs
    exact ⟨this, by rw [cubic_neg, this, neg_zero], by simp [cubic]⟩
  set φ := π + 2 * π * (k + 2 : ℤ) with hφ
  push_cast at hφ
  have hb : IsBelow φ (-√3) √3 := by
    obtain ⟨b1, b2⟩ := thirdLeft_eq (a := -√3) (b := 0) (c := √3) (by ring)
      (by nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]) (sqrt_nonneg 3)
    have hs := (mem_plus_iff (φ := φ) hI3' hne3'.1).2
      ⟨k + 2, by rw [p3', hφ]; push_cast; ring⟩
    refine isBelow_iff.2 ⟨hI3', Or.inl ⟨b2.symm, hs.1, lt_of_le_of_ne hs.2 ?_⟩⟩
    rw [b1, b2, chordAngle_zero, sub_zero, hφ,
      show π + 2 * π * ((k : ℝ) + 2) = ((k + 2 : ℤ) : ℝ) * (2 * π) + π by push_cast; ring,
      cos_int_mul_two_pi_add_pi]
    intro e; linarith
  obtain ⟨ε, hrule, hε, hε'⟩ :=
    ((hR _ _ _ hb (by rw [hcub.2.1]; norm_num)).and
      (eventually_small (show (0 : ℝ) < π / 4 by linarith))).exists
  have hbelow : InStrip 1 (k + 1) (φ - ε, -√3) := inStrip_of_mem hI3' hne3'.1 hne3'.2
    (by rw [p3', hφ]; push_cast; constructor <;> linarith)
    (by rw [m3', hφ]; push_cast; constructor <;> linarith)
  have habove : InStrip 0 (k + 2) (φ + ε, -√3) := inStrip_of_mem hI3' hne3'.1 hne3'.2
    (by rw [p3', hφ]; push_cast; constructor <;> linarith)
    (by rw [m3', hφ]; push_cast; constructor <;> linarith)
  have hover : InStrip 1 (k + 1) (φ, √3) := inStrip_of_mem hI3 hne3.1 hne3.2
    (by rw [p3, hφ]; push_cast; constructor <;> linarith)
    (by rw [m3, hφ]; push_cast; constructor <;> linarith)
  obtain ⟨a, b, ha, hb', has, hbs, hab⟩ := hF.joinRight (k + 2) (i := k + 1) (i' := k)
    (Or.inr (Or.inl ⟨by ring, by ring⟩))
  rw [show k + 2 - k = (2 : ℤ) by ring] at has
  rw [show k + 2 - (k + 1) = (1 : ℤ) by ring] at hbs
  obtain ⟨c, d, hc, hd, hcs, hds, hcd⟩ := hF.joinLeft k (Or.inl ⟨rfl, rfl⟩)
  refine ⟨c, (φ - ε, -√3), hcs, ⟨by linarith [hc.1], hc.2⟩, hbelow,
    hJ3, ?_⟩
  rw [hF.eq_zero_left hout habove ⟨hJ3.1, neg_lt_neg hr2⟩, add_zero,
    hF.eq_one hover hbs (Or.inr (Or.inr (Or.inr ⟨le_rfl, le_rfl⟩))) ⟨h31, h3⟩ ⟨hb'.1, by linarith
        [hb'.2]⟩, ← hab,
    hF.eq_two has hds (Or.inr (Or.inl ⟨le_rfl, le_rfl⟩)) ⟨by linarith [ha.1], ha.2⟩ ⟨hd.1, by
        linarith [hd.2]⟩, ← hcd] at hrule
  rw [add_comm]
  exact hrule

variable (h0 : F (2 * π, -√3) = 0)

include h0

/-- The function vanishes on the first strips of difference one. -/
theorem IsConstNear.eq_zero_one (k : ℤ) {p : ℝ × ℝ} (hp : InStrip 1 k p)
    (hpJ : p.2 ∈ Ioo (-2) (-1)) : F p = 0 := by
  obtain ⟨hr2, h3, h31⟩ := sqrt_three_mem
  have hc2 := one_lt_cubicRoot_two
  obtain ⟨h41, h42⟩ := cubicRoot_four_mem
  have hc12 := cubicRoot_two_lt_two
  have hpi := pi_pos
  obtain ⟨⟨p3, m3⟩, ⟨p3', m3'⟩, p0, m0⟩ := decker_values
  have hI3 : √3 ∈ Icc (-2 : ℝ) 2 := ⟨by linarith, h3.le⟩
  have hI3' : -√3 ∈ Icc (-2 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hne3 : √3 ≠ 1 ∧ √3 ≠ -1 := ⟨h31.ne', by intro h; linarith⟩
  have hne3' : -√3 ≠ 1 ∧ -√3 ≠ -1 := ⟨by intro h; linarith, by intro h; linarith⟩
  have hJ3 : (-√3) ∈ Ioo (-2 : ℝ) (-1) := ⟨by linarith, by linarith⟩
  have hcub : cubic √3 = 0 ∧ cubic (-√3) = 0 ∧ cubic 0 = 0 := by
    have hs := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have : cubic √3 = 0 := by simp only [cubic]; linear_combination √3 * hs
    exact ⟨this, by rw [cubic_neg, this, neg_zero], by simp [cubic]⟩
  induction k using Int.induction_on generalizing p with
  | zero =>
    have : InStrip 1 0 (2 * π, -√3) := inStrip_of_mem hI3' hne3'.1 hne3'.2
      (by rw [p3']; push_cast; constructor <;> linarith)
      (by rw [m3']; push_cast; constructor <;> linarith)
    rw [hF.eq_one hp this (Or.inl ⟨le_rfl, le_rfl⟩) hpJ hJ3, h0]
  | succ n ih =>
    obtain ⟨a, a', ha, haJ, ha', haJ', he⟩ := hF.step hR hout n
    rw [ih ha haJ, zero_add] at he
    rw [hF.eq_one hp ha' (Or.inl ⟨le_rfl, le_rfl⟩) hpJ haJ', he]
  | pred n ih =>
    obtain ⟨a, a', ha, haJ, ha', haJ', he⟩ := hF.step hR hout (-(n : ℤ) - 1)
    rw [sub_add_cancel] at ha'
    rw [ih ha' haJ', add_zero] at he
    rw [hF.eq_one hp ha (Or.inl ⟨le_rfl, le_rfl⟩) hpJ haJ, he]

/-- The function vanishes on the middle strips of difference two. -/
theorem IsConstNear.eq_zero_two (i : ℤ) {p : ℝ × ℝ} (hp : InStrip 2 i p)
    (hpJ : p.2 ∈ Ioo (-1) 1) : F p = 0 := by
  obtain ⟨c, d, hc, hd, hcs, hds, hcd⟩ := hF.joinLeft i (Or.inl ⟨rfl, rfl⟩)
  have := cubicRoot_four_mem
  rw [hF.eq_two hp hds (Or.inr (Or.inl ⟨le_rfl, le_rfl⟩)) hpJ
    ⟨hd.1, by linarith [hd.2, this.1]⟩, ← hcd]
  exact hF.eq_zero_one hR hout h0 i hcs ⟨by linarith [hc.1, cubicRoot_two_lt_two], hc.2⟩

/-- The function vanishes on the last strips of difference one. -/
theorem IsConstNear.eq_zero_one' (i : ℤ) {p : ℝ × ℝ} (hp : InStrip 1 i p)
    (hpJ : p.2 ∈ Ioo 1 2) : F p = 0 := by
  obtain ⟨hr2, h3, h31⟩ := sqrt_three_mem
  have hc2 := one_lt_cubicRoot_two
  obtain ⟨h41, h42⟩ := cubicRoot_four_mem
  have hc12 := cubicRoot_two_lt_two
  have hpi := pi_pos
  obtain ⟨a, b, ha, hb, has, hbs, hab⟩ := hF.joinRight (i + 1) (i := i) (i' := i - 1)
    (Or.inr (Or.inl ⟨by ring, by ring⟩))
  rw [show i + 1 - (i - 1) = (2 : ℤ) by ring] at has
  rw [show i + 1 - i = (1 : ℤ) by ring] at hbs
  rw [hF.eq_one hp hbs (Or.inr (Or.inr (Or.inr ⟨le_rfl, le_rfl⟩))) hpJ ⟨hb.1, by linarith [hb.2]⟩,
      ← hab]
  exact hF.eq_zero_two hR hout h0 _ has ⟨by linarith [ha.1], ha.2⟩

/-- The function vanishes on the last strips of difference zero. -/
theorem IsConstNear.eq_zero_right (i : ℤ) {p : ℝ × ℝ} (hp : InStrip 0 i p)
    (hpJ : p.2 ∈ Ioo (cubicRoot 2) 2) : F p = 0 := by
  obtain ⟨hr2, h3, h31⟩ := sqrt_three_mem
  have hc2 := one_lt_cubicRoot_two
  obtain ⟨h41, h42⟩ := cubicRoot_four_mem
  have hc12 := cubicRoot_two_lt_two
  have hpi := pi_pos
  obtain ⟨⟨p3, m3⟩, ⟨p3', m3'⟩, p0, m0⟩ := decker_values
  have hI3 : √3 ∈ Icc (-2 : ℝ) 2 := ⟨by linarith, h3.le⟩
  have hI3' : -√3 ∈ Icc (-2 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hne3 : √3 ≠ 1 ∧ √3 ≠ -1 := ⟨h31.ne', by intro h; linarith⟩
  have hne3' : -√3 ≠ 1 ∧ -√3 ≠ -1 := ⟨by intro h; linarith, by intro h; linarith⟩
  have hJ3 : (-√3) ∈ Ioo (-2 : ℝ) (-1) := ⟨by linarith, by linarith⟩
  have hcub : cubic √3 = 0 ∧ cubic (-√3) = 0 ∧ cubic 0 = 0 := by
    have hs := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have : cubic √3 = 0 := by simp only [cubic]; linear_combination √3 * hs
    exact ⟨this, by rw [cubic_neg, this, neg_zero], by simp [cubic]⟩
  set φ := 2 * π * (i + 1 : ℤ) with hφ
  push_cast at hφ
  have hb : IsBelow φ √3 (-√3) := by
    obtain ⟨b1, b2⟩ := thirdLeft_eq (a := √3) (b := -√3) (c := 0) (by ring)
      (by nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]) (neg_nonpos.2 (sqrt_nonneg 3))
    have hs := (mem_minus_iff (φ := φ) hI3 hne3.2).2
      ⟨i + 1, by rw [m3, hφ]; push_cast; ring⟩
    refine isBelow_iff.2 ⟨hI3, Or.inr ⟨b1.symm, hs.1, lt_of_le_of_ne hs.2 ?_⟩⟩
    rw [b1, b2, chordAngle_zero, sub_zero, hφ,
      show 2 * π * ((i : ℝ) + 1) = ((i + 1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      cos_int_mul_two_pi]
    intro e; linarith
  obtain ⟨ε, hrule, hε, hε'⟩ :=
    ((hR _ _ _ hb (by rw [hcub.1]; norm_num)).and
      (eventually_small (show (0 : ℝ) < π / 4 by linarith))).exists
  have hbelow : InStrip 0 i (φ - ε, √3) := inStrip_of_mem hI3 hne3.1 hne3.2
    (by rw [p3, hφ]; constructor <;> linarith)
    (by rw [m3, hφ]; push_cast; constructor <;> linarith)
  have habove : InStrip 1 i (φ + ε, √3) := inStrip_of_mem hI3 hne3.1 hne3.2
    (by rw [p3, hφ]; constructor <;> linarith)
    (by rw [m3, hφ]; push_cast; constructor <;> linarith)
  have hover : InStrip 1 i (φ, -√3) := inStrip_of_mem hI3' hne3'.1 hne3'.2
    (by rw [p3', hφ]; constructor <;> linarith)
    (by rw [m3', hφ]; push_cast; constructor <;> linarith)
  rw [hF.eq_zero_one' hR hout h0 i habove ⟨h31, h3⟩, hF.eq_zero_one hR hout h0 i hover hJ3,
    add_zero, add_zero] at hrule
  rw [hF.eq_right_zero hp hbelow hpJ ⟨hr2, h3⟩, hrule]

/-- The function vanishes on the strips of difference three. -/
theorem IsConstNear.eq_zero_three (i : ℤ) {p : ℝ × ℝ} (hp : InStrip 3 i p)
    (hpJ : p.2 ∈ Ioo (-cubicRoot 4) (cubicRoot 4)) : F p = 0 := by
  obtain ⟨hr2, h3, h31⟩ := sqrt_three_mem
  have hc2 := one_lt_cubicRoot_two
  obtain ⟨h41, h42⟩ := cubicRoot_four_mem
  have hc12 := cubicRoot_two_lt_two
  have hpi := pi_pos
  obtain ⟨⟨p3, m3⟩, ⟨p3', m3'⟩, p0, m0⟩ := decker_values
  have hI3 : √3 ∈ Icc (-2 : ℝ) 2 := ⟨by linarith, h3.le⟩
  have hI3' : -√3 ∈ Icc (-2 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hne3 : √3 ≠ 1 ∧ √3 ≠ -1 := ⟨h31.ne', by intro h; linarith⟩
  have hne3' : -√3 ≠ 1 ∧ -√3 ≠ -1 := ⟨by intro h; linarith, by intro h; linarith⟩
  have hJ3 : (-√3) ∈ Ioo (-2 : ℝ) (-1) := ⟨by linarith, by linarith⟩
  have hcub : cubic √3 = 0 ∧ cubic (-√3) = 0 ∧ cubic 0 = 0 := by
    have hs := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have : cubic √3 = 0 := by simp only [cubic]; linear_combination √3 * hs
    exact ⟨this, by rw [cubic_neg, this, neg_zero], by simp [cubic]⟩
  set φ := 8 * π / 3 + 2 * π * (i + 1 : ℤ) with hφ
  push_cast at hφ
  have hb : IsBelow φ 0 √3 := by
    obtain ⟨b1, b2⟩ := thirdLeft_eq (a := 0) (b := -√3) (c := √3) (by ring)
      (by nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]) (neg_le_self (sqrt_nonneg 3))
    have hs := (mem_plus_iff (φ := φ) (show (0 : ℝ) ∈ Icc (-2 : ℝ) 2 by norm_num)
      zero_ne_one).2 ⟨i + 1, by rw [p0, hφ]; push_cast; ring⟩
    refine isBelow_iff.2 ⟨by norm_num, Or.inl ⟨b2.symm, hs.1, lt_of_le_of_ne hs.2 ?_⟩⟩
    rw [b1, b2, chordAngle_neg, chordAngle_sqrt_three, hφ,
      show 8 * π / 3 + 2 * π * ((i : ℝ) + 1) - -(-(5 * π / 3)) =
        ((i + 1 : ℤ) : ℝ) * (2 * π) + π by push_cast; ring,
      cos_int_mul_two_pi_add_pi]
    intro e; linarith
  obtain ⟨ε, hrule, hε, hε'⟩ :=
    ((hR _ _ _ hb (by rw [hcub.2.2]; norm_num)).and
      (eventually_small (show (0 : ℝ) < π / 4 by linarith))).exists
  have h0I : (0 : ℝ) ∈ Icc (-2 : ℝ) 2 := by norm_num
  have hbelow : InStrip 3 i (φ - ε, 0) := inStrip_of_mem h0I (by norm_num) (by norm_num)
    (by rw [p0, hφ]; constructor <;> linarith)
    (by rw [m0, hφ]; push_cast; constructor <;> linarith)
  have habove : InStrip 2 (i + 1) (φ + ε, 0) := inStrip_of_mem h0I (by norm_num) (by norm_num)
    (by rw [p0, hφ]; push_cast; constructor <;> linarith)
    (by rw [m0, hφ]; push_cast; constructor <;> linarith)
  have hover : InStrip 1 (i + 1) (φ, √3) := inStrip_of_mem hI3 hne3.1 hne3.2
    (by rw [p3, hφ]; push_cast; constructor <;> linarith)
    (by rw [m3, hφ]; push_cast; constructor <;> linarith)
  rw [hF.eq_zero_two hR hout h0 _ habove ⟨by norm_num, by norm_num⟩, hF.eq_zero_one' hR hout h0 _
      hover ⟨h31, h3⟩, add_zero, add_zero] at hrule
  rw [hF.eq_three hp hbelow hpJ ⟨by linarith [h41], h41⟩, hrule]

/-- The function vanishes beyond the second end. -/
theorem IsConstNear.eq_zero_out {p : ℝ × ℝ} (hpJ : 2 < p.2) : F p = 0 := by
  obtain ⟨hr2, h3, h31⟩ := sqrt_three_mem
  have hc2 := one_lt_cubicRoot_two
  obtain ⟨h41, h42⟩ := cubicRoot_four_mem
  have hc12 := cubicRoot_two_lt_two
  have hpi := pi_pos
  have a : thirdLeft 2 = -1 ∧ thirdRight 2 = -1 := by
    constructor <;> norm_num [thirdLeft, thirdRight]
  have e2 : deckerPlus 2 = 3 * π / 4 ∧ deckerMinus 2 = 3 * π / 4 := by
    constructor
    · rw [deckerPlus, a.1, chordAngle_neg, chordAngle_one, if_neg (by norm_num)]; ring
    · rw [deckerMinus, a.2, chordAngle_neg, chordAngle_one, if_neg (by norm_num)]; ring
  set φ := 3 * π / 4 + π
  have hp2 : φ - deckerPlus 2 ∈ Ioo (2 * π * ((0 : ℤ) : ℝ)) (2 * π * (((0 : ℤ) : ℝ) + 1)) := by
    rw [e2.1]; push_cast; constructor <;> simp only [φ] <;> linarith
  have hm2 : φ - deckerMinus 2 ∈
      Ioo (2 * π * (((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ)))
        (2 * π * (((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) + 1)) := by
    rw [e2.2]; push_cast; constructor <;> simp only [φ] <;> linarith
  have hn := inStrip_of_mem (m := 0) (i := 0) ⟨by norm_num, le_rfl⟩ (by norm_num) (by norm_num) hp2
      hm2
  have hev : ∀ᶠ t in 𝓝 (2 : ℝ), F (φ, t) = F (φ, 2) ∧
      φ - deckerPlus t ∈ Ioo (2 * π * ((0 : ℤ) : ℝ)) (2 * π * (((0 : ℤ) : ℝ) + 1)) ∧
      φ - deckerMinus t ∈ Ioo (2 * π * (((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ)))
        (2 * π * (((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) + 1)) ∧ cubicRoot 2 < t :=
    (((continuous_const.prodMk continuous_id).tendsto _).eventually (hF _ hn.1)).and
      (((continuousAt_const.sub (continuousAt_deckerPlus (by norm_num))).eventually
        (isOpen_Ioo.mem_nhds hp2)).and
      (((continuousAt_const.sub (continuousAt_deckerMinus (by norm_num))).eventually
        (isOpen_Ioo.mem_nhds hm2)).and (eventually_gt_nhds hc12)))
  obtain ⟨s, ⟨hFs, hps, hms, hsc⟩, hs'⟩ := ((eventually_nhdsWithin_of_eventually_nhds hev).and
    (eventually_mem_nhdsWithin (s := Iio (2 : ℝ)))).exists
  obtain ⟨t, ⟨hFt, -⟩, ht⟩ := ((eventually_nhdsWithin_of_eventually_nhds hev).and
    (eventually_mem_nhdsWithin (s := Ioi (2 : ℝ)))).exists
  have hs2 : s < 2 := hs'
  rw [hF.eq_of_isPreconnected (S := univ ×ˢ Ioi (2 : ℝ))
      (isPreconnected_univ.prod isPreconnected_Ioi)
      (fun x hx hl => not_le.2 (show (2 : ℝ) < x.2 from hx.2) hl.1.2)
      (show p ∈ univ ×ˢ Ioi (2 : ℝ) from ⟨trivial, hpJ⟩)
      (show (φ, t) ∈ univ ×ˢ Ioi (2 : ℝ) from ⟨trivial, ht⟩), hFt, ← hFs]
  exact hF.eq_zero_right hR hout h0 0 (inStrip_of_mem ⟨by linarith, hs2.le⟩ (by linarith) (by
      linarith) hps hms) ⟨hsc, hs2⟩

/-- A function that obeys the rule and vanishes beyond the first end and at one point of the first
strip of difference one vanishes everywhere. -/
theorem IsConstNear.eq_zero {q : ℝ × ℝ} (hq : q ∉ lowerSet) : F q = 0 := by
  obtain ⟨hr2, h3, h31⟩ := sqrt_three_mem
  have hc2 := one_lt_cubicRoot_two
  obtain ⟨h41, h42⟩ := cubicRoot_four_mem
  have hc12 := cubicRoot_two_lt_two
  have hpi := pi_pos
  obtain ⟨φ, t⟩ := q
  obtain ⟨u, hu, hu', hu1, hu1', hu2, hu2'⟩ : ∃ u, F (φ, u) = F (φ, t) ∧ (φ, u) ∉ lowerSet ∧
      u ≠ 1 ∧ u ≠ -1 ∧ u ≠ 2 ∧ u ≠ -2 := by
    have hline : Tendsto (fun u => ((φ, u) : ℝ × ℝ)) (𝓝 t) (𝓝 (φ, t)) :=
      (continuous_const.prodMk continuous_id).tendsto _
    obtain ⟨u, ⟨hu, hu'⟩, hu''⟩ := ((eventually_nhdsWithin_of_eventually_nhds
      ((hline.eventually (hF _ hq)).and
        (hline.eventually (isClosed_lowerSet.isOpen_compl.mem_nhds hq)))).and
      ((show ∀ᶠ u in 𝓝[>] t, u ∉ ({1, -1, 2, -2} : Set ℝ) from by
        refine (nhdsWithin_mono t (s := Ioi t) (t := {t}ᶜ) fun x hx => ne_of_gt hx) ?_
        exact nhdsNE_le_cofinite t
          (Set.Finite.compl_mem_cofinite (by simp : ({1, -1, 2, -2} : Set ℝ).Finite))))).exists
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hu''
    exact ⟨u, hu, hu', hu''⟩
  rw [← hu]
  rcases lt_or_gt_of_ne hu2' with c | c
  · exact hout _ c
  rcases lt_or_gt_of_ne hu2 with c' | c'
  swap
  · exact hF.eq_zero_out hR hout h0 c'
  have hI : u ∈ Icc (-2 : ℝ) 2 := ⟨c.le, c'.le⟩
  set i := turnsPlus (φ, u)
  have hstrip : InStrip (turnsMinus (φ, u) - i) i (φ, u) := ⟨hu', rfl, by ring⟩
  rcases hstrip.param_mem (show (φ, u).2 ∈ Ioo (-2 : ℝ) 2 from ⟨c, c'⟩) with
    ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] at hstrip <;> simp only at h
  · rcases lt_abs.1 h with h | h
    · exact hF.eq_zero_right hR hout h0 i hstrip ⟨h, c'⟩
    · exact hF.eq_zero_left hout hstrip ⟨c, by linarith⟩
  · rcases lt_or_gt_of_ne hu1' with g | g
    · exact hF.eq_zero_one hR hout h0 i hstrip ⟨c, g⟩
    rcases lt_or_gt_of_ne hu1 with g' | g'
    · rcases lt_abs.1 h with h | h
      · obtain ⟨a, b, ha, hb, has, hbs, hab⟩ := hF.joinRight (i + 1) (i := i) (i' := i)
          (Or.inr (Or.inr ⟨by ring, by ring⟩))
        rw [show i + 1 - i = (1 : ℤ) by ring] at has hbs
        rw [hF.eq_one hstrip has (Or.inr (Or.inr (Or.inl ⟨le_rfl, le_rfl⟩))) ⟨h, g'⟩ ha, hab]
        exact hF.eq_zero_one' hR hout h0 i hbs ⟨hb.1, by linarith [hb.2]⟩
      · obtain ⟨a, b, ha, hb, has, hbs, hab⟩ := hF.joinLeft i (Or.inr (Or.inl ⟨rfl, rfl⟩))
        rw [hF.eq_one hstrip hbs (Or.inr (Or.inl ⟨le_rfl, le_rfl⟩)) ⟨g, by linarith⟩ hb, ← hab]
        exact hF.eq_zero_one hR hout h0 i has ⟨by linarith [ha.1], ha.2⟩
    · exact hF.eq_zero_one' hR hout h0 i hstrip ⟨g', c'⟩
  · obtain ⟨h1', h2'⟩ := abs_lt.1 h
    rcases lt_or_gt_of_ne hu1' with g | g
    · obtain ⟨a, b, ha, hb, has, hbs, hab⟩ := hF.joinLeft i (Or.inr (Or.inr ⟨rfl, rfl⟩))
      rw [hF.eq_two hstrip has (Or.inl ⟨le_rfl, le_rfl⟩) ⟨h1', g⟩ ha, hab]
      exact hF.eq_zero_two hR hout h0 i hbs ⟨hb.1, by linarith [hb.2]⟩
    rcases lt_or_gt_of_ne hu1 with g' | g'
    · exact hF.eq_zero_two hR hout h0 i hstrip ⟨g, g'⟩
    · obtain ⟨a, b, ha, hb, has, hbs, hab⟩ := hF.joinRight (i + 2) (i := i) (i' := i)
        (Or.inl ⟨by ring, by ring⟩)
      rw [show i + 2 - i = (2 : ℤ) by ring] at has hbs
      rw [hF.eq_two hstrip hbs (Or.inr (Or.inr ⟨le_rfl, le_rfl⟩)) ⟨g', h2'⟩ hb, ← hab]
      exact hF.eq_zero_two hR hout h0 i has ⟨by linarith [ha.1], ha.2⟩
  · exact hF.eq_zero_three hR hout h0 i hstrip (abs_lt.1 h)

end rules

theorem isConstNear_colourShift : IsConstNear colourShift :=
  fun _ h => eventually_colourShift_eq h

/-- Away from the triple points a point is on one curve only. -/
theorem not_both {φ t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) (hc : cubic t ^ 2 ≠ 1)
    (hp : sin (φ - chordAngle (thirdLeft t)) = 0) (hm : sin (φ - chordAngle (thirdRight t)) = 0) :
    False := by
  obtain ⟨a, ha⟩ := sin_eq_zero_iff.1 hp
  obtain ⟨b, hb⟩ := sin_eq_zero_iff.1 hm
  refine chordGap_ne_int_mul_pi ht hc (b - a) ?_
  simp only [chordGap]
  push_cast
  linarith

theorem obeysRule_colourShift : ObeysRule colourShift := by
  intro φ t w hb hc
  obtain ⟨ht, hcase⟩ := isBelow_iff.1 hb
  have hI : t ∈ Ioo (-2 : ℝ) 2 := by
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩ <;> rintro rfl <;>
      norm_num [cubic] at hc
  have h1 : t ≠ 1 := by rintro rfl; norm_num [cubic] at hc
  have h2 : t ≠ -1 := by rintro rfl; norm_num [cubic] at hc
  have hline : ∀ σ : ℝ, Tendsto (fun ε : ℝ => ((φ + σ * ε, t) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (φ, t)) :=
    fun σ => by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have : Continuous fun ε : ℝ => ((φ + σ * ε, t) : ℝ × ℝ) := by fun_prop
    simpa using this.tendsto 0
  rcases hcase with ⟨rfl, hs, hp⟩ | ⟨rfl, hs, hp⟩
  · obtain ⟨k, hk⟩ := (mem_plus_iff ht h1).1 ⟨hs, hp.le⟩
    have hm : t ≠ -1 → ∀ j : ℤ, φ - deckerMinus t ≠ 2 * π * j := fun _ j e =>
      not_both hI hc.ne hs ((mem_minus_iff ht h2).2 ⟨j, e⟩).1
    have hside := eventually_sides_plus hI h1 hk hm
    filter_upwards [(hline (-1)).eventually hside, (hline 1).eventually hside,
      eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hl hr hε
    have hε : 0 < ε := hε
    rw [show φ - ε = φ + -1 * ε by ring, hl, show φ + ε = φ + 1 * ε by ring, hr,
      if_pos (by linarith), if_neg (by intro h; linarith)]
    exact rule_plus hI h1 hk hm
  · obtain ⟨k, hk⟩ := (mem_minus_iff ht h2).1 ⟨hs, hp.le⟩
    have hm : t ≠ 1 → ∀ j : ℤ, φ - deckerPlus t ≠ 2 * π * j := fun _ j e =>
      not_both hI hc.ne ((mem_plus_iff ht h1).2 ⟨j, e⟩).1 hs
    have hside := eventually_sides_minus hI h2 hk hm
    filter_upwards [(hline (-1)).eventually hside, (hline 1).eventually hside,
      eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hl hr hε
    have hε : 0 < ε := hε
    rw [show φ - ε = φ + -1 * ε by ring, hl, show φ + ε = φ + 1 * ε by ring, hr,
      if_pos (by linarith), if_neg (by intro h; linarith)]
    exact rule_minus hI h2 hk hm

theorem colourShift_base : colourShift (2 * π, -√3) = 1 := by
  obtain ⟨hr2, h3, h31⟩ := sqrt_three_mem
  obtain ⟨-, ⟨p3', m3'⟩, -⟩ := decker_values
  have hpi := pi_pos
  obtain ⟨-, hp, hm⟩ : InStrip 1 0 (2 * π, -√3) := inStrip_of_mem ⟨by linarith, by linarith⟩
    (by intro h; linarith) (by intro h; linarith)
    (by rw [p3']; push_cast; constructor <;> linarith)
    (by rw [m3']; push_cast; constructor <;> linarith)
  rw [colourShift, if_pos (show (-√3) ∈ Ioo (-2 : ℝ) 2 from ⟨by linarith, by linarith⟩), hp, hm,
    decide_eq_true (show -√3 < 0 by linarith)]
  decide

/-- **The colourings of the turning trefoil.**  A function that is constant near every point off
the lower decker set and obeys the rule is `C + d * colourShift`. -/
theorem eq_add_mul_colourShift (hF : IsConstNear F) (hR : ObeysRule F) {q : ℝ × ℝ}
    (hq : q ∉ lowerSet) :
    F q = F (0, -3) + (F (2 * π, -√3) - F (0, -3)) * colourShift q := by
  set C := F (0, -3)
  set d := F (2 * π, -√3) - C
  let E : ℝ × ℝ → ZMod 3 := fun q => F q - C - d * colourShift q
  have h3 : (3 : ZMod 3) = 0 := by decide
  have hE : IsConstNear E := fun x hx => by
    filter_upwards [hF x hx, isConstNear_colourShift x hx] with y hy hy'
    simp only [E, hy, hy']
  have hRE : ObeysRule E := fun φ t w hb hc => by
    filter_upwards [hR φ t w hb hc, obeysRule_colourShift φ t w hb hc] with ε h h'
    simp only [E]
    linear_combination h - d * h' - C * h3
  have hout : ∀ x : ℝ × ℝ, x.2 < -2 → E x = 0 := fun x hx => by
    have hk : colourShift x = 0 := by
      rw [colourShift, if_neg]
      rintro ⟨h, -⟩
      linarith
    have hS : IsPreconnected ((univ : Set ℝ) ×ˢ Iio (-2 : ℝ)) :=
      isPreconnected_univ.prod isPreconnected_Iio
    have := hF.eq_of_isPreconnected hS
      (fun y hy hl => not_le.2 (show y.2 < -2 from hy.2) hl.1.1) (p := x) (q := (0, -3))
      ⟨trivial, hx⟩ ⟨trivial, show (-3 : ℝ) < -2 by norm_num⟩
    simp only [E, this, hk, C, sub_self, mul_zero]
  have h0 : E (2 * π, -√3) = 0 := by simp only [E, colourShift_base, d]; ring
  have := hE.eq_zero hRE hout h0 hq
  simp only [E] at this
  linear_combination this

end SurfaceKnot.TwistSpun
