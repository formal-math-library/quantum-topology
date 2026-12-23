import Canon.Other.Proofs.Lemmas.Knot.StateSurface.RadialTwist
import Mathlib.Topology.Order.IntermediateValue

/-!
# The state surface over the square of one crossing

In coordinates `(u, v)` of a square around a crossing, with the upper strand along the first axis
and the lower one along the second, and a height `z`, the surface of the all-`A` state is a half
twisted band between the two quadrants with `u v ≥ 0` and two walls hanging below the arcs of the
state circles. Its section by a plane across either strand meets each small sphere of a fixed
gauge in exactly one point.

## Main results

* `Canon.StateSurface.existsUnique_upperSection`, `Canon.StateSurface.existsUnique_lowerSection`
-/

noncomputable section

open Set

namespace Canon.StateSurface

/-- The sign of one of the two quadrants joined by the band. -/
def side (σ : Bool) : ℝ := if σ then 1 else -1

/-- The half twisted band: `u - v = (u + v) z`. -/
def band : Set ((ℝ × ℝ) × ℝ) :=
  {q | |q.1.1 + q.1.2| ≤ 1 ∧ |q.2| ≤ 1 ∧ q.1.1 - q.1.2 = (q.1.1 + q.1.2) * q.2}

/-- The arc of a state circle in one quadrant: along the axes, cut off by a diagonal. -/
def cornerArc (σ : Bool) : Set (ℝ × ℝ) :=
  {u | side σ * (u.1 + u.2) = max |u.1 - u.2| 1}

/-- The height of the upper edge of a wall. -/
def cornerTop (σ : Bool) (u : ℝ × ℝ) : ℝ := max (-1) (min 1 (side σ * (u.1 - u.2)))

/-- The wall below an arc, down to the depth `h`. -/
def cornerWall (σ : Bool) (h : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {q | q.1 ∈ cornerArc σ ∧ h ≤ q.2 ∧ q.2 ≤ cornerTop σ q.1}

/-- The band with the walls at its two ends. -/
def cornerSurface (h : Bool → ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  band ∪ cornerWall true (h true) ∪ cornerWall false (h false)

/-- A half turn about the vertical exchanges the two walls and keeps the band. -/
lemma mem_cornerSurface_neg {h : Bool → ℝ} {u v z : ℝ} :
    ((-u, -v), z) ∈ cornerSurface h ↔ ((u, v), z) ∈ cornerSurface fun σ => h (!σ) := by
  have e1 : |-u + -v| = |u + v| := by rw [← neg_add, abs_neg]
  have e2 : -u - -v = v - u := by ring
  have e3 : (v - u = (-u + -v) * z) ↔ (u - v = (u + v) * z) := by
    constructor <;> intro h <;> linarith
  have hb : ((-u, -v), z) ∈ band ↔ ((u, v), z) ∈ band := by
    simp only [band, mem_ofPred_eq, e1, e2, e3]
  have hw : ∀ σ d, ((-u, -v), z) ∈ cornerWall σ d ↔ ((u, v), z) ∈ cornerWall (!σ) d := by
    intro σ d
    cases σ <;> simp only [cornerWall, cornerArc, cornerTop, side, mem_ofPred_eq, e2,
      abs_sub_comm v u, if_true, Bool.false_eq_true, if_false, Bool.not_true, Bool.not_false,
      one_mul, neg_one_mul, neg_add, neg_neg, neg_sub, sub_neg_eq_add, neg_add_eq_sub, add_comm v u]
  simp only [cornerSurface, mem_union, hb, hw, Bool.not_true, Bool.not_false]
  tauto

/-- The walls are above any depth that is below both. -/
lemma mem_cornerSurface_of_le {h : Bool → ℝ} {q : (ℝ × ℝ) × ℝ} {d : ℝ} (hd : ∀ σ, h σ ≤ d)
    (hq : d ≤ q.2) :
    q ∈ cornerSurface h ↔ q ∈ band ∨
      (q.1 ∈ cornerArc true ∧ q.2 ≤ cornerTop true q.1) ∨
      (q.1 ∈ cornerArc false ∧ q.2 ≤ cornerTop false q.1) := by
  simp only [cornerSurface, cornerWall, mem_union, mem_ofPred_eq, (hd _).trans hq, true_and,
    or_assoc]

/-- The gauge of the sections across the strands. -/
def slopeGauge : Gauge where
  toFun x := 5 * |x.re| + |x.im - 2 * (|x.re|)|
  continuous := by fun_prop
  pos x hx := by
    rcases eq_or_ne x.re 0 with h | h
    · have : x.im ≠ 0 := fun h' => hx (Complex.ext h h')
      simp only [h, abs_zero, mul_zero, sub_zero, zero_add]
      positivity
    · have := abs_pos.2 h
      positivity
  smul r x hr := by
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_nonneg hr,
      ← mul_left_comm r, ← mul_sub]
    ring

/-- The gauge of a point with its coordinates written out. -/
lemma slopeGauge_apply (x : ℂ) : slopeGauge x = 5 * |x.re| + |x.im - 2 * (|x.re|)| := rfl

/-- A point of small gauge has small coordinates. -/
lemma bounds_of_slopeGauge_le {x : ℂ} {r : ℝ} (h : slopeGauge x ≤ r) :
    |x.re| ≤ r / 5 ∧ -r ≤ x.im ∧ x.im ≤ 2 * r := by
  rw [slopeGauge_apply] at h
  have h1 := abs_nonneg (x.im - 2 * |x.re|)
  have h2 := abs_nonneg x.re
  have h3 := le_abs_self (x.im - 2 * |x.re|)
  have h4 := neg_abs_le (x.im - 2 * |x.re|)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The gauge ignores the sign of the first coordinate. -/
lemma slopeGauge_conjNeg (a b : ℝ) : slopeGauge ⟨-a, b⟩ = slopeGauge ⟨a, b⟩ := by
  simp [slopeGauge_apply]

/-- The offset from the upper strand of the surface over a point of it, as a function of the
drop in height. -/
def upperOffset (u w : ℝ) : ℝ := min (-u * w / (2 + w)) (max (1 - u) 0)

/-- The section across the upper strand on the positive side of the crossing. -/
lemma mem_upperSection_iff {h : Bool → ℝ} (hh : ∀ σ, h σ ≤ -1) {u v w : ℝ} (hu : 0 ≤ u)
    (hv : |v| ≤ 1 / 5) (hw : -1 ≤ w) :
    ((u, v), 1 + w) ∈ cornerSurface h ↔ w ≤ 0 ∧ v = upperOffset u w := by
  obtain ⟨hv1, hv2⟩ := abs_le.1 hv
  have h2w : 0 < 2 + w := by linarith
  rw [mem_cornerSurface_of_le hh (by simp only; linarith)]
  simp only [band, cornerArc, cornerTop, side, mem_ofPred_eq, if_true, Bool.false_eq_true,
    if_false, one_mul, neg_one_mul]
  constructor
  · rintro (⟨hs, hz, hp⟩ | ⟨hs, hz⟩ | ⟨hs, -⟩)
    · obtain ⟨-, hz⟩ := abs_le.1 hz
      obtain ⟨-, hs⟩ := abs_le.1 hs
      have hvw : v = -u * w / (2 + w) := by rw [eq_div_iff h2w.ne']; linarith
      refine ⟨by linarith, ?_⟩
      rw [upperOffset, ← hvw, min_eq_left (le_max_of_le_left (by linarith))]
    · have hw0 : w ≤ 0 := by
        have := hz.trans (max_le (by norm_num) (min_le_left 1 (u - v)))
        linarith
      refine ⟨hw0, ?_⟩
      rw [upperOffset]
      rcases le_total |u - v| 1 with hp | hp
      · rw [max_eq_right hp] at hs
        have hv0 : 0 ≤ v := by linarith [(abs_le.1 hp).2]
        rw [max_eq_left (by linarith), min_eq_right]
        · linarith
        · rw [le_div_iff₀ h2w]
          rw [min_eq_right (abs_le.1 hp).2, max_eq_right (abs_le.1 hp).1] at hz
          obtain rfl : v = 1 - u := by linarith
          nlinarith
      · rw [max_eq_left hp] at hs
        rcases abs_cases (u - v) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hs hp
        · obtain rfl : v = 0 := by linarith
          rw [max_eq_right (by linarith), min_eq_right (div_nonneg (by nlinarith) h2w.le)]
        · linarith
    · rcases le_max_right |u - v| (1 : ℝ) |>.trans hs.ge with h'
      linarith
  · rintro ⟨hw0, rfl⟩
    unfold upperOffset at *
    rcases le_total (-u * w / (2 + w)) (max (1 - u) 0) with hc | hc
    · rw [min_eq_left hc] at *
      have e : -u * w / (2 + w) * (2 + w) = -u * w := div_mul_cancel₀ _ h2w.ne'
      have h0 : 0 ≤ -u * w / (2 + w) := div_nonneg (by nlinarith) h2w.le
      generalize -u * w / (2 + w) = v at *
      rcases le_or_gt u 1 with hu1 | hu1
      · rw [max_eq_left (by linarith)] at hc
        exact Or.inl ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
          by linarith⟩
      · rw [max_eq_right (by linarith)] at hc
        obtain rfl : v = 0 := le_antisymm hc h0
        rw [sub_zero, abs_of_nonneg hu, max_eq_left hu1.le, min_eq_left hu1.le,
          max_eq_right (by norm_num)]
        exact Or.inr (Or.inl ⟨add_zero u, by linarith⟩)
    · rw [min_eq_right hc] at *
      refine Or.inr (Or.inl ?_)
      rcases le_or_gt u 1 with hu1 | hu1
      · rw [max_eq_left (by linarith)] at *
        have h' : (1 - u) * (2 + w) ≤ -u * w := (le_div_iff₀ h2w).1 hc
        have hp : |u - (1 - u)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        rw [max_eq_right hp, min_eq_right (abs_le.1 hp).2, max_eq_right (abs_le.1 hp).1]
        exact ⟨by ring, by linarith⟩
      · rw [max_eq_right (by linarith), sub_zero, abs_of_nonneg hu, max_eq_left hu1.le,
          min_eq_left hu1.le, max_eq_right (by norm_num)]
        exact ⟨add_zero u, by linarith⟩

/-- Over the upper strand the section meets each small sphere of the gauge once. -/
theorem existsUnique_upperSection {h : Bool → ℝ} (hh : ∀ σ, h σ ≤ -1) {u r : ℝ} (hr₀ : 0 ≤ r)
    (hr : r ≤ 1) :
    ∃! x : ℂ, slopeGauge x = r ∧ ((u, x.re), 1 + x.im) ∈ cornerSurface h := by
  wlog hu : 0 ≤ u generalizing u h
  · obtain ⟨x, ⟨hx1, hx2⟩, huniq⟩ :=
      this (u := -u) (h := fun σ => h (!σ)) (fun σ => hh _) (by linarith [not_le.1 hu])
    refine ⟨⟨-x.re, x.im⟩, ⟨(slopeGauge_conjNeg _ _).trans hx1, ?_⟩, fun y ⟨hy1, hy2⟩ => ?_⟩
    · have := mem_cornerSurface_neg.2 hx2
      rwa [neg_neg] at this
    · have := huniq ⟨-y.re, y.im⟩ ⟨(slopeGauge_conjNeg _ _).trans hy1,
        mem_cornerSurface_neg.1 (by rwa [neg_neg, neg_neg])⟩
      rw [← this]
      simp
  let φ : ℝ → ℝ := fun w => 7 * upperOffset u w - w
  have hnn : ∀ w ∈ Icc (-1 : ℝ) 0, 0 ≤ upperOffset u w := fun w hw =>
    le_min (div_nonneg (by nlinarith [hw.2]) (by linarith [hw.1])) (le_max_right _ _)
  have hanti : StrictAntiOn φ (Icc (-1) 0) := fun a ha b hb hab => by
    have hle : upperOffset u b ≤ upperOffset u a := by
      refine min_le_min ?_ le_rfl
      rw [div_le_div_iff₀ (by linarith [hb.1]) (by linarith [ha.1])]
      nlinarith [ha.1, hb.2, mul_le_mul_of_nonneg_left hab.le hu]
    simp only [φ]; linarith
  have hcont : ContinuousOn φ (Icc (-1) 0) := by
    refine (continuousOn_const.mul (ContinuousOn.inf
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => ?_) continuousOn_const)).sub
      continuousOn_id
    linarith [hw.1]
  have h0 : φ 0 = 0 := by simp [φ, upperOffset]
  obtain ⟨w, hw, hwr⟩ : ∃ w ∈ Icc (-1 : ℝ) 0, φ w = r := by
    refine intermediate_value_Icc' (by norm_num) hcont ⟨h0.le.trans hr₀, hr.trans ?_⟩
    simp only [φ]; linarith [hnn (-1) (by simp)]
  have hgauge : ∀ w ∈ Icc (-1 : ℝ) 0, slopeGauge ⟨upperOffset u w, w⟩ = φ w := fun w hw => by
    have := hnn w hw
    simp only [slopeGauge_apply, φ, abs_of_nonneg this]
    rw [abs_of_nonpos (by linarith [hw.2])]
    ring
  refine ⟨⟨upperOffset u w, w⟩, ⟨(hgauge w hw).trans hwr,
    (mem_upperSection_iff hh hu ?_ hw.1).2 ⟨hw.2, rfl⟩⟩, fun x ⟨hx, hxm⟩ => ?_⟩
  · have := bounds_of_slopeGauge_le (((hgauge w hw).trans hwr).trans_le hr)
    linarith [this.1]
  · obtain ⟨b1, b2, -⟩ := bounds_of_slopeGauge_le (hx.trans_le hr)
    obtain ⟨hxw, hxv⟩ := (mem_upperSection_iff hh hu (by linarith) b2).1 hxm
    have hxeq : x = ⟨upperOffset u x.im, x.im⟩ := Complex.ext hxv rfl
    rw [hxeq, hgauge _ ⟨b2, hxw⟩, ← hwr] at hx
    obtain e := hanti.injOn ⟨b2, hxw⟩ hw hx
    rw [hxeq, e]

/-- The section across the lower strand on the positive side of the crossing: the band, then the
wall. -/
lemma mem_lowerSection_iff {h : Bool → ℝ} (hh : ∀ σ, h σ ≤ -2) {u v w : ℝ} (hv : 0 ≤ v)
    (hu : |u| ≤ 1 / 5) (hw : -1 ≤ w) (hw' : w < 2) :
    ((u, v), -1 + w) ∈ cornerSurface h ↔
      0 ≤ u ∧ (0 ≤ w ∧ u + v ≤ 1 ∧ u * (2 - w) = v * w ∨
        u = max (1 - v) 0 ∧ w ≤ 2 * u) := by
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  rw [mem_cornerSurface_of_le hh (by simp only; linarith)]
  simp only [band, cornerArc, cornerTop, side, mem_ofPred_eq, if_true, Bool.false_eq_true,
    if_false, one_mul, neg_one_mul]
  constructor
  · rintro (⟨hs, hz, hp⟩ | ⟨hs, hz⟩ | ⟨hs, -⟩)
    · obtain ⟨hz, -⟩ := abs_le.1 hz
      obtain ⟨-, hs⟩ := abs_le.1 hs
      have hw0 : 0 ≤ w := by linarith
      have e : u * (2 - w) = v * w := by linarith
      exact ⟨nonneg_of_mul_nonneg_left (e ▸ mul_nonneg hv hw0) (by linarith),
        Or.inl ⟨hw0, hs, e⟩⟩
    · rcases le_total |u - v| 1 with hp | hp
      · rw [max_eq_right hp] at hs
        rw [min_eq_right (abs_le.1 hp).2, max_eq_right (abs_le.1 hp).1] at hz
        have hu0 : 0 ≤ u := by linarith [(abs_le.1 hp).1]
        exact ⟨hu0, Or.inr ⟨by rw [max_eq_left (by linarith)]; linarith, by linarith⟩⟩
      · rw [max_eq_left hp] at hs
        rcases abs_cases (u - v) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hs hp
        · linarith
        · obtain rfl : u = 0 := by linarith
          rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hz
          exact ⟨le_rfl, Or.inr ⟨by rw [max_eq_right (by linarith)], by linarith⟩⟩
    · have := (le_max_right |u - v| 1).trans hs.ge
      linarith
  · rintro ⟨hu0, ⟨hw0, hs, e⟩ | ⟨rfl, hwu⟩⟩
    · exact Or.inl ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
        by linarith⟩
    · refine Or.inr (Or.inl ?_)
      rcases le_or_gt v 1 with hv1 | hv1
      · rw [max_eq_left (by linarith)] at *
        have hp : |1 - v - v| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        rw [max_eq_right hp, min_eq_right (abs_le.1 hp).2, max_eq_right (abs_le.1 hp).1]
        exact ⟨by ring, by linarith⟩
      · rw [max_eq_right (by linarith)] at *
        rw [zero_sub, abs_neg, abs_of_nonneg hv, max_eq_left hv1.le,
          min_eq_right (by linarith), max_eq_left (by linarith)]
        exact ⟨zero_add v, by linarith⟩

/-- Over the lower strand the section meets each small sphere of the gauge once. -/
theorem existsUnique_lowerSection {h : Bool → ℝ} (hh : ∀ σ, h σ ≤ -2) {v r : ℝ} (hr₀ : 0 ≤ r)
    (hr : r ≤ 1 / 2) :
    ∃! x : ℂ, slopeGauge x = r ∧ ((x.re, v), -1 + x.im) ∈ cornerSurface h := by
  wlog hv : 0 ≤ v generalizing v h
  · obtain ⟨x, ⟨hx1, hx2⟩, huniq⟩ :=
      this (v := -v) (h := fun σ => h (!σ)) (fun σ => hh _) (by linarith [not_le.1 hv])
    refine ⟨⟨-x.re, x.im⟩, ⟨(slopeGauge_conjNeg _ _).trans hx1, ?_⟩, fun y ⟨hy1, hy2⟩ => ?_⟩
    · have := mem_cornerSurface_neg.2 hx2
      rwa [neg_neg] at this
    · have := huniq ⟨-y.re, y.im⟩ ⟨(slopeGauge_conjNeg _ _).trans hy1,
        mem_cornerSurface_neg.1 (by rwa [neg_neg, neg_neg])⟩
      rw [← this]
      simp
  set a := max (1 - v) 0
  have ha : 0 ≤ a := le_max_right _ _
  have hmem : ∀ x : ℂ, slopeGauge x = r → (((x.re, v), -1 + x.im) ∈ cornerSurface h ↔
      0 ≤ x.re ∧ (0 ≤ x.im ∧ x.re + v ≤ 1 ∧ x.re * (2 - x.im) = v * x.im ∨
        x.re = a ∧ x.im ≤ 2 * x.re)) := fun x hx => by
    obtain ⟨b1, b2, b3⟩ := bounds_of_slopeGauge_le (hx.trans_le hr)
    exact mem_lowerSection_iff hh hv (by linarith) (by linarith) (by linarith)
  -- on the band the gauge is `3 u + w`, on the wall `7 u - w`
  have hband : ∀ x : ℂ, 0 ≤ x.re → 0 ≤ x.im → x.im < 2 → x.re + v ≤ 1 →
      x.re * (2 - x.im) = v * x.im → 2 * x.re ≤ x.im ∧ slopeGauge x = 3 * x.re + x.im := by
    intro x h0 hw hw2 hs e
    have : 2 * x.re ≤ x.im := by nlinarith [mul_le_mul_of_nonneg_right hs hw]
    refine ⟨this, ?_⟩
    rw [slopeGauge_apply, abs_of_nonneg h0, abs_of_nonneg (by linarith)]
    ring
  have hwall : ∀ x : ℂ, 0 ≤ x.re → x.im ≤ 2 * x.re → slopeGauge x = 7 * x.re - x.im := by
    intro x h0 hw
    rw [slopeGauge_apply, abs_of_nonneg h0, abs_of_nonpos (by linarith)]
    ring
  rcases le_or_gt (5 * a) r with har | har
  · refine ⟨⟨a, 7 * a - r⟩, ?_, fun x ⟨hx, hxm⟩ => ?_⟩
    · have e : slopeGauge ⟨a, 7 * a - r⟩ = r := by
        rw [hwall _ ha (by simp only; linarith)]
        simp
      exact ⟨e, (hmem _ e).2 ⟨ha, Or.inr ⟨rfl, by simp only; linarith⟩⟩⟩
    · obtain ⟨b1, b2, b3⟩ := bounds_of_slopeGauge_le (hx.trans_le hr)
      obtain ⟨h0, ⟨hw, hs, e⟩ | ⟨e, hw⟩⟩ := (hmem x hx).1 hxm
      · obtain ⟨hle, hg⟩ := hband x h0 hw (by linarith) hs e
        rw [hx] at hg
        have hva : 1 - v = a := (max_eq_left (by linarith)).symm
        -- the band stays below the corner, which it reaches at gauge `5 a`
        have hxa : x.re = a := by
          by_contra hne
          have hlt : x.re < a := lt_of_le_of_ne (by linarith) hne
          have : x.im < 2 * a := by
            by_contra hge
            nlinarith [not_lt.1 hge]
          linarith
        have hxw : x.im = 2 * a := by
          rw [hxa, ← hva] at e
          linarith
        exact Complex.ext hxa (by simp only; linarith)
      · rw [hwall x h0 hw] at hx
        exact Complex.ext e (by simp only; linarith)
  · have hva : 1 - v = a := (max_eq_left (by
      by_contra hn
      simp only [a, max_eq_right (le_of_not_ge hn)] at har
      linarith)).symm
    have hv1 : v ≤ 1 := by linarith
    let φ : ℝ → ℝ := fun w => 3 * (v * w / (2 - w)) + w
    set T := min (2 * a) (3 / 2)
    have hT : T ≤ 2 * a ∧ T ≤ 3 / 2 := ⟨min_le_left _ _, min_le_right _ _⟩
    have hmono : ∀ p q, 0 ≤ p → p < q → q < 2 → φ p < φ q := fun p q hp hpq hq => by
      have : v * p / (2 - p) ≤ v * q / (2 - q) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left hpq.le hv]
      simp only [φ]; linarith
    have hcont : ContinuousOn φ (Icc 0 T) := by
      refine (continuousOn_const.mul
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => ?_)).add continuousOn_id
      linarith [hw.2, hT.2]
    have htop : r ≤ φ T := by
      simp only [φ]
      rcases min_choice (2 * a) (3 / 2) with e | e
      · have : v * T / (2 - T) = a := by
          rw [div_eq_iff (by linarith [hT.2]), show T = 2 * a from e, ← hva]
          ring
        rw [this, show T = 2 * a from e]
        linarith
      · have : 0 ≤ v * T / (2 - T) :=
          div_nonneg (mul_nonneg hv (by rw [show T = _ from e]; norm_num)) (by linarith [hT.2])
        rw [show T = 3 / 2 from e] at this ⊢
        linarith
    obtain ⟨w, hw, hwr⟩ : ∃ w ∈ Icc 0 T, φ w = r :=
      intermediate_value_Icc (le_min (by linarith) (by norm_num)) hcont
        ⟨by simpa [φ] using hr₀, htop⟩
    have hw2 : w < 2 := by linarith [hw.2, hT.2]
    have hu0 : 0 ≤ v * w / (2 - w) := div_nonneg (mul_nonneg hv hw.1) (by linarith)
    have hua : v * w / (2 - w) + v ≤ 1 := by
      have : v * w / (2 - w) ≤ a := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [hw.2, hT.1]
      linarith
    have he : v * w / (2 - w) * (2 - w) = v * w := div_mul_cancel₀ _ (by linarith)
    have hg : slopeGauge ⟨v * w / (2 - w), w⟩ = r :=
      ((hband ⟨_, w⟩ hu0 hw.1 hw2 hua he).2).trans hwr
    refine ⟨⟨v * w / (2 - w), w⟩, ⟨hg, (hmem _ hg).2 ⟨hu0, Or.inl ⟨hw.1, hua, he⟩⟩⟩,
      fun x ⟨hx, hxm⟩ => ?_⟩
    obtain ⟨b1, b2, b3⟩ := bounds_of_slopeGauge_le (hx.trans_le hr)
    obtain ⟨h0, ⟨hxw, hs, e⟩ | ⟨e, hxw⟩⟩ := (hmem x hx).1 hxm
    · have hxu : x.re = v * x.im / (2 - x.im) := by rw [eq_div_iff (by linarith)]; exact e
      rw [(hband x h0 hxw (by linarith) hs e).2, hxu] at hx
      have hxeq : x.im = w := by
        rcases lt_trichotomy x.im w with hlt | heq | hgt
        · have := hmono _ _ hxw hlt hw2
          simp only [φ] at this hwr; linarith
        · exact heq
        · have := hmono _ _ hw.1 hgt (by linarith)
          simp only [φ] at this hwr; linarith
      exact Complex.ext (by rw [hxu, hxeq]) hxeq
    · rw [hwall x h0 hxw] at hx
      linarith

end Canon.StateSurface
