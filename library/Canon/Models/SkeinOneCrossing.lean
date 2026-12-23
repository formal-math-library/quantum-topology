import Canon.Skein.TameBalls

noncomputable section

namespace SkeinAlgebraSanity.OneCrossing

open Canon.Skein Canon.Skein.Kauffman Set Topology

/-- The sup norm `max(|p|, |q|)` of a point of the plane. -/
def supN (v : ℝ × ℝ) : ℝ := max |v.1| |v.2|

/-- The vertical profile `clamp(2q, −1, 1)` of the square side. -/
def gq (q : ℝ) : ℝ := max (-1) (min 1 (2 * q))

/-- The horizontal profile `min(1, 2 − 2|q|)` of the square side. -/
def hq (q : ℝ) : ℝ := min 1 (2 - 2 * |q|)

/-- The `x`-coordinate of the band at the square point `(p, q)` and width `w`. -/
def bandX (p q w : ℝ) : ℝ := p + (p / 2 + w) * hq q

/-- The `y`-coordinate of the band at the square point `(p, q)` and width `w`. -/
def bandY (p q w : ℝ) : ℝ := (p / 2 + w) * gq q

/-- The height of the band's core: `±(1 − |p|)/4` on the strands, `0` on the caps. -/
def bandT (p q : ℝ) : ℝ := gq q * max 0 (1 - |p|) / 4

/-- The core height of the band is at most `1/4` in absolute value. -/
theorem abs_bandT_le (p q : ℝ) : |bandT p q| ≤ 1 / 4 := by
  unfold bandT gq
  rw [abs_le]
  constructor
  · rcases le_total 0 (1 - |p|) with h | h
    · rw [max_eq_right h]
      have : 0 ≤ |p| := abs_nonneg p
      rcases le_total 1 (2 * q) with h' | h'
      · rw [min_eq_left h', max_eq_right (by norm_num)]; linarith
      · rw [min_eq_right h']
        rcases le_total (-1) (2 * q) with h'' | h''
        · rw [max_eq_right h'']; nlinarith
        · rw [max_eq_left h'']; linarith
    · rw [max_eq_left h]; norm_num
  · rcases le_total 0 (1 - |p|) with h | h
    · rw [max_eq_right h]
      have : 0 ≤ |p| := abs_nonneg p
      rcases le_total 1 (2 * q) with h' | h'
      · rw [min_eq_left h', max_eq_right (by norm_num)]; linarith
      · rw [min_eq_right h']
        rcases le_total (-1) (2 * q) with h'' | h''
        · rw [max_eq_right h'']; nlinarith
        · rw [max_eq_left h'']; linarith
    · rw [max_eq_left h]; norm_num

/-- Every point of the boundary of the square lies on a strand or on a cap. -/
theorem square_cases {p q : ℝ} (h : supN (p, q) = 1) :
    (|p| < 1 ∧ (q = 1 ∨ q = -1)) ∨ (p = 1 ∧ |q| ≤ 1) ∨ (p = -1 ∧ |q| ≤ 1) := by
  unfold supN at h
  simp only at h
  rcases lt_or_eq_of_le (show |p| ≤ 1 from h ▸ le_max_left _ _) with hp | hp
  · refine Or.inl ⟨hp, ?_⟩
    have hq : |q| = 1 := by
      rcases le_total |p| |q| with h' | h'
      · rwa [max_eq_right h'] at h
      · rw [max_eq_left h'] at h; linarith
    rcases abs_cases q with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · left; linarith
    · right; linarith
  · have hq : |q| ≤ 1 := h ▸ le_max_right _ _
    rcases abs_cases p with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · exact Or.inr (Or.inl ⟨by linarith, hq⟩)
    · exact Or.inr (Or.inr ⟨by linarith, hq⟩)

/-- The vertical profile is `1` at `q = 1`. -/
theorem gq_one : gq 1 = 1 := by norm_num [gq]
/-- The vertical profile is `−1` at `q = −1`. -/
theorem gq_neg_one : gq (-1) = -1 := by norm_num [gq]
/-- The horizontal profile is `0` at `q = 1`. -/
theorem hq_one : hq 1 = 0 := by norm_num [hq]
/-- The horizontal profile is `0` at `q = −1`. -/
theorem hq_neg_one : hq (-1) = 0 := by norm_num [hq]

/-- The horizontal profile is non-negative on `[−1, 1]`. -/
theorem hq_nonneg {q : ℝ} (hq' : |q| ≤ 1) : 0 ≤ hq q := by
  unfold hq; exact le_min zero_le_one (by linarith)

/-- The vertical profile is `1` for `q ≥ 1/2`. -/
theorem gq_of_ge {q : ℝ} (h : 1 / 2 ≤ q) : gq q = 1 := by
  unfold gq; rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

/-- The vertical profile is `−1` for `q ≤ −1/2`. -/
theorem gq_of_le {q : ℝ} (h : q ≤ -1 / 2) : gq q = -1 := by
  unfold gq; rw [min_eq_right (by linarith), max_eq_left (by linarith)]

/-- The vertical profile is `2q` for `|q| ≤ 1/2`. -/
theorem gq_of_abs_le {q : ℝ} (h : |q| ≤ 1 / 2) : gq q = 2 * q := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  unfold gq; rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- The horizontal profile is `2 − 2q` for `q ≥ 1/2`. -/
theorem hq_of_ge {q : ℝ} (h : 1 / 2 ≤ q) : hq q = 2 - 2 * q := by
  unfold hq; rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]

/-- The horizontal profile is `2 + 2q` for `q ≤ −1/2`. -/
theorem hq_of_le {q : ℝ} (h : q ≤ -1 / 2) : hq q = 2 + 2 * q := by
  unfold hq; rw [abs_of_nonpos (by linarith), min_eq_right (by linarith)]; ring

/-- The horizontal profile is `1` for `|q| ≤ 1/2`. -/
theorem hq_of_abs_le {q : ℝ} (h : |q| ≤ 1 / 2) : hq q = 1 := by
  unfold hq; rw [min_eq_left (by linarith)]

/-- On a side of the square the two profiles run along the half square `max(h, |g|) = 1`. -/
theorem max_hq_gq {q : ℝ} (h : |q| ≤ 1) : max (hq q) |gq q| = 1 := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  rcases le_total (1 / 2) q with h₃ | h₃
  · rw [gq_of_ge h₃, hq_of_ge h₃, abs_one, max_eq_right (by linarith)]
  rcases le_total q (-1 / 2) with h₄ | h₄
  · rw [gq_of_le h₄, hq_of_le h₄, abs_neg, abs_one, max_eq_right (by linarith)]
  have h₅ : |q| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, h₃⟩
  rw [gq_of_abs_le h₅, hq_of_abs_le h₅, max_eq_left]
  rw [abs_mul, abs_two]; linarith

/-- The two profiles together determine the point of the side. -/
theorem eq_of_hq_gq {q q' : ℝ} (hh : hq q = hq q')
    (hg : gq q = gq q') : q = q' := by
  unfold hq gq at *
  rcases abs_cases q with ⟨h₁, h₃⟩ | ⟨h₁, h₃⟩ <;> rcases abs_cases q' with ⟨h₂, h₄⟩ | ⟨h₂, h₄⟩ <;>
    rw [h₁, h₂] at hh <;> simp only [min_def, max_def] at hh hg <;> split_ifs at hh hg <;> linarith

/-- On a strand (`|p| < 1`, `q = ±1`) the band is the graph `y = q (p/2 + w)` over `x = p`. -/
theorem strand_data {p q w : ℝ} (hp : |p| ≤ 1) (hq' : q = 1 ∨ q = -1) :
    bandX p q w = p ∧ bandY p q w = q * (p / 2 + w) ∧ bandT p q = q * (1 - |p|) / 4 := by
  have hm : max 0 (1 - |p|) = 1 - |p| := max_eq_right (by linarith)
  rcases hq' with rfl | rfl
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [bandX, bandY, bandT, hq_one, gq_one, hm] <;> ring
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [bandX, bandY, bandT, hq_neg_one, gq_neg_one, hm] <;> ring

/-- On a cap (`p = ±1`) the band is flat: its core height is `0`. -/
theorem bandT_side {p q : ℝ} (hp : |p| = 1) : bandT p q = 0 := by
  simp [bandT, hp]

/-- A positive rescaling of the half square `max(h, |g|) = 1` determines the scale and the point. -/
theorem side_scale {c c' h g h' g' : ℝ} (hc : 0 < c) (hc' : 0 < c') (hm : max h |g| = 1)
    (hm' : max h' |g'| = 1) (hx : c * h = c' * h') (hy : c * g = c' * g') :
    c = c' ∧ h = h' ∧ g = g' := by
  have e : ∀ {c h g : ℝ}, 0 < c → max h |g| = 1 → max (c * h) |c * g| = c := fun {c h g} hc hm => by
    rw [abs_mul, abs_of_pos hc, ← mul_max_of_nonneg _ _ hc.le, hm, mul_one]
  have hcc : c = c' := by rw [← e hc hm, ← e hc' hm', hx, hy]
  subst hcc
  exact ⟨rfl, mul_left_cancel₀ hc.ne' hx, mul_left_cancel₀ hc.ne' hy⟩

/-- The thickened band is injective: the solid torus of the knot is embedded. The two strands
overlap in the plane only where `|x| ≤ 1/4`, and there their heights differ by at least `3/8`,
more than the thickening `1/4` can bridge. -/
theorem band_injective {p q p' q' w w' u u' : ℝ} (hS : supN (p, q) = 1)
    (hS' : supN (p', q') = 1) (hw : |w| ≤ 1 / 8) (hw' : |w'| ≤ 1 / 8) (hu : |u| ≤ 1)
    (hu' : |u'| ≤ 1) (hX : bandX p q w = bandX p' q' w') (hY : bandY p q w = bandY p' q' w')
    (hT : bandT p q + u / 8 = bandT p' q' + u' / 8) : p = p' ∧ q = q' ∧ w = w' ∧ u = u' := by
  obtain ⟨hw₁, hw₂⟩ := abs_le.mp hw
  obtain ⟨hw₁', hw₂'⟩ := abs_le.mp hw'
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  obtain ⟨hu₁', hu₂'⟩ := abs_le.mp hu'
  rcases square_cases hS with ⟨hp, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ <;>
    rcases square_cases hS' with ⟨hp', hq''⟩ | ⟨rfl, hq''⟩ | ⟨rfl, hq''⟩
  ·
    obtain ⟨x₁, y₁, t₁⟩ := strand_data (w := w) hp.le hq'
    obtain ⟨x₂, y₂, t₂⟩ := strand_data (w := w') hp'.le hq''
    rw [x₁, x₂] at hX
    subst hX
    rw [y₁, y₂] at hY
    rw [t₁, t₂] at hT
    have hpa := abs_nonneg p
    rcases hq' with rfl | rfl <;> rcases hq'' with rfl | rfl
    · have : w = w' := by linarith
      exact ⟨rfl, rfl, this, by linarith⟩
    · exfalso
      have hp4 : |p| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · exfalso
      have hp4 : |p| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · have : w = w' := by linarith
      exact ⟨rfl, rfl, this, by linarith⟩
  · exfalso
    obtain ⟨x₁, -, -⟩ := strand_data (w := w) hp.le hq'
    have := mul_nonneg (show (0 : ℝ) ≤ 1 / 2 + w' by linarith) (hq_nonneg hq'')
    have := (abs_lt.mp hp).2
    rw [x₁] at hX; simp only [bandX] at hX
    linarith
  · exfalso
    obtain ⟨x₁, -, -⟩ := strand_data (w := w) hp.le hq'
    have := mul_nonneg (show (0 : ℝ) ≤ 1 / 2 - w' by linarith) (hq_nonneg hq'')
    have := (abs_lt.mp hp).1
    rw [x₁] at hX; simp only [bandX] at hX
    linarith
  · exfalso
    obtain ⟨x₂, -, -⟩ := strand_data (w := w') hp'.le hq''
    have := mul_nonneg (show (0 : ℝ) ≤ 1 / 2 + w by linarith) (hq_nonneg hq')
    have := (abs_lt.mp hp').2
    rw [x₂] at hX; simp only [bandX] at hX
    linarith
  ·
    have hx : (1 / 2 + w) * hq q = (1 / 2 + w') * hq q' := by
      simp only [bandX] at hX; linarith
    have hy : (1 / 2 + w) * gq q = (1 / 2 + w') * gq q' := by
      simp only [bandY] at hY; linarith
    obtain ⟨hc, hh, hg⟩ := side_scale (by linarith) (by linarith) (max_hq_gq hq')
      (max_hq_gq hq'') hx hy
    rw [bandT_side (by norm_num), bandT_side (by norm_num)] at hT
    exact ⟨rfl, eq_of_hq_gq hh hg, by linarith, by linarith⟩
  · exfalso
    have := mul_nonneg (show (0 : ℝ) ≤ 1 / 2 + w by linarith) (hq_nonneg hq')
    have := mul_nonneg (show (0 : ℝ) ≤ 1 / 2 - w' by linarith) (hq_nonneg hq'')
    simp only [bandX] at hX
    linarith
  · exfalso
    obtain ⟨x₂, -, -⟩ := strand_data (w := w') hp'.le hq''
    have := mul_nonneg (show (0 : ℝ) ≤ 1 / 2 - w by linarith) (hq_nonneg hq')
    have := (abs_lt.mp hp').1
    rw [x₂] at hX; simp only [bandX] at hX
    linarith
  · exfalso
    have := mul_nonneg (show (0 : ℝ) ≤ 1 / 2 - w by linarith) (hq_nonneg hq')
    have := mul_nonneg (show (0 : ℝ) ≤ 1 / 2 + w' by linarith) (hq_nonneg hq'')
    simp only [bandX] at hX
    linarith
  ·
    have hx : (1 / 2 - w) * hq q = (1 / 2 - w') * hq q' := by
      simp only [bandX] at hX; linarith
    have hy : (1 / 2 - w) * gq q = (1 / 2 - w') * gq q' := by
      simp only [bandY] at hY; linarith
    obtain ⟨hc, hh, hg⟩ := side_scale (by linarith) (by linarith) (max_hq_gq hq')
      (max_hq_gq hq'') hx hy
    rw [bandT_side (by norm_num), bandT_side (by norm_num)] at hT
    exact ⟨rfl, eq_of_hq_gq hh hg, by linarith, by linarith⟩

/-- A cap point whose `x`-coordinate lies in `[−1, 1]` is a corner of the square. -/
theorem corner_of_side {p q w : ℝ} (hp : p = 1 ∨ p = -1) (hq' : |q| ≤ 1) (hw : |w| ≤ 1 / 8)
    (hX : |bandX p q w| ≤ 1) : q = 1 ∨ q = -1 := by
  obtain ⟨hw₁, hw₂⟩ := abs_le.mp hw
  obtain ⟨hX₁, hX₂⟩ := abs_le.mp hX
  have h0 := hq_nonneg hq'
  have hz : hq q = 0 := by
    rcases hp with rfl | rfl <;> simp only [bandX] at hX₁ hX₂
    · by_contra hne
      have := mul_pos (show (0 : ℝ) < 1 / 2 + w by linarith) (lt_of_le_of_ne h0 (Ne.symm hne))
      linarith
    · by_contra hne
      have := mul_pos (show (0 : ℝ) < 1 / 2 - w by linarith) (lt_of_le_of_ne h0 (Ne.symm hne))
      linarith
  have : |q| = 1 := by
    unfold hq at hz
    rcases le_total 1 (2 - 2 * |q|) with h | h
    · rw [min_eq_left h] at hz; norm_num at hz
    · rw [min_eq_right h] at hz; linarith
  rcases abs_cases q with ⟨h, -⟩ | ⟨h, -⟩
  · left; linarith
  · right; linarith

/-- A point of the unit circle satisfies `Re² + Im² = 1`. -/
theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  linarith [sq (z : ℂ).re, sq (z : ℂ).im]

/-- The sup norm of a point of the unit circle is positive. -/
theorem supN_circle_pos (z : Circle) : 0 < supN ((z : ℂ).re, (z : ℂ).im) := by
  by_contra h
  rw [not_lt] at h
  have h₁ : |(z : ℂ).re| ≤ 0 := (le_max_left _ _).trans h
  have h₂ : |(z : ℂ).im| ≤ 0 := (le_max_right _ _).trans h
  have e₁ : (z : ℂ).re = 0 := abs_nonpos_iff.mp h₁
  have e₂ : (z : ℂ).im = 0 := abs_nonpos_iff.mp h₂
  have := re_sq_add_im_sq z
  rw [e₁, e₂] at this
  norm_num at this

/-- The sup norm is continuous. -/
@[fun_prop]
theorem continuous_supN : Continuous supN :=
  (continuous_abs.comp continuous_fst).max (continuous_abs.comp continuous_snd)

/-- The radial projection `z ↦ z / max(|Re z|, |Im z|)` of the circle onto the boundary of the
square `[−1, 1]²`. -/
def sq (z : Circle) : ℝ × ℝ :=
  ((z : ℂ).re / supN ((z : ℂ).re, (z : ℂ).im), (z : ℂ).im / supN ((z : ℂ).re, (z : ℂ).im))

/-- The radial projection onto the boundary of the square is continuous. -/
@[fun_prop]
theorem continuous_sq : Continuous sq := by
  have hre : Continuous fun z : Circle => (z : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun z : Circle => (z : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  have hn : Continuous fun z : Circle => supN ((z : ℂ).re, (z : ℂ).im) :=
    (continuous_abs.comp hre).max (continuous_abs.comp him)
  exact (hre.div hn fun z => (supN_circle_pos z).ne').prodMk
    (him.div hn fun z => (supN_circle_pos z).ne')

/-- The sup norm is homogeneous under division by a positive number. -/
theorem supN_div {a b c : ℝ} (hc : 0 < c) : supN (a / c, b / c) = supN (a, b) / c := by
  simp only [supN, abs_div, abs_of_pos hc]
  exact max_div_div_right hc.le _ _

/-- The radial projection lands on the boundary of the square. -/
theorem supN_sq (z : Circle) : supN (sq z) = 1 := by
  rw [sq, supN_div (supN_circle_pos z), div_self (supN_circle_pos z).ne']

/-- The radial projection is injective. -/
theorem sq_injective : Function.Injective sq := by
  intro z z' h
  have hm := supN_circle_pos z
  have hm' := supN_circle_pos z'
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp h
  simp only [sq] at h₁ h₂
  rw [div_eq_div_iff hm.ne' hm'.ne'] at h₁ h₂
  set m := supN ((z : ℂ).re, (z : ℂ).im)
  set m' := supN ((z' : ℂ).re, (z' : ℂ).im)
  have n := re_sq_add_im_sq z
  have n' := re_sq_add_im_sq z'
  have hsq : m' ^ 2 = m ^ 2 := by
    rw [← mul_one (m' ^ 2), ← n, ← mul_one (m ^ 2), ← n']
    linear_combination ((z : ℂ).re * m' + (z' : ℂ).re * m) * h₁ +
      ((z : ℂ).im * m' + (z' : ℂ).im * m) * h₂
  have hmm : m = m' := by nlinarith
  rw [← hmm] at h₁ h₂
  exact Circle.ext (Complex.ext (mul_right_cancel₀ hm.ne' h₁) (mul_right_cancel₀ hm.ne' h₂))

/-- Every point of the boundary of the square is a radial projection. -/
theorem sq_surjective {v : ℝ × ℝ} (hv : supN v = 1) : ∃ z : Circle, sq z = v := by
  have hpos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    by_contra h
    rw [not_lt] at h
    have e₁ : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have e₂ : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    simp [supN, e₁, e₂] at hv
  set n := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
  have hn : 0 < n := Real.sqrt_pos.mpr hpos
  have hn2 : n ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt hpos.le
  have hnorm : ‖(⟨v.1 / n, v.2 / n⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    field_simp
    linarith
  refine ⟨⟨⟨v.1 / n, v.2 / n⟩, mem_sphere_zero_iff_norm.mpr hnorm⟩, ?_⟩
  show (v.1 / n / supN (v.1 / n, v.2 / n), v.2 / n / supN (v.1 / n, v.2 / n)) = v
  rw [supN_div hn, hv]
  ext <;> field_simp

/-- The width `w = (r − 1/2)/4 ∈ [−1/8, 1/8]` across the band. -/
def wOf (r : unitInterval) : ℝ := ((r : ℝ) - 1 / 2) / 4

/-- The width across the band is at most `1/8` in absolute value. -/
theorem abs_wOf_le (r : unitInterval) : |wOf r| ≤ 1 / 8 := by
  have := r.2.1
  have := r.2.2
  unfold wOf
  rw [abs_le]
  constructor <;> linarith

/-- A height of the track interval is at most `1` in absolute value. -/
theorem abs_track_le (u : TrackInterval) : |(u : ℝ)| ≤ 1 := abs_le.mpr u.2

/-- The thickened band stays in the track interval. -/
theorem tube_mem (p q u : ℝ) (hu : |u| ≤ 1) : bandT p q + u / 8 ∈ TrackInterval := by
  have h := abs_le.mp (abs_bandT_le p q)
  have h' := abs_le.mp hu
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]

/-- The zero height of the track interval. -/
def zeroT : TrackInterval := ⟨0, by norm_num⟩

/-- The solid torus of the knot: the band thickened vertically by `u/8`. -/
def tube : C(Fin 1 × Circle × unitInterval × TrackInterval, (ℝ × ℝ) × TrackInterval) where
  toFun x := ((bandX (sq x.2.1).1 (sq x.2.1).2 (wOf x.2.2.1),
    bandY (sq x.2.1).1 (sq x.2.1).2 (wOf x.2.2.1)),
    ⟨bandT (sq x.2.1).1 (sq x.2.1).2 + (x.2.2.2 : ℝ) / 8,
      tube_mem _ _ _ (abs_track_le x.2.2.2)⟩)
  continuous_toFun := by
    have h₁ : Continuous fun x : Fin 1 × Circle × unitInterval × TrackInterval =>
        (sq x.2.1, wOf x.2.2.1, (x.2.2.2 : ℝ)) :=
      (continuous_sq.comp (by fun_prop)).prodMk (by unfold wOf; fun_prop)
    have h₂ : Continuous fun y : (ℝ × ℝ) × ℝ × ℝ =>
        ((bandX y.1.1 y.1.2 y.2.1, bandY y.1.1 y.1.2 y.2.1), bandT y.1.1 y.1.2 + y.2.2 / 8) := by
      unfold bandX bandY bandT hq gq
      fun_prop
    exact ((continuous_fst.comp h₂).comp h₁).prodMk
      (((continuous_snd.comp h₂).comp h₁).subtype_mk _)

/-- The solid torus `tube` is injective. -/
theorem tube_injective : Function.Injective tube := by
  rintro ⟨i, z, r, u⟩ ⟨i', z', r', u'⟩ h
  obtain ⟨hXY, hT⟩ := Prod.ext_iff.mp h
  obtain ⟨hX, hY⟩ := Prod.ext_iff.mp hXY
  have hT' := congrArg Subtype.val hT
  simp only [tube, ContinuousMap.coe_mk] at hX hY hT'
  obtain ⟨hp, hq', hw, hu⟩ := band_injective (supN_sq z) (supN_sq z') (abs_wOf_le r)
    (abs_wOf_le r') (abs_track_le u) (abs_track_le u') hX hY hT'
  have hz : z = z' := sq_injective (Prod.ext hp hq')
  have hr : r = r' := Subtype.ext (by unfold wOf at hw; linarith)
  have hu' : u = u' := Subtype.ext hu
  rw [Subsingleton.elim i i', hz, hr, hu']

/-- The solid torus `tube` is an embedding (a closed map from a compact space). -/
theorem isEmbedding_tube : IsEmbedding tube :=
  (tube.continuous.isClosedEmbedding tube_injective).isEmbedding

/-- The band of the knot: the slice `u = 0` of `tube`. -/
def band : C(Fin 1 × Circle × unitInterval, (ℝ × ℝ) × TrackInterval) :=
  ⟨fun x => tube (x.1, x.2.1, x.2.2, zeroT), by fun_prop⟩

/-- The band in coordinates. -/
theorem band_apply (x : Fin 1 × Circle × unitInterval) :
    band x = ((bandX (sq x.2.1).1 (sq x.2.1).2 (wOf x.2.2),
      bandY (sq x.2.1).1 (sq x.2.1).2 (wOf x.2.2)),
      ⟨bandT (sq x.2.1).1 (sq x.2.1).2 + 0 / 8, tube_mem _ _ _ (abs_track_le zeroT)⟩) :=
  rfl

/-- The band is an embedding. -/
theorem isEmbedding_band : IsEmbedding band :=
  (band.continuous.isClosedEmbedding fun x y h => by
    have := tube_injective h
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.1 (Prod.ext this.2.1 this.2.2.1)).isEmbedding

/-- The band stays off the boundary `F × {±1}` of the thickened plane (`bF := ∅`): its heights lie
in `[−1/4, 1/4]`. This is the field `notMem` of the one-crossing knot. -/
theorem band_notMem (x : Fin 1 × Circle × unitInterval) :
    band x ∉ thickenedBoundary (ℝ × ℝ) (∅ : Set (ℝ × ℝ)) := by
  rw [band_apply]
  have h := abs_le.mp (abs_bandT_le (sq x.2.1).1 (sq x.2.1).2)
  simp only [thickenedBoundary, mem_ofPred_eq, mem_empty_iff_false, false_or, not_or]
  constructor <;> intro e <;> linarith [h.1, h.2]

/-- The band is the slice `u = 0` of the embedded solid torus `tube`. This is the field `tame` of
the one-crossing knot. -/
theorem band_tame : ∃ T : C(Fin 1 × Circle × unitInterval × TrackInterval,
    (ℝ × ℝ) × TrackInterval), IsEmbedding T ∧
    ∀ x (u : TrackInterval), (u : ℝ) = 0 → T (x.1, x.2.1, x.2.2, u) = band x :=
  ⟨tube, isEmbedding_tube, fun x u hu => by
    obtain rfl : u = zeroT := Subtype.ext hu
    rfl⟩

/-- The ball chart `q ↦ ((q₁, q₂), q₃/2)` of the slab: the standard ball at half height (the
height is clamped to `[−1,1]`, which does nothing on the ball). -/
def halfBall : C(StandardBall, (ℝ × ℝ) × TrackInterval) where
  toFun q := (((q.1 : ℝ), (q.2.1 : ℝ)), projIcc (-1) 1 (by norm_num) ((q.2.2 : ℝ) / 2))
  continuous_toFun :=
    (by fun_prop : Continuous fun q : StandardBall => ((q.1 : ℝ), (q.2.1 : ℝ))).prodMk
      ((continuous_projIcc (a := (-1 : ℝ)) (b := 1) (h := by norm_num)).comp
        (by fun_prop : Continuous fun q : StandardBall => (q.2.2 : ℝ) / 2))

/-- The chart `halfBall` in coordinates. -/
theorem halfBall_apply (c : StandardBall) :
    halfBall c = (((c.1 : ℝ), (c.2.1 : ℝ)), projIcc (-1) 1 (by norm_num) ((c.2.2 : ℝ) / 2)) :=
  rfl

/-- Half of a height of the standard ball is a height of the slab. -/
theorem half_mem (c : StandardBall) : (c.2.2 : ℝ) / 2 ∈ TrackInterval := by
  have := c.2.2.2
  constructor <;> linarith [this.1, this.2]

/-- The height of `halfBall c` is half the height of `c`: the clamp does nothing. -/
theorem halfBall_snd (c : StandardBall) : ((halfBall c).2 : ℝ) = (c.2.2 : ℝ) / 2 := by
  rw [halfBall_apply]
  simp only
  rw [projIcc_of_mem _ (half_mem c)]

/-- The chart `halfBall` is an embedding. -/
theorem isEmbedding_halfBall : IsEmbedding halfBall :=
  (halfBall.continuous.isClosedEmbedding fun c c' h => by
    have h₃ := congrArg (fun x : (ℝ × ℝ) × TrackInterval => (x.2 : ℝ)) h
    simp only [halfBall_snd] at h₃
    have h₁ := congrArg (fun x : (ℝ × ℝ) × TrackInterval => x.1.1) h
    have h₂ := congrArg (fun x : (ℝ × ℝ) × TrackInterval => x.1.2) h
    simp only [halfBall_apply] at h₁ h₂
    exact Prod.ext (Subtype.ext h₁) (Prod.ext (Subtype.ext h₂) (Subtype.ext (by linarith))))
    |>.isEmbedding

/-- The chart `halfBall` misses the boundary `ℝ² × {±1}` of the slab. -/
theorem disjoint_halfBall :
    Disjoint (range halfBall) (thickenedBoundary (ℝ × ℝ) (∅ : Set (ℝ × ℝ))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨c, rfl⟩ hb
  have hs := halfBall_snd c
  have := c.2.2.2
  simp only [thickenedBoundary, mem_ofPred_eq, mem_empty_iff_false, false_or] at hb
  rcases hb with hb | hb <;> rw [hb] at hs <;> linarith [this.1, this.2]

/-- The crossing: the chart `halfBall` meets the knot exactly in the standard crossing. -/
theorem preimage_band :
    halfBall ⁻¹' range band = crossingRibbon := by
  ext c
  have hx := c.1.2
  have hcx : |(c.1 : ℝ)| ≤ 1 := abs_le.mpr hx
  constructor
  · rintro ⟨⟨i, z, r⟩, hz⟩
    change band (i, z, r) = halfBall c at hz
    have hT := congrArg (fun x : (ℝ × ℝ) × TrackInterval => (x.2 : ℝ)) hz
    have hXY := congrArg Prod.fst hz
    simp only [halfBall_snd] at hT
    rw [band_apply, halfBall_apply] at hXY
    rw [band_apply] at hT
    simp only [Prod.mk.injEq] at hXY
    obtain ⟨hX, hY⟩ := hXY
    simp only [zero_div, add_zero] at hT
    rcases hsq : sq z with ⟨p, q⟩
    have hw := abs_wOf_le r
    have hS := supN_sq z
    rw [hsq] at hX hY hT hS
    simp only at hX hY hT
    have hpq : |p| ≤ 1 ∧ (q = 1 ∨ q = -1) := by
      rcases square_cases hS with ⟨hp, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩
      · exact ⟨hp.le, hq'⟩
      · exact ⟨by norm_num, corner_of_side (Or.inl rfl) hq' hw (hX ▸ hcx)⟩
      · exact ⟨by norm_num, corner_of_side (Or.inr rfl) hq' hw (hX ▸ hcx)⟩
    obtain ⟨x₁, y₁, t₁⟩ := strand_data (w := wOf r) hpq.1 hpq.2
    rw [x₁] at hX
    rw [y₁] at hY
    rw [t₁] at hT
    subst hX
    obtain ⟨hw₁, hw₂⟩ := abs_le.mp hw
    rcases hpq.2 with rfl | rfl
    · left
      refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩
    · right
      refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩
  · intro hc
    have hS : ∀ s : ℝ, (s = 1 ∨ s = -1) → supN ((c.1 : ℝ), s) = 1 := fun s hs => by
      unfold supN
      rcases hs with rfl | rfl <;> simp [max_eq_right hcx]
    rcases hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · obtain ⟨z, hz⟩ := sq_surjective (hS 1 (Or.inl rfl))
      obtain ⟨h₃, h₄⟩ := abs_le.mp h₁
      let r : unitInterval := ⟨4 * ((c.2.1 : ℝ) - c.1 / 2) + 1 / 2,
        by linarith, by linarith⟩
      refine ⟨((0 : Fin 1), z, r), ?_⟩
      obtain ⟨x₁, y₁, t₁⟩ := strand_data (w := wOf r) hcx (Or.inl rfl)
      rw [band_apply]
      simp only [hz]
      refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_)
      · exact x₁
      · rw [y₁]; show _ = (c.2.1 : ℝ); simp only [wOf, r]; ring
      · rw [halfBall_snd]; simp only; rw [t₁, h₂]; ring
    · obtain ⟨z, hz⟩ := sq_surjective (hS (-1) (Or.inr rfl))
      obtain ⟨h₃, h₄⟩ := abs_le.mp h₁
      let r : unitInterval := ⟨-4 * ((c.2.1 : ℝ) + c.1 / 2) + 1 / 2,
        by linarith, by linarith⟩
      refine ⟨((0 : Fin 1), z, r), ?_⟩
      obtain ⟨x₁, y₁, t₁⟩ := strand_data (w := wOf r) hcx (Or.inr rfl)
      rw [band_apply]
      simp only [hz]
      refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_)
      · exact x₁
      · rw [y₁]; show _ = (c.2.1 : ℝ); simp only [wOf, r]; ring
      · rw [halfBall_snd]; simp only; rw [t₁, h₂]; ring

end SkeinAlgebraSanity.OneCrossing
