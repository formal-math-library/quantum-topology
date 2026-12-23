/-
The turn-backs of the two-strand twist lemma: pieces, zones, and the legs as strips.
-/
import Canon.Lemmas.Skein.TwoStrand.PairStrips
import Canon.Lemmas.Skein.SmoothAbsSlope
import Canon.Lemmas.Skein.StripTube

/-!
# The turn-backs, piece by piece and zone by zone

The turn-backs `Skein.TwoStrand.turnBacks h w μ δ` of the two-strand twist lemma are made of two
pieces which overlap along `|p 0| = 24 μ`: the caps of the orbit picture
(`Skein.TwoStrand.capPair`) enlarged by the factor `8 μ`, over `8 μ ≤ |p 0| ≤ 24 μ`, and the
pairs of legs `||p 1| - pinch h μ (p 0)| ≤ taper w μ (p 0)` over `24 μ ≤ |p 0| ≤ δ`.

This file also describes them by one function: `Skein.TwoStrand.legCentre h μ`, the distance of
the centre lines of the legs from the axis, which is `|y| - 8 μ` for `3 μ / 2 ≤ |y| ≤ 29 μ / 2`,
then is rounded into `8 μ`, and from `|y| = 32 μ` to `|y| = 33 μ` moves out to `h`.  With the
half-width `Skein.TwoStrand.taper w μ` the turn-backs are given by the one inequality
`|μ smoothAbs (p 1 / μ) - legCentre h μ (p 0)| ≤ taper w μ (p 0)`; at the tips this is the
rounded corner, and from `|p 0| = 21 μ / 2` on the rounding has no effect.

## Main definitions and results

* `Skein.TwoStrand.mem_smul_capPair_iff`, `Skein.TwoStrand.turnBacks_eq_union`: the turn-backs
  are the union of the enlarged caps and the legs.
* `Skein.TwoStrand.pinch_le_pinch`, `Skein.TwoStrand.profile_le_profile`: the functions which
  draw the centre lines of the turn-backs do not decrease with `|y|`;
  `Skein.TwoStrand.taper_of_eq`: for `μ = 2 w` the half-width is constant.
* `Skein.TwoStrand.legCentre`, with its values, its smoothness, `legCentre_le_legCentre`,
  `deriv_legCentre_of_le`, `deriv_legCentre_nonneg`.
* `Skein.TwoStrand.mem_turnBacks_iff_gauge`, `Skein.TwoStrand.mem_turnBacks_iff_of_eq`: the
  turn-backs by one inequality.
* `Skein.TwoStrand.abs_abs_sub_le_iff_cx`: a pair of legs in the complex coordinate of the plane.
-/

open Set

open scoped ContDiff

noncomputable section

namespace Skein.TwoStrand

/-! ### The two pieces -/

/-- The caps of the orbit picture enlarged by the factor `8 μ`, in coordinates. -/
theorem mem_smul_capPair_iff {μ : ℝ} (hμ : 0 < μ) {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ ((8 * μ) • ·) '' capPair ↔ p 2 = 0 ∧ 8 * μ ≤ |p 0| ∧ |p 0| ≤ 24 * μ ∧
      |profile (p 0 / (8 * μ)) - corner (1 / 8) (p 1 / (8 * μ))| ≤ 1 / 16 := by
  have h8 : (0 : ℝ) < 8 * μ := by positivity
  have hu : ∀ q : EuclideanSpace ℝ (Fin 3), |((8 * μ) • q) 0| = 8 * μ * |q 0| := fun q => by
    show |8 * μ * q 0| = _
    rw [abs_mul, abs_of_pos h8]
  have hd : ∀ (q : EuclideanSpace ℝ (Fin 3)) (i : Fin 3), ((8 * μ) • q) i / (8 * μ) = q i :=
    fun q i => by
      show 8 * μ * q i / (8 * μ) = q i
      field_simp
  constructor
  · rintro ⟨q, ⟨h2, h1, h3, hq⟩, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · show 8 * μ * q 2 = 0
      rw [h2, mul_zero]
    · rw [hu]
      nlinarith
    · rw [hu]
      nlinarith
    · rwa [hd, hd]
  · rintro ⟨h2, h1, h3, hq⟩
    refine ⟨(8 * μ)⁻¹ • p, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · show (8 * μ)⁻¹ * p 2 = 0
      rw [h2, mul_zero]
    · show 1 ≤ |(8 * μ)⁻¹ * p 0|
      rw [abs_mul, abs_of_pos (inv_pos.2 h8), inv_mul_eq_div, le_div_iff₀ h8]
      linarith
    · show |(8 * μ)⁻¹ * p 0| ≤ 3
      rw [abs_mul, abs_of_pos (inv_pos.2 h8), inv_mul_eq_div, div_le_iff₀ h8]
      linarith
    · show |profile ((8 * μ)⁻¹ * p 0) - corner (1 / 8) ((8 * μ)⁻¹ * p 1)| ≤ 1 / 16
      rwa [inv_mul_eq_div, inv_mul_eq_div]
    · show (8 * μ) • (8 * μ)⁻¹ • p = p
      rw [smul_inv_smul₀ h8.ne']

/-- **The turn-backs, piece by piece**: they are the caps of the orbit picture enlarged by the
factor `8 μ`, over `8 μ ≤ |p 0| ≤ 24 μ`, together with the pairs of legs about
`|p 1| = pinch h μ (p 0)` of half-width `taper w μ (p 0)`, over `24 μ ≤ |p 0| ≤ δ`. -/
theorem turnBacks_eq_union {h w μ δ : ℝ} (hμ : 0 < μ) (hδ : 24 * μ ≤ δ) :
    turnBacks h w μ δ = ((8 * μ) • ·) '' capPair ∪
      {p | 24 * μ ≤ |p 0| ∧ |p 0| ≤ δ ∧ p 2 = 0 ∧
        |(|p 1|) - pinch h μ (p 0)| ≤ taper w μ (p 0)} := by
  ext p
  rw [mem_union, mem_smul_capPair_iff hμ, mem_turnBacks]
  constructor
  · rintro ⟨h2, h8, h0, ⟨h24, h1⟩ | ⟨h24, h1⟩⟩
    · exact Or.inl ⟨h2, h8, h24, h1⟩
    · exact Or.inr ⟨h24, h0, h2, h1⟩
  · rintro (⟨h2, h8, h24, h1⟩ | ⟨h24, h0, h2, h1⟩)
    · exact ⟨h2, h8, h24.trans hδ, Or.inl ⟨h24, h1⟩⟩
    · exact ⟨h2, by linarith, h0, Or.inr ⟨h24, h1⟩⟩

/-! ### Monotonicity of the drawing functions -/

/-- The legs move away from the axis: `pinch h μ` does not decrease with `|y|`. -/
theorem pinch_le_pinch {h μ y₁ y₂ : ℝ} (hμh : 8 * μ ≤ h) (hy : |y₁| ≤ |y₂|) :
    pinch h μ y₁ ≤ pinch h μ y₂ := by
  have h1 : y₁ ^ 2 ≤ y₂ ^ 2 := sq_le_sq.2 hy
  have h2 : Real.smoothTransition ((y₁ ^ 2 / μ ^ 2 - 1024) / 65) ≤
      Real.smoothTransition ((y₂ ^ 2 / μ ^ 2 - 1024) / 65) :=
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right
      (sub_le_sub_right (div_le_div_of_nonneg_right h1 (sq_nonneg μ)) _) (by norm_num))
  unfold pinch
  nlinarith

/-- With `μ = 2 w` the legs have the half-width `w` of the straight bands all along. -/
theorem taper_of_eq {w μ : ℝ} (h : μ = 2 * w) (y : ℝ) : taper w μ y = w := by
  unfold taper
  rw [h]
  ring

/-- The half-width of the legs is positive. -/
theorem taper_pos {w μ : ℝ} (hμ : 0 < μ) (hμw : μ ≤ 2 * w) (y : ℝ) : 0 < taper w μ y := by
  linarith [le_taper hμw y]

/-- The rounded corner is `1`-Lipschitz. -/
theorem abs_corner_sub_le {l : ℝ} (hl : 0 < l) (a b : ℝ) : |corner l a - corner l b| ≤ |a - b| := by
  have h := abs_smoothAbs_sub_le (a / l) (b / l)
  rw [← sub_div, abs_div, abs_of_pos hl, le_div_iff₀ hl] at h
  unfold corner
  rw [← mul_sub, abs_mul, abs_of_pos hl]
  linarith

/-- The rounded positive part has slope at most `1`. -/
theorem pos_sub_pos_le {a b : ℝ} (hab : a ≤ b) : pos b - pos a ≤ b - a := by
  have h := abs_corner_sub_le (l := 1 / 8) (by norm_num) a b
  rw [abs_of_nonpos (sub_nonpos.2 hab)] at h
  unfold pos
  linarith [(abs_le.1 h).1]

/-- The profile depends on `|u|` only. -/
theorem profile_abs (u : ℝ) : profile |u| = profile u := by
  rcases abs_cases u with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]
  · rw [h, profile_neg]

/-- For `3/16 ≤ u` the profile is `u - 1` lowered by the rounded positive part of `u - 2`. -/
theorem profile_of_le {u : ℝ} (h : 3 / 16 ≤ u) : profile u = u - 1 - pos (u - 2) := by
  unfold profile
  rw [pos_of_le (x := -u - 2) (by linarith),
    corner_eq_abs (by norm_num) (by rw [abs_of_nonneg (by linarith)]; linarith),
    abs_of_nonneg (by linarith)]
  ring

/-- From `|u| = 3/16` on the profile does not decrease with `|u|`. -/
theorem profile_le_profile {u₁ u₂ : ℝ} (h1 : 3 / 16 ≤ |u₁|) (h12 : |u₁| ≤ |u₂|) :
    profile u₁ ≤ profile u₂ := by
  rw [← profile_abs u₁, ← profile_abs u₂, profile_of_le h1, profile_of_le (h1.trans h12)]
  linarith [pos_sub_pos_le (sub_le_sub_right h12 2)]

/-! ### The centre lines of the legs -/

/-- The distance from the axis of the centre lines of the legs of the turn-backs, at the height
`y`: it is `8 μ profile (y / (8 μ))` for `|y| ≤ 32 μ`, so `|y| - 8 μ` for
`3 μ / 2 ≤ |y| ≤ 29 μ / 2`, and `pinch h μ y` for `35 μ / 2 ≤ |y|`, so `h` for `33 μ ≤ |y|`. -/
def legCentre (h μ y : ℝ) : ℝ :=
  pinch h μ y - 8 * μ + 8 * μ * profile (y / (8 * μ))

/-- The distance of the centre lines of the legs from the axis is a smooth function of the
height. -/
theorem contDiff_legCentre (h μ : ℝ) : ContDiff ℝ ∞ (legCentre h μ) :=
  ((contDiff_pinch h μ).sub contDiff_const).add
    (contDiff_const.mul (contDiff_profile.comp (contDiff_id.div_const _)))

/-- The centre lines of the legs are mirror images of each other in the plane `p 0 = 0`. -/
theorem legCentre_neg (h μ y : ℝ) : legCentre h μ (-y) = legCentre h μ y := by
  unfold legCentre
  rw [pinch_neg, neg_div, profile_neg]

/-- The distance of the centre lines of the legs from the axis depends on `|y|` only. -/
theorem legCentre_abs (h μ y : ℝ) : legCentre h μ |y| = legCentre h μ y := by
  rcases abs_cases y with ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [h1]
  · rw [h1, legCentre_neg]

/-- The absolute value of a height in the scale `8 μ` of the caps of the orbit picture. -/
theorem abs_div_eight_mul {μ : ℝ} (hμ : 0 < μ) (y : ℝ) : |y / (8 * μ)| = |y| / (8 * μ) := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * μ)]

/-- Up to `|y| = 32 μ` the centre lines of the legs are those of the caps of the orbit picture,
enlarged by the factor `8 μ`. -/
theorem legCentre_of_abs_le {h μ y : ℝ} (hμ : 0 < μ) (hy : |y| ≤ 32 * μ) :
    legCentre h μ y = 8 * μ * profile (y / (8 * μ)) := by
  unfold legCentre
  rw [pinch_of_abs_le hμ hy]
  ring

/-- For `3 μ / 2 ≤ |y| ≤ 29 μ / 2` the centre lines of the legs are the diagonals
`|p 1| = |p 0| - 8 μ`. -/
theorem legCentre_eq_abs_sub {h μ y : ℝ} (hμ : 0 < μ) (h1 : 3 / 2 * μ ≤ |y|)
    (h2 : |y| ≤ 29 / 2 * μ) : legCentre h μ y = |y| - 8 * μ := by
  have h8 : (0 : ℝ) < 8 * μ := by positivity
  rw [legCentre_of_abs_le hμ (by linarith), profile_eq_abs, abs_div_eight_mul hμ]
  · field_simp
  · rw [abs_div_eight_mul hμ, le_div_iff₀ h8]
    linarith
  · rw [abs_div_eight_mul hμ, div_le_iff₀ h8]
    linarith

/-- From `|y| = 35 μ / 2` on the centre lines of the legs run at the distance `pinch h μ y` from
the axis. -/
theorem legCentre_of_le_abs {h μ y : ℝ} (hμ : 0 < μ) (hy : 35 / 2 * μ ≤ |y|) :
    legCentre h μ y = pinch h μ y := by
  have h8 : (0 : ℝ) < 8 * μ := by positivity
  unfold legCentre
  rw [profile_of_le_abs]
  · ring
  · rw [abs_div_eight_mul hμ, le_div_iff₀ h8]
    linarith

/-- From `|y| = 33 μ` on the centre lines of the legs are those of the straight pair. -/
theorem legCentre_eq {h μ y : ℝ} (hμ : 0 < μ) (hy : 33 * μ ≤ |y|) : legCentre h μ y = h := by
  rw [legCentre_of_le_abs hμ (by linarith), pinch_of_le_abs hμ hy]

/-- From `|y| = 3 μ / 2` on the legs move away from the axis: their distance from the axis does
not decrease with `|y|`. -/
theorem legCentre_le_legCentre {h μ y₁ y₂ : ℝ} (hμ : 0 < μ) (hμh : 8 * μ ≤ h)
    (h1 : 3 / 2 * μ ≤ |y₁|) (h12 : |y₁| ≤ |y₂|) : legCentre h μ y₁ ≤ legCentre h μ y₂ := by
  have h8 : (0 : ℝ) < 8 * μ := by positivity
  have hp := pinch_le_pinch (μ := μ) hμh h12
  have hpr : profile (y₁ / (8 * μ)) ≤ profile (y₂ / (8 * μ)) := by
    refine profile_le_profile ?_ ?_
    · rw [abs_div_eight_mul hμ, le_div_iff₀ h8]
      linarith
    · rw [abs_div_eight_mul hμ, abs_div_eight_mul hμ]
      exact div_le_div_of_nonneg_right h12 h8.le
  unfold legCentre
  nlinarith

/-- The legs stay within the distance `h` of the axis. -/
theorem legCentre_le {h μ : ℝ} (hμ : 0 < μ) (hμh : 8 * μ ≤ h) (y : ℝ) : legCentre h μ y ≤ h := by
  have h1 := (profile_mem (y / (8 * μ))).2
  have h2 := pinch_le hμh y
  unfold legCentre
  nlinarith

/-- From `|y| = 29 μ / 2` on the legs are at least `6 μ` away from the axis. -/
theorem le_legCentre {h μ y : ℝ} (hμ : 0 < μ) (hμh : 8 * μ ≤ h) (hy : 29 / 2 * μ ≤ |y|) :
    6 * μ ≤ legCentre h μ y := by
  have h8 : (0 : ℝ) < 8 * μ := by positivity
  have h1 : 3 / 4 ≤ profile (y / (8 * μ)) := by
    refine (profile_mem_of_le_abs ?_).1
    rw [abs_div_eight_mul hμ, le_div_iff₀ h8]
    linarith
  have h2 := le_pinch hμh y
  unfold legCentre
  nlinarith

/-- The rounded positive part vanishes a little beyond `-3/16`: for `x ≤ -23/128`. -/
theorem pos_of_le_neg {x : ℝ} (h : x ≤ -(23 / 128)) : pos x = 0 := by
  have hx : |x| = -x := abs_of_nonpos (by linarith)
  unfold pos corner
  rw [smoothAbs_eq_abs (by nlinarith), abs_div, hx, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  ring

/-- The centre lines of the legs start on the planes `|p 0| = 8 μ`. -/
theorem legCentre_eight_mul {μ : ℝ} (h : ℝ) (hμ : 0 < μ) : legCentre h μ (8 * μ) = 0 := by
  have h8 : |8 * μ| = 8 * μ := abs_of_pos (by positivity)
  rw [legCentre_eq_abs_sub hμ (by rw [h8]; linarith) (by rw [h8]; linarith), h8, sub_self]

/-- Between the heights `3 μ / 2` and `29 μ / 2`, the latter included, the centre lines of the
legs have slope `1`. -/
theorem deriv_legCentre_of_le {h μ y : ℝ} (hμ : 0 < μ) (h1 : 3 / 2 * μ < y)
    (h2 : y ≤ 29 / 2 * μ) : deriv (legCentre h μ) y = 1 := by
  have h8 : (0 : ℝ) < 8 * μ := by positivity
  have he : legCentre h μ =ᶠ[nhds y] fun t => t - 8 * μ := by
    filter_upwards [Ioo_mem_nhds h1 (by linarith : y < 233 / 16 * μ)] with t ht
    have e1 : t / (8 * μ) - 2 ≤ -(23 / 128) := by
      rw [sub_le_iff_le_add, div_le_iff₀ h8]
      linarith [ht.2]
    rw [legCentre_of_abs_le hμ (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.2]),
      profile_of_le (by rw [le_div_iff₀ h8]; linarith [ht.1]), pos_of_le_neg e1]
    field_simp
    ring
  rw [he.deriv_eq]
  simp

/-- Above the height `3 μ / 2` the slope of the centre lines of the legs is nonnegative. -/
theorem deriv_legCentre_nonneg {h μ y : ℝ} (hμ : 0 < μ) (hμh : 8 * μ ≤ h)
    (hy : 3 / 2 * μ < y) : 0 ≤ deriv (legCentre h μ) y := by
  have hmono : MonotoneOn (legCentre h μ) (Ioi (3 / 2 * μ)) := by
    intro a ha b hb hab
    have ha' : 3 / 2 * μ < a := ha
    have hb' : 3 / 2 * μ < b := hb
    refine legCentre_le_legCentre hμ hμh ?_ ?_
    · rw [abs_of_pos (by linarith)]
      exact ha'.le
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      exact hab
  rw [← derivWithin_of_isOpen isOpen_Ioi (show y ∈ Ioi (3 / 2 * μ) from hy)]
  exact hmono.derivWithin_nonneg

/-- From `|y| = 21 μ / 2` on the inner edges of the legs are at least `2 μ` away from the
axis. -/
theorem two_mul_le_legCentre_sub_taper {h w μ y : ℝ} (hμ : 0 < μ) (hμw : μ ≤ 2 * w)
    (hμh : 8 * μ ≤ h) (hwh : w + 2 * μ ≤ h) (hy : 21 / 2 * μ ≤ |y|) :
    2 * μ ≤ legCentre h μ y - taper w μ y := by
  rcases le_total |y| (33 * μ) with h33 | h33
  · rw [taper_of_abs_le hμ h33]
    rcases le_total |y| (29 / 2 * μ) with h29 | h29
    · rw [legCentre_eq_abs_sub hμ (by linarith) h29]
      linarith
    · linarith [le_legCentre hμ hμh h29]
  · rw [legCentre_eq hμ h33]
    linarith [taper_le hμw y]

/-! ### The turn-backs by one inequality, and zone by zone -/

/-- Where the rounded absolute value is the absolute value: `μ smoothAbs (x / μ) = |x|` for
`3 μ / 2 ≤ |x|`. -/
theorem mul_smoothAbs_div {μ x : ℝ} (hμ : 0 < μ) (hx : 3 / 2 * μ ≤ |x|) :
    μ * smoothAbs (x / μ) = |x| := by
  rw [smoothAbs_eq_abs_of_le, abs_div, abs_of_pos hμ]
  · field_simp
  · rw [abs_div, abs_of_pos hμ, le_div_iff₀ hμ]
    exact hx

/-- The rounded corner of the caps of the orbit picture, enlarged by the factor `8 μ`, is the
rounded absolute value at the scale `μ`. -/
theorem eight_mul_corner {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    8 * μ * corner (1 / 8) (x / (8 * μ)) = μ * smoothAbs (x / μ) := by
  unfold corner
  rw [show x / (8 * μ) / (1 / 8) = x / μ by field_simp]
  ring

/-- A band about the distance `c` from the axis with half-width `r`, whose inner edge is at
least `2 μ` away from the axis, is given by the rounded absolute value as well as by the
absolute value. -/
theorem abs_mul_smoothAbs_sub_le_iff {μ x c r : ℝ} (hμ : 0 < μ) (hcr : 2 * μ ≤ c - r) :
    |μ * smoothAbs (x / μ) - c| ≤ r ↔ |(|x|) - c| ≤ r := by
  constructor
  · intro h
    have h2 : 2 ≤ smoothAbs (x / μ) := by
      have := (abs_le.1 h).1
      nlinarith
    have h3 : 3 / 2 ≤ |x / μ| := by
      have e := smoothAbs_mul_self (x / μ)
      have h4 := Real.smoothTransition.le_one (2 - x / μ * (x / μ))
      have h5 : 3 ≤ |x / μ| * |x / μ| := by
        rw [abs_mul_abs_self]
        nlinarith
      have := abs_nonneg (x / μ)
      nlinarith
    rw [abs_div, abs_of_pos hμ, le_div_iff₀ hμ] at h3
    rwa [mul_smoothAbs_div hμ h3] at h
  · intro h
    have h3 : 3 / 2 * μ ≤ |x| := by linarith [(abs_le.1 h).1]
    rwa [mul_smoothAbs_div hμ h3]

/-- The inequality of the caps of the orbit picture, enlarged by the factor `8 μ`. -/
theorem abs_profile_sub_corner_le_iff {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    |profile (y / (8 * μ)) - corner (1 / 8) (x / (8 * μ))| ≤ 1 / 16 ↔
      |μ * smoothAbs (x / μ) - 8 * μ * profile (y / (8 * μ))| ≤ μ / 2 := by
  have h8 : (0 : ℝ) < 8 * μ := by positivity
  rw [← eight_mul_corner hμ, ← mul_sub, abs_mul, abs_of_pos h8, abs_sub_comm]
  constructor
  · intro h
    nlinarith
  · intro h
    rw [← mul_le_mul_iff_of_pos_left h8]
    linarith

/-- **The turn-backs by one inequality**: a point of the plane `p 2 = 0` with
`8 μ ≤ |p 0| ≤ δ` lies on the turn-backs exactly when the rounded absolute value of its distance
from the axis differs from the distance of the centre lines of the legs by at most their
half-width; at the tips this is the rounded corner, on the legs the rounding has no effect. -/
theorem mem_turnBacks_iff_gauge {h w μ δ : ℝ} (hμ : 0 < μ) (hμw : μ ≤ 2 * w)
    (hμh : 8 * μ ≤ h) (hwh : w + 2 * μ ≤ h) {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ turnBacks h w μ δ ↔ p 2 = 0 ∧ 8 * μ ≤ |p 0| ∧ |p 0| ≤ δ ∧
      |μ * smoothAbs (p 1 / μ) - legCentre h μ (p 0)| ≤ taper w μ (p 0) := by
  rw [mem_turnBacks]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  have hcap : |p 0| ≤ 24 * μ →
      (|profile (p 0 / (8 * μ)) - corner (1 / 8) (p 1 / (8 * μ))| ≤ 1 / 16 ↔
        |μ * smoothAbs (p 1 / μ) - legCentre h μ (p 0)| ≤ taper w μ (p 0)) := fun h24 => by
    rw [abs_profile_sub_corner_le_iff hμ, legCentre_of_abs_le hμ (by linarith),
      taper_of_abs_le hμ (by linarith)]
  have hleg : 24 * μ ≤ |p 0| →
      (|(|p 1|) - pinch h μ (p 0)| ≤ taper w μ (p 0) ↔
        |μ * smoothAbs (p 1 / μ) - legCentre h μ (p 0)| ≤ taper w μ (p 0)) := fun h24 => by
    rw [abs_mul_smoothAbs_sub_le_iff hμ
      (two_mul_le_legCentre_sub_taper hμ hμw hμh hwh (by linarith)),
      legCentre_of_le_abs hμ (by linarith)]
  constructor
  · rintro (⟨h24, h1⟩ | ⟨h24, h1⟩)
    · exact (hcap h24).1 h1
    · exact (hleg h24).1 h1
  · intro h1
    rcases le_total |p 0| (24 * μ) with h24 | h24
    · exact Or.inl ⟨h24, (hcap h24).2 h1⟩
    · exact Or.inr ⟨h24, (hleg h24).2 h1⟩

/-- **The turn-backs of half-width `w = μ / 2`** by one inequality: the legs have the
half-width of the straight bands all along. -/
theorem mem_turnBacks_iff_of_eq {h w μ δ : ℝ} (hμ : 0 < μ) (hw : μ = 2 * w) (hμh : 8 * μ ≤ h)
    {p : EuclideanSpace ℝ (Fin 3)} : p ∈ turnBacks h w μ δ ↔ p 2 = 0 ∧ 8 * μ ≤ |p 0| ∧
      |p 0| ≤ δ ∧ |legCentre h μ |p 0| - μ * smoothAbs (p 1 / μ)| ≤ w := by
  rw [mem_turnBacks_iff_gauge hμ hw.le hμh (by linarith), taper_of_eq hw, legCentre_abs,
    abs_sub_comm]

/-! ### A pair of legs in the cross-section coordinate -/

/-- A point of the plane `p 2 = 0` lies on one of the two legs with centres `± c` and
half-width `r < c` exactly when its cross-section coordinate lies on one of the two
segments. -/
theorem abs_abs_sub_le_iff_cx {p : EuclideanSpace ℝ (Fin 3)} {c r : ℝ} (hr : 0 < r)
    (hc : r < c) : p 2 = 0 ∧ |(|p 1|) - c| ≤ r ↔
      (∃ t : ℝ, |t| ≤ 1 ∧ StripTube.cx p = (c : ℂ) + t * (r : ℂ)) ∨
        ∃ t : ℝ, |t| ≤ 1 ∧ StripTube.cx p = -(c : ℂ) + t * (r : ℂ) := by
  have hcx : ∀ a t : ℝ, StripTube.cx p = (a : ℂ) + t * (r : ℂ) ↔ p 1 = a + t * r ∧ p 2 = 0 := by
    intro a t
    rw [Complex.ext_iff]
    simp [StripTube.cx]
  have hcx' : ∀ t : ℝ, StripTube.cx p = -(c : ℂ) + t * (r : ℂ) ↔ p 1 = -c + t * r ∧ p 2 = 0 := by
    intro t
    have := hcx (-c) t
    rwa [Complex.ofReal_neg] at this
  constructor
  · rintro ⟨h2, h1⟩
    rcases le_total 0 (p 1) with hp | hp
    · rw [abs_of_nonneg hp] at h1
      refine Or.inl ⟨(p 1 - c) / r, ?_, (hcx c _).2 ⟨?_, h2⟩⟩
      · rwa [abs_div, abs_of_pos hr, div_le_one hr]
      · field_simp
        ring
    · rw [abs_of_nonpos hp] at h1
      refine Or.inr ⟨(p 1 + c) / r, ?_, (hcx' _).2 ⟨?_, h2⟩⟩
      · rw [abs_div, abs_of_pos hr, div_le_one hr]
        rwa [show p 1 + c = -(-p 1 - c) by ring, abs_neg]
      · field_simp
        ring
  · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · obtain ⟨h1, h2⟩ := (hcx c t).1 h
      have ht' := abs_le.1 ht
      refine ⟨h2, ?_⟩
      rw [h1, abs_of_nonneg (a := c + t * r) (by nlinarith), add_sub_cancel_left, abs_mul,
        abs_of_pos hr]
      exact mul_le_of_le_one_left hr.le ht
    · obtain ⟨h1, h2⟩ := (hcx' t).1 h
      have ht' := abs_le.1 ht
      refine ⟨h2, ?_⟩
      rw [h1, abs_of_nonpos (a := -c + t * r) (by nlinarith),
        show -(-c + t * r) - c = -(t * r) by ring, abs_neg, abs_mul, abs_of_pos hr]
      exact mul_le_of_le_one_left hr.le ht

end Skein.TwoStrand
