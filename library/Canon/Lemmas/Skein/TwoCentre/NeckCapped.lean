/-
The capped strips of the neck along all rays of the two-centre coordinate.
-/
import Canon.Lemmas.Skein.TwoCentre.NeckCapRadii

/-!
# The capped strips of the neck, ray by ray

A band of the plane which is star-shaped in the two-centre coordinate `W ^ 2 - f ^ 2`, with
radii `ρ₁ < ρ₂`, and which crosses the slab `|re W| ≤ δ` about the midpoint of the centres in
the two horizontal strips `||im W| - h| ≤ w`, is cut along the slab and closed on both sides by
the turn-backs of `Skein.TwoStrand.turnBacks`.  This file shows that the new picture is again
star-shaped in the two-centre coordinate: it is the set between two smooth radii `r₁ < r₂`,
which are the radii `ρ₁`, `ρ₂` off the rays through the tips of the turn-backs.

## Main statements

* `Skein.TwoCentre.cos_neg_and_sq_mul_sin_sq_lt_of_abs_le`: the rays through the points near
  the midpoint are the rays of the window of `Skein.TwoCentre.exists_neckCapRadii`.
* `Skein.TwoCentre.exists_neckCappedRadii`: the radii of the capped picture, with the
  description of the points between them on every ray.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Skein.TwoCentre

open Skein Skein.TwoStrand

variable {f h w μ δ R : ℝ} {W : ℂ} {s : ℝ}

/-- A point of the turn-backs or of the strips lies within `h + w` of the axis. -/
theorem abs_le_of_abs_legCentre_sub_le (hμ : 0 < μ) (hμh : 8 * μ ≤ h) {x y : ℝ}
    (hg : |legCentre h μ x - μ * smoothAbs (y / μ)| ≤ w) : |y| ≤ h + w := by
  have h1 := abs_le_smoothAbs (y / μ)
  rw [abs_div, abs_of_pos hμ, div_le_iff₀ hμ] at h1
  have h2 := legCentre_le hμ hμh x
  have h3 := (abs_le.1 hg).1
  linarith

/-- Beyond `|x| = 33 μ` the turn-backs are the strips `||y| - h| ≤ w`. -/
theorem abs_legCentre_sub_le_iff (hμ : 0 < μ) (hwh : 2 * μ ≤ h - w) {x y : ℝ}
    (hx : 33 * μ ≤ |x|) :
    |legCentre h μ x - μ * smoothAbs (y / μ)| ≤ w ↔ |(|y|) - h| ≤ w := by
  rw [legCentre_eq hμ hx, abs_sub_comm, abs_mul_smoothAbs_sub_le_iff hμ hwh]

/-- **The rays through the points near the midpoint**: a ray through a point with
`|re W| ≤ 34 μ` and `|im W| ≤ 81/1600 f`, for `800 μ ≤ f`, has `cos < 0` and
`f |sin| < 8 μ`. -/
theorem cos_neg_and_sq_mul_sin_sq_lt_of_abs_le (hμ : 0 < μ) (hf : 800 * μ ≤ f) (hR : 0 < R)
    {α : ℝ} (hW : W ^ 2 = (R : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2)
    (hre : |W.re| ≤ 34 * μ) (him : |W.im| ≤ 81 / 1600 * f) :
    Real.cos α < 0 ∧ f ^ 2 * Real.sin α ^ 2 < (8 * μ) ^ 2 := by
  obtain ⟨h1, h2⟩ := re_sq_sub_im_sq_and_of_sq_eq hW
  have hf0 : 0 < f := by linarith
  have hX : W.re ^ 2 ≤ (34 * μ) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hre).1]) (abs_le.1 hre).2
  have hY : W.im ^ 2 ≤ (81 / 1600 * f) ^ 2 :=
    sq_le_sq' (by linarith [(abs_le.1 him).1]) (abs_le.1 him).2
  have hX0 := sq_nonneg W.re
  have hY0 := sq_nonneg W.im
  have hμf : (34 * μ) ^ 2 ≤ 1156 / 640000 * f ^ 2 := by nlinarith
  have hc : Real.cos α < 0 := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith [mul_nonneg hR.le hc, sq_pos_of_pos hf0]
  refine ⟨hc, ?_⟩
  -- `R² = (f² + Y² - X²)² + 4 X² Y²`
  have hcs := Real.sin_sq_add_cos_sq α
  have hR2 : R ^ 2 = (f ^ 2 + W.im ^ 2 - W.re ^ 2) ^ 2 + (2 * W.re * W.im) ^ 2 := by
    rw [h2]
    have h5 : R * Real.cos α = -(f ^ 2 + W.im ^ 2 - W.re ^ 2) := by linarith
    have h4 : R ^ 2 = (R * Real.cos α) ^ 2 + (R * Real.sin α) ^ 2 := by
      linear_combination (-R ^ 2) * hcs
    rw [h4, h5]
    ring
  have hA : 638844 / 640000 * f ^ 2 ≤ f ^ 2 + W.im ^ 2 - W.re ^ 2 := by linarith
  have hRlow : (638844 / 640000 * f ^ 2) ^ 2 ≤ R ^ 2 := by
    rw [hR2]
    have := pow_le_pow_left₀ (by positivity) hA 2
    nlinarith [sq_nonneg (2 * W.re * W.im)]
  have hXY : W.re ^ 2 * W.im ^ 2 ≤ (34 * μ) ^ 2 * (81 / 1600 * f) ^ 2 :=
    mul_le_mul hX hY hY0 (by positivity)
  have hkey : f ^ 2 * Real.sin α ^ 2 * R ^ 2 < (8 * μ) ^ 2 * R ^ 2 := by
    have e1 : f ^ 2 * Real.sin α ^ 2 * R ^ 2 = 4 * f ^ 2 * (W.re ^ 2 * W.im ^ 2) := by
      have : f ^ 2 * Real.sin α ^ 2 * R ^ 2 = f ^ 2 * (R * Real.sin α) ^ 2 := by ring
      rw [this, ← h2]
      ring
    have e2 : 4 * f ^ 2 * (W.re ^ 2 * W.im ^ 2) ≤
        4 * f ^ 2 * ((34 * μ) ^ 2 * (81 / 1600 * f) ^ 2) :=
      mul_le_mul_of_nonneg_left hXY (by positivity)
    have e3 : (8 * μ) ^ 2 * (638844 / 640000 * f ^ 2) ^ 2 ≤ (8 * μ) ^ 2 * R ^ 2 :=
      mul_le_mul_of_nonneg_left hRlow (by positivity)
    have e4 : 4 * f ^ 2 * ((34 * μ) ^ 2 * (81 / 1600 * f) ^ 2) <
        (8 * μ) ^ 2 * (638844 / 640000 * f ^ 2) ^ 2 := by
      have : 0 < μ ^ 2 * (f ^ 2 * f ^ 2) := by positivity
      nlinarith
    linarith
  exact lt_of_mul_lt_mul_right hkey (sq_nonneg R)

/-- Along a ray of the window, from the circle through the centres on, the points are further
than `√(f² - (8 μ)²)` from the real axis. -/
theorem sq_sub_sq_lt_im_sq (hf : 0 < f)
    (hW : W ^ 2 = (R : ℂ) * Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) + (f : ℂ) ^ 2)
    (hc : Real.cos (2 * Real.pi * s) < 0)
    (hs : f ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 < (8 * μ) ^ 2)
    (hRc : -(2 * f ^ 2 * Real.cos (2 * Real.pi * s)) ≤ R) : f ^ 2 - (8 * μ) ^ 2 < W.im ^ 2 := by
  have hcc : |Real.cos (2 * Real.pi * s)| ≤ 1 := Real.abs_cos_le_one _
  have h0 : 0 < -(2 * f ^ 2 * Real.cos (2 * Real.pi * s)) := by
    have : 0 < f ^ 2 := by positivity
    nlinarith
  have h1 := sqIm_le_sqIm hcc f h0 hRc
  rw [sqIm_neg_mul, ← (re_sq_eq_sqRe hW).2] at h1
  have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  nlinarith

/-- **The radii of the capped picture of the neck.**  Let `ρ₁ < ρ₂` be smooth radii of period
one of a band that is star-shaped in the two-centre coordinate, `W ^ 2 = R exp (2πis) + f ^ 2`,
which on the rays of the window `cos (2πs) < 0`, `f |sin (2πs)| < 8 μ` are the radii of the
horizontal strips `||im W| - h| ≤ w`, and let the band be these two strips over the slab
`|re W| ≤ δ`, `34 μ ≤ δ`.  Then there are smooth radii `r₁`, `r₂` of period one, equal to `ρ₁`,
`ρ₂` off the core `cos (2πs) ≤ 0`, `f |sin (2πs)| ≤ 4 μ` of the window, with `0 < r₁ < r₂`
below the radius of the vertical lines `|re W| = 8 μ` on the window, such that on every ray the
points between `r₁` and `r₂` are the points of the band beyond the slab together with the
points of the turn-backs `Skein.TwoStrand.turnBacks h w μ δ`, `μ = 2 w`, in the slab. -/
theorem exists_neckCappedRadii (hμ : 0 < μ) (hw : μ = 2 * w) (hμh : 40 * μ ≤ h)
    (hhf : 20 * h ≤ f) (hδ : 34 * μ ≤ δ) {ρ₁ ρ₂ : ℝ → ℝ} (hρ₁ : ContDiff ℝ ∞ ρ₁)
    (hρ₂ : ContDiff ℝ ∞ ρ₂) (pρ₁ : ∀ s, ρ₁ (s + 1) = ρ₁ s) (pρ₂ : ∀ s, ρ₂ (s + 1) = ρ₂ s)
    (hwin : ∀ s, Real.cos (2 * Real.pi * s) < 0 →
      f ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 < (8 * μ) ^ 2 →
      ρ₁ s = horizRadius f (h - w) (2 * Real.pi * s) ∧
        ρ₂ s = horizRadius f (h + w) (2 * Real.pi * s))
    (hbox : ∀ (s R : ℝ) (W : ℂ), 0 < R →
      W ^ 2 = (R : ℂ) * Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) + (f : ℂ) ^ 2 →
      |W.re| ≤ δ → ((ρ₁ s ≤ R ∧ R ≤ ρ₂ s) ↔ |(|W.im|) - h| ≤ w)) :
    ∃ r₁ r₂ : ℝ → ℝ, ContDiff ℝ ∞ r₁ ∧ ContDiff ℝ ∞ r₂ ∧
      (∀ s, r₁ (s + 1) = r₁ s) ∧ (∀ s, r₂ (s + 1) = r₂ s) ∧
      (∀ s, ¬(Real.cos (2 * Real.pi * s) ≤ 0 ∧
          f ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 ≤ (4 * μ) ^ 2) →
        r₁ s = ρ₁ s ∧ r₂ s = ρ₂ s) ∧
      (∀ s, Real.cos (2 * Real.pi * s) < 0 →
        f ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 < (8 * μ) ^ 2 →
        0 < r₁ s ∧ r₁ s < r₂ s ∧ r₂ s < vertRadius f (8 * μ) (2 * Real.pi * s)) ∧
      ∀ (s R : ℝ) (W : ℂ), 0 < R →
        W ^ 2 = (R : ℂ) * Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) + (f : ℂ) ^ 2 →
        ((r₁ s ≤ R ∧ R ≤ r₂ s) ↔ (ρ₁ s ≤ R ∧ R ≤ ρ₂ s ∧ δ < |W.re|) ∨
          (8 * μ ≤ |W.re| ∧ |W.re| ≤ δ ∧
            |legCentre h μ W.re - μ * smoothAbs (W.im / μ)| ≤ w)) := by
  have hw0 : 0 < w := by linarith
  have hf : 800 * μ ≤ f := by linarith
  have hf0 : 0 < f := by linarith
  have hwh : 2 * μ ≤ h - w := by linarith
  obtain ⟨r₁, r₂, hr₁, hr₂, pr₁, pr₂, hoff, hcap⟩ :=
    exists_neckCapRadii hμ hw hμh hhf hρ₁ hρ₂ pρ₁ pρ₂ fun s hc hs _ => hwin s hc hs
  refine ⟨r₁, r₂, hr₁, hr₂, pr₁, pr₂, hoff,
    fun s hc hs => ⟨(hcap s hc hs).1, (hcap s hc hs).2.1, (hcap s hc hs).2.2.1⟩, ?_⟩
  intro s R W hR hW
  -- the band along a ray of the window: the two strips
  have hstrip : Real.cos (2 * Real.pi * s) < 0 →
      f ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 < (8 * μ) ^ 2 →
      ((ρ₁ s ≤ R ∧ R ≤ ρ₂ s) ↔ |(|W.im|) - h| ≤ w) := by
    intro hc hs
    obtain ⟨e1, e2⟩ := hwin s hc hs
    have hlt : Real.cos (2 * Real.pi * s) < 1 := by linarith
    have a1 := abs_im_lt_iff_lt_horizRadius (f := f) (show 0 < h - w by linarith) hlt hR.le hW
    have a2 := abs_im_le_iff_le_horizRadius (f := f) (show 0 < h + w by linarith) hlt hR.le hW
    rw [e1, e2, abs_le]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : ¬ |W.im| < h - w := fun hlt' => absurd (a1.1 hlt') (not_lt.2 h1)
      have h4 := a2.2 h2
      exact ⟨by linarith [not_lt.1 h3], by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨not_lt.1 fun hlt' => absurd (a1.2 hlt') (by linarith), a2.1 (by linarith)⟩
  by_cases hwn : Real.cos (2 * Real.pi * s) < 0 ∧
      f ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 < (8 * μ) ^ 2
  · obtain ⟨hc, hs⟩ := hwn
    obtain ⟨-, -, hr₂v, hiff⟩ := hcap s hc hs
    have hst := hstrip hc hs
    rcases le_or_gt R (-(2 * f ^ 2 * Real.cos (2 * Real.pi * s))) with hRc | hRc
    · rw [← hiff R W hR hRc hW]
      constructor
      · rintro ⟨h8, hg⟩
        rcases le_or_gt |W.re| δ with hx | hx
        · exact Or.inr ⟨h8, hx, hg⟩
        · obtain ⟨a, b⟩ := hst.2 ((abs_legCentre_sub_le_iff hμ hwh (by linarith)).1 hg)
          exact Or.inl ⟨a, b, hx⟩
      · rintro (⟨a, b, hx⟩ | ⟨h8, -, hg⟩)
        · exact ⟨by linarith,
            (abs_legCentre_sub_le_iff hμ hwh (by linarith)).2 (hst.1 ⟨a, b⟩)⟩
        · exact ⟨h8, hg⟩
    · -- beyond the circle through the centres the ray is far from the real axis
      have hY := sq_sub_sq_lt_im_sq hf0 hW hc hs hRc.le
      have hv := vertRadius_le_neg_mul_cos (f := f) (by positivity : 0 < 8 * μ) hc hs.le
      have hYbig : ¬ |W.im| ≤ h + w := by
        intro hle
        have h1 : W.im ^ 2 ≤ (h + w) ^ 2 :=
          sq_le_sq' (by linarith [(abs_le.1 hle).1]) (abs_le.1 hle).2
        nlinarith
      constructor
      · rintro ⟨-, h2⟩
        linarith
      · rintro (⟨a, b, -⟩ | ⟨-, -, hg⟩)
        · have h1 := (abs_le.1 (hst.1 ⟨a, b⟩)).2
          exact absurd (by linarith) hYbig
        · exact absurd (abs_le_of_abs_legCentre_sub_le hμ (by linarith) hg) hYbig
  · -- off the window the radii are those of the band
    have hnc : ¬(Real.cos (2 * Real.pi * s) ≤ 0 ∧
        f ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 ≤ (4 * μ) ^ 2) := by
      rintro ⟨hc, hs⟩
      refine hwn ⟨lt_of_le_of_ne hc fun h0 => ?_, by nlinarith⟩
      have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
      rw [h0] at hcs
      nlinarith
    obtain ⟨e1, e2⟩ := hoff s hnc
    rw [e1, e2]
    -- the points of the strips on this ray are beyond `|x| = 34 μ`
    have hfar : |W.im| ≤ h + w → 34 * μ < |W.re| := by
      intro hY
      by_contra hX
      exact hwn (cos_neg_and_sq_mul_sin_sq_lt_of_abs_le hμ hf hR hW (not_lt.1 hX)
        (by linarith))
    constructor
    · rintro ⟨a, b⟩
      rcases le_or_gt |W.re| δ with hx | hx
      · have hs := (hbox s R W hR hW hx).1 ⟨a, b⟩
        have hX := hfar (by linarith [(abs_le.1 hs).2])
        exact Or.inr ⟨by linarith, hx, (abs_legCentre_sub_le_iff hμ hwh (by linarith)).2 hs⟩
      · exact Or.inl ⟨a, b, hx⟩
    · rintro (⟨a, b, -⟩ | ⟨-, hx, hg⟩)
      · exact ⟨a, b⟩
      · have hX := hfar (abs_le_of_abs_legCentre_sub_le hμ (by linarith) hg)
        exact (hbox s R W hR hW hx).2
          ((abs_legCentre_sub_le_iff hμ hwh (by linarith)).1 hg)

end Skein.TwoCentre
