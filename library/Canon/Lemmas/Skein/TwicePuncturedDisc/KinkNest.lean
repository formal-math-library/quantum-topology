/-
The small loop of the kinked curve lies inside the big loop, and the rays about the centre of the
small loop miss the holes: the facts in the coordinates of the fold.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingFold

/-!
# The two loops of the kinked curve in the coordinates of the fold

The image under the plane map of the plumbing of the curve of slope `(1, 2)` of the punctured
torus is a closed curve with one double point, the node at the origin, which cuts it into a small
loop and a big loop; both wind once about the point `X₀ = (0, 1/4)`.  The small loop follows the
figure-eight curve near the node and an arch of the fold with `μ < 2/5`; the big loop follows the
rest of the figure-eight curve and an arch with `μ ≥ 2/5`.  This file proves, in the coordinates
`(μ, ϑ)` of the fold, the facts that compare the two loops along the rays from `X₀`:

* `Skein.TwicePuncturedDisc.Plumbing.one_le_of_fold_eq_smul`: a point of the big loop on the ray
  from `X₀` through a point of the small loop is at least as far from `X₀`, because the half of
  the ellipse `μ = 2/5` above the axis is convex, contains the small loop and `X₀`, and has no
  point of the big loop in its interior;
* `Skein.TwicePuncturedDisc.Plumbing.one_lt_of_cone`: the segments from `X₀` to the points of the
  cone `9/10 |x| ≤ y`, which contains the small loop, miss the two holes;
* `Skein.TwicePuncturedDisc.Plumbing.one_lt_of_sep_right`,
  `Skein.TwicePuncturedDisc.Plumbing.one_lt_of_sep_left`: the part beyond a point of the ray from
  `X₀` through it misses a hole as soon as a line separates the point from `X₀` and the hole; the
  lemmas `sep_right_of_core`, `sep_left_of_core` and `one_lt_foldY_of_arch` give such lines for
  the points of the big loop.
-/

open Real

namespace Skein.TwicePuncturedDisc.Plumbing

/-! ### The ellipse `μ = 2/5` -/

/-- The value at a point of the fold of the quadratic form of the ellipse `μ = 2/5`. -/
theorem ellipse_fold (μ ϑ : ℝ) :
    (15 / 34 * foldX μ ϑ) ^ 2 + (45 / 68 * foldY μ ϑ) ^ 2 =
      1 + (25 * μ ^ 2 - 4) * (400 / 2601 * sin ϑ ^ 2 + (289 + 400 * μ ^ 2) / 1156 * cos ϑ ^ 2) /
        nrm (sin ϑ) ^ 2 := by
  have hN := nrm_sq μ
  have hn := nrm_sq (sin ϑ)
  have hn0 : nrm (sin ϑ) ^ 2 ≠ 0 := pow_ne_zero 2 (nrm_ne_zero (sin ϑ))
  have hc : cos ϑ ^ 2 = 1 - sin ϑ ^ 2 := by linarith [sin_sq_add_cos_sq ϑ]
  have h1 : (15 / 34 * foldX μ ϑ) ^ 2 + (45 / 68 * foldY μ ϑ) ^ 2 =
      225 / 289 * nrm μ ^ 2 * (25 / 9 * sin ϑ ^ 2 + 25 / 4 * μ ^ 2 * cos ϑ ^ 2) /
        nrm (sin ϑ) ^ 2 := by
    rw [foldX, foldY]
    field_simp
    ring
  have key : 225 / 289 * nrm μ ^ 2 * (25 / 9 * sin ϑ ^ 2 + 25 / 4 * μ ^ 2 * cos ϑ ^ 2) =
      nrm (sin ϑ) ^ 2 + (25 * μ ^ 2 - 4) *
        (400 / 2601 * sin ϑ ^ 2 + (289 + 400 * μ ^ 2) / 1156 * cos ϑ ^ 2) := by
    rw [hN, hn, hc]
    ring
  rw [h1, key, add_div, div_self hn0]

/-- The points of the fold with `|μ| < 2/5` lie inside the ellipse `μ = 2/5`. -/
theorem ellipse_fold_lt_one {μ : ℝ} (hμ : |μ| < 2 / 5) (ϑ : ℝ) :
    (15 / 34 * foldX μ ϑ) ^ 2 + (45 / 68 * foldY μ ϑ) ^ 2 < 1 := by
  have hn0 : 0 < nrm (sin ϑ) ^ 2 := pow_pos (nrm_pos _) 2
  have h1 : μ ^ 2 < (2 / 5) ^ 2 := sq_lt_sq' (abs_lt.1 hμ).1 (abs_lt.1 hμ).2
  have h2 : 0 < 400 / 2601 * sin ϑ ^ 2 + (289 + 400 * μ ^ 2) / 1156 * cos ϑ ^ 2 := by
    have := sin_sq_add_cos_sq ϑ
    nlinarith [sq_nonneg (sin ϑ), sq_nonneg (cos ϑ), sq_nonneg μ,
      mul_nonneg (sq_nonneg μ) (sq_nonneg (cos ϑ))]
  rw [ellipse_fold, add_lt_iff_neg_left]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) h2) hn0

/-- The points of the fold with `|μ| ≥ 2/5` do not lie inside the ellipse `μ = 2/5`. -/
theorem one_le_ellipse_fold {μ : ℝ} (hμ : 2 / 5 ≤ |μ|) (ϑ : ℝ) :
    1 ≤ (15 / 34 * foldX μ ϑ) ^ 2 + (45 / 68 * foldY μ ϑ) ^ 2 := by
  have hn0 : 0 < nrm (sin ϑ) ^ 2 := pow_pos (nrm_pos _) 2
  have h1 : (2 / 5) ^ 2 ≤ μ ^ 2 := by
    rw [← sq_abs μ]
    exact pow_le_pow_left₀ (by norm_num) hμ 2
  have h2 : 0 ≤ 400 / 2601 * sin ϑ ^ 2 + (289 + 400 * μ ^ 2) / 1156 * cos ϑ ^ 2 := by positivity
  rw [ellipse_fold, le_add_iff_nonneg_right]
  exact div_nonneg (mul_nonneg (by linarith) h2) hn0.le

/-- **The small loop lies inside the big loop.**  Let `P` be a point of the fold with `|μ| < 2/5`
and non-negative second coordinate, and `Q` a point of the fold with `|μ'| ≥ 2/5` or non-positive
second coordinate.  If `Q - X₀ = ρ (P - X₀)` with `ρ > 0`, where `X₀ = (0, 1/4)`, then `ρ ≥ 1`,
and `ρ = 1` only if the second coordinate of `P` vanishes. -/
theorem one_le_of_fold_eq_smul {μ ϑ μ' ϑ' ρ : ℝ} (hμ : |μ| < 2 / 5) (hy : 0 ≤ foldY μ ϑ)
    (hQ : 2 / 5 ≤ |μ'| ∨ foldY μ' ϑ' ≤ 0) (hρ : 0 < ρ) (hX : foldX μ' ϑ' = ρ * foldX μ ϑ)
    (hY : foldY μ' ϑ' - 1 / 4 = ρ * (foldY μ ϑ - 1 / 4)) :
    1 ≤ ρ ∧ (ρ = 1 → foldY μ ϑ = 0) := by
  have hΦ := ellipse_fold_lt_one hμ ϑ
  have hY' : foldY μ' ϑ' = (1 - ρ) * (1 / 4) + ρ * foldY μ ϑ := by linarith
  constructor
  · by_contra hcon
    rw [not_le] at hcon
    rcases hQ with hQ | hQ
    · have hΦ' := one_le_ellipse_fold hQ ϑ'
      rw [hX, hY'] at hΦ'
      set x := foldX μ ϑ
      set y := foldY μ ϑ
      have h1 : (15 / 34 * (ρ * x)) ^ 2 ≤ ρ * (15 / 34 * x) ^ 2 := by
        have : (15 / 34 * (ρ * x)) ^ 2 = ρ ^ 2 * (15 / 34 * x) ^ 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have h2 : (45 / 68 * ((1 - ρ) * (1 / 4) + ρ * y)) ^ 2 ≤
          (1 - ρ) * (45 / 68 * (1 / 4)) ^ 2 + ρ * (45 / 68 * y) ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hcon.le) hρ.le)
          (sq_nonneg (45 / 68 * (1 / 4) - 45 / 68 * y))]
      nlinarith
    · rw [hY'] at hQ
      nlinarith
  · intro h1
    rw [h1] at hX hY'
    rcases hQ with hQ | hQ
    · have hΦ' := one_le_ellipse_fold hQ ϑ'
      rw [hX, hY'] at hΦ'
      simp only [one_mul, sub_self, zero_mul, zero_add] at hΦ'
      linarith
    · rw [hY'] at hQ
      simp only [one_mul, sub_self, zero_mul, zero_add] at hQ
      linarith

/-! ### The holes -/

/-- The segment from `X₀ = (0, 1/4)` to a point `(x, y)` of the cone `9/10 |x| ≤ y` stays at
distance greater than `1` from the centres `(2, 0)` and `(-2, 0)` of the holes. -/
theorem one_lt_of_cone {x y l : ℝ} (h : 9 / 10 * |x| ≤ y) (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    1 < (l * x - 2) ^ 2 + (1 / 4 + l * (y - 1 / 4)) ^ 2 ∧
      1 < (l * x + 2) ^ 2 + (1 / 4 + l * (y - 1 / 4)) ^ 2 := by
  have hx := abs_nonneg x
  have hX : 9 / 10 * |l * x| ≤ 1 / 4 + l * (y - 1 / 4) := by
    rw [abs_mul, abs_of_nonneg h0]
    nlinarith
  have hX' := abs_nonneg (l * x)
  have hsq : 81 / 100 * (l * x) ^ 2 ≤ (1 / 4 + l * (y - 1 / 4)) ^ 2 := by
    rw [← sq_abs (l * x)]
    nlinarith
  constructor
  · nlinarith [sq_nonneg (181 / 100 * (l * x) - 2)]
  · nlinarith [sq_nonneg (181 / 100 * (l * x) + 2)]

/-- If the point `(x, y)` is separated from `X₀ = (0, 1/4)` and the disc of radius `1` about
`(2, 0)` by one of the lines `x = 0`, `3x + 4y = 1` (the tangent to the disc through `X₀`),
`y = -1`, `y = 1`, `x = 3`, then the points beyond it on the ray from `X₀` stay at distance
greater than `1` from `(2, 0)`. -/
theorem one_lt_of_sep_right {x y l : ℝ} (hl : 1 ≤ l)
    (h : x < 0 ∨ 3 * x + 4 * y < 1 ∨ y < -1 ∨ 1 < y ∨ 3 < x) :
    1 < (l * x - 2) ^ 2 + (1 / 4 + l * (y - 1 / 4)) ^ 2 := by
  rcases h with h | h | h | h | h
  · have h2 : l * x < 0 := by nlinarith
    nlinarith [sq_nonneg (1 / 4 + l * (y - 1 / 4))]
  · have h2 : 3 * (l * x - 2) + 4 * (1 / 4 + l * (y - 1 / 4)) < -5 := by nlinarith
    nlinarith [sq_nonneg (4 * (l * x - 2) - 3 * (1 / 4 + l * (y - 1 / 4)))]
  · have h2 : 1 / 4 + l * (y - 1 / 4) < -1 := by nlinarith
    nlinarith [sq_nonneg (l * x - 2)]
  · have h2 : 1 < 1 / 4 + l * (y - 1 / 4) := by nlinarith
    nlinarith [sq_nonneg (l * x - 2)]
  · have h2 : 3 < l * x := by nlinarith
    nlinarith [sq_nonneg (1 / 4 + l * (y - 1 / 4))]

/-- If the point `(x, y)` is separated from `X₀ = (0, 1/4)` and the disc of radius `1` about
`(-2, 0)` by one of the lines `x = 0`, `-3x + 4y = 1`, `y = -1`, `y = 1`, `x = -3`, then the
points beyond it on the ray from `X₀` stay at distance greater than `1` from `(-2, 0)`. -/
theorem one_lt_of_sep_left {x y l : ℝ} (hl : 1 ≤ l)
    (h : 0 < x ∨ -(3 * x) + 4 * y < 1 ∨ y < -1 ∨ 1 < y ∨ x < -3) :
    1 < (l * x + 2) ^ 2 + (1 / 4 + l * (y - 1 / 4)) ^ 2 := by
  have := one_lt_of_sep_right (x := -x) (y := y) hl (by
    rcases h with h | h | h | h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith)))))
  have e : (l * x + 2) ^ 2 = (l * -x - 2) ^ 2 := by ring
  rw [e]
  exact this

/-- A point `(10/3 s, 10/3 s c)` of the figure-eight curve which lies below the axis or has
`|s| ≥ 2/5` is separated from `X₀` and the disc of radius `1` about `(2, 0)` by one of the five
lines. -/
theorem sep_right_of_core {s c : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (h : s * c ≤ 0 ∨ 2 / 5 ≤ |s|) :
    10 / 3 * s < 0 ∨ 3 * (10 / 3 * s) + 4 * (10 / 3 * s * c) < 1 ∨ 10 / 3 * s * c < -1 ∨
      1 < 10 / 3 * s * c ∨ 3 < 10 / 3 * s := by
  rcases lt_trichotomy s 0 with hs | hs | hs
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by rw [hs]; norm_num))
  · right
    have hsq : (s * c) ^ 2 = c ^ 2 * (1 - c ^ 2) := by
      have : s ^ 2 = 1 - c ^ 2 := by linarith
      rw [mul_pow, this]; ring
    rcases le_or_gt c (-(3 / 4)) with hc1 | hc1
    · -- the tangent line
      left
      nlinarith
    · rcases le_or_gt c (-(2 / 5)) with hc2 | hc2
      · -- below the hole
        right; left
        have h3 : (3 / 10) ^ 2 < (s * c) ^ 2 := by
          rw [hsq]
          nlinarith [mul_pos (by nlinarith : 0 < c ^ 2 - 1 / 10)
            (by nlinarith : 0 < 9 / 10 - c ^ 2)]
        have h4 : s * c < 0 := mul_neg_of_pos_of_neg hs (by linarith)
        have h5 : s * c < -(3 / 10) := by
          by_contra hcon
          rw [not_lt] at hcon
          nlinarith
        linarith
      · rcases le_or_gt c (2 / 5) with hc3 | hc3
        · -- to the right of the hole
          right; right; right
          have h3 : (9 / 10) ^ 2 < s ^ 2 := by nlinarith
          have h4 : 9 / 10 < s := by
            by_contra hcon
            rw [not_lt] at hcon
            nlinarith
          linarith
        · -- above the hole
          right; right; left
          have hsc0 : 0 < s * c := mul_pos hs (by linarith)
          have hs2 : 2 / 5 ≤ s := by
            rcases h with h | h
            · linarith
            · rwa [abs_of_pos hs] at h
          have h3 : (3 / 10) ^ 2 < (s * c) ^ 2 := by
            have hs3 : s ^ 2 = 1 - c ^ 2 := by linarith
            rw [hsq]
            nlinarith [mul_pos (by nlinarith : 0 < c ^ 2 - 1 / 10)
              (by nlinarith : 0 < 9 / 10 - c ^ 2)]
          have h5 : 3 / 10 < s * c := by
            by_contra hcon
            rw [not_lt] at hcon
            nlinarith
          linarith

/-- A point `(10/3 s, 10/3 s c)` of the figure-eight curve which lies below the axis or has
`|s| ≥ 2/5` is separated from `X₀` and the disc of radius `1` about `(-2, 0)` by one of the five
lines. -/
theorem sep_left_of_core {s c : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (h : s * c ≤ 0 ∨ 2 / 5 ≤ |s|) :
    0 < 10 / 3 * s ∨ -(3 * (10 / 3 * s)) + 4 * (10 / 3 * s * c) < 1 ∨ 10 / 3 * s * c < -1 ∨
      1 < 10 / 3 * s * c ∨ 10 / 3 * s < -3 := by
  have h1 := sep_right_of_core (s := -s) (c := -c) (by rw [neg_sq, neg_sq]; exact hsc)
    (by rw [neg_mul_neg, abs_neg]; exact h)
  rcases h1 with h1 | h1 | h1 | h1 | h1
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))

/-! ### The arches and the core -/

/-- The points of an arch of the fold, `μ ≥ sin ϑb` and `|sin ϑ| ≤ sin ϑb` with `cos ϑ > 0`, lie
above the line `y = 1` as soon as `sin ϑb cos ϑb > 3/10`. -/
theorem one_lt_foldY_of_arch {μ ϑ sb cb : ℝ} (hb : sb ^ 2 + cb ^ 2 = 1) (hsb : 0 ≤ sb)
    (hcb : 0 ≤ cb) (hprod : 3 / 10 < sb * cb) (hμ : sb ≤ μ) (hs : |sin ϑ| ≤ sb)
    (hc : 0 < cos ϑ) : 1 < foldY μ ϑ := by
  have hn0 := nrm_pos (sin ϑ)
  have hN0 := nrm_pos μ
  have hs2 : sin ϑ ^ 2 ≤ sb ^ 2 := sq_le_sq' (abs_le.1 hs).1 (abs_le.1 hs).2
  have hμ2 : sb ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ hsb hμ 2
  -- `n ≤ N`
  have hnN : nrm (sin ϑ) ≤ nrm μ := by
    refine le_of_sq_le_sq ?_ hN0.le
    rw [nrm_sq, nrm_sq]
    linarith
  -- `cb ≤ cos ϑ`
  have hcc : cb ≤ cos ϑ := by
    refine le_of_sq_le_sq ?_ hc.le
    have := sin_sq_add_cos_sq ϑ
    linarith
  have h1 : sb * cb ≤ μ * cos ϑ := mul_le_mul hμ hcc hcb (hsb.trans hμ)
  rw [foldY, lt_div_iff₀ hn0, one_mul]
  have h2 : nrm μ * 1 < nrm μ * (10 / 3 * (μ * cos ϑ)) :=
    mul_lt_mul_of_pos_left (by linarith) hN0
  nlinarith

/-- The points of an arch of the fold, `μ ≥ sin ϑb` and `|sin ϑ| ≤ sin ϑb` with `cos ϑ > 0`, lie
in the cone `9/10 |x| ≤ y` as soon as `cos ϑb ≥ 9/10`. -/
theorem cone_of_arch {μ ϑ sb cb : ℝ} (hb : sb ^ 2 + cb ^ 2 = 1) (hsb : 0 ≤ sb)
    (hcb : 9 / 10 ≤ cb) (hμ : sb ≤ μ) (hs : |sin ϑ| ≤ sb) (hc : 0 < cos ϑ) :
    9 / 10 * |foldX μ ϑ| ≤ foldY μ ϑ := by
  have hn0 := nrm_pos (sin ϑ)
  have hN0 := nrm_pos μ
  have hs2 : sin ϑ ^ 2 ≤ sb ^ 2 := sq_le_sq' (abs_le.1 hs).1 (abs_le.1 hs).2
  have hcc : cb ≤ cos ϑ := by
    refine le_of_sq_le_sq ?_ hc.le
    have := sin_sq_add_cos_sq ϑ
    linarith
  have h1 : 9 / 10 * |sin ϑ| ≤ μ * cos ϑ := by
    have h2 : sb * cb ≤ μ * cos ϑ := mul_le_mul hμ hcc (by linarith) (hsb.trans hμ)
    have h3 : 9 / 10 * |sin ϑ| ≤ sb * cb := by
      calc 9 / 10 * |sin ϑ| ≤ 9 / 10 * sb := by linarith
        _ = sb * (9 / 10) := by ring
        _ ≤ sb * cb := mul_le_mul_of_nonneg_left hcb hsb
    linarith
  have hX : |foldX μ ϑ| = 10 / 3 * nrm μ * |sin ϑ| / nrm (sin ϑ) := by
    rw [foldX, abs_div, abs_mul, abs_mul, abs_of_pos hN0, abs_of_pos hn0,
      abs_of_pos (by norm_num : (0 : ℝ) < 10 / 3)]
  rw [hX, foldY, ← mul_div_assoc, div_le_div_iff_of_pos_right hn0]
  have h4 : nrm μ * (9 / 10 * |sin ϑ|) ≤ nrm μ * (μ * cos ϑ) :=
    mul_le_mul_of_nonneg_left h1 hN0.le
  nlinarith

/-- The points `(10/3 s, 10/3 s c)` of the figure-eight curve above the axis with `|c| ≥ 9/10`
lie in the cone `9/10 |x| ≤ y`. -/
theorem cone_of_core {s c : ℝ} (hs : 0 ≤ s * c) (hc : 9 / 10 ≤ |c|) :
    9 / 10 * |10 / 3 * s| ≤ 10 / 3 * s * c := by
  have h1 : s * c = |s| * |c| := by rw [← abs_mul, abs_of_nonneg hs]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10 / 3), mul_assoc (10 / 3 : ℝ), h1]
  nlinarith [abs_nonneg s]

end Skein.TwicePuncturedDisc.Plumbing
