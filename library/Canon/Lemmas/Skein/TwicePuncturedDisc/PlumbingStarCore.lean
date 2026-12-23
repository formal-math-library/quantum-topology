/-
A sign computation for the image of a slanted loop under the folded map, in the shear zone.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A sign computation in the shear zone

The image of a slanted loop under the folded map of the plumbing immersion is star-shaped about
the centre of a hole of the twice-punctured disc.  Where the loop crosses the shear zone, the
angular velocity of the image is, up to a positive factor, the expression of
`Skein.TwicePuncturedDisc.Plumbing.star_core_pos` in the sine `s` and the cosine `c` of the band
angle, the band coordinate `μ`, the two norms `N = √(1 + 16/9 μ²)` and `n = √(1 + 16/9 s²)`, and
the derivatives `ϑ'` of the band angle and `μ' = c ϑ' + ε'` of the band coordinate.  On the core
of the band, where `μ = s`, the expression is a polynomial in `s`; off the core it is compared
with this polynomial.

## Main results

* `Skein.TwicePuncturedDisc.Plumbing.star_core_exact`: the values on the core of the band.
* `Skein.TwicePuncturedDisc.Plumbing.star_core_perturbation`: the comparison with the core.
* `Skein.TwicePuncturedDisc.Plumbing.star_core_pos`: the angular velocity is positive.
-/

namespace Skein.TwicePuncturedDisc.Plumbing

/-- **The sign computation on the core of the band.**  For `b = 1 + 16/9 s²` and
`-17/50 ≤ s ≤ 1`, the quantity `K₀ = 10/3 b² s - 2 (2 b - 1) b` is at most `1 / 2`, it is at
least `-23 / 10` if `s ≥ 11 / 25`, and `(1 - s²) K₀ - 10/3 b s (b - 5/3 s) ≤ -2`. -/
theorem star_core_exact {s b : ℝ} (hb : b = 1 + 16 / 9 * s ^ 2) (hs0 : -17 / 50 ≤ s)
    (hs1 : s ≤ 1) :
    10 / 3 * b * b * s - 2 * (2 * b - 1) * b ≤ 1 / 2 ∧
      (11 / 25 ≤ s → -23 / 10 ≤ 10 / 3 * b * b * s - 2 * (2 * b - 1) * b) ∧
      (1 - s ^ 2) * (10 / 3 * b * b * s - 2 * (2 * b - 1) * b) -
        10 / 3 * b * s * (b - 5 / 3 * s) ≤ -2 := by
  subst hb
  have h0 : 0 ≤ s + 17 / 50 := by linarith
  have h1 : 0 ≤ 1 - s := by linarith
  refine ⟨?_, fun hs2 => ?_, ?_⟩
  · linarith [mul_nonneg (pow_nonneg h0 0) (pow_nonneg h1 5),
      mul_nonneg (pow_nonneg h0 1) (pow_nonneg h1 4),
      mul_nonneg (pow_nonneg h0 2) (pow_nonneg h1 3),
      mul_nonneg (pow_nonneg h0 3) (pow_nonneg h1 2),
      mul_nonneg (pow_nonneg h0 4) (pow_nonneg h1 1),
      mul_nonneg (pow_nonneg h0 5) (pow_nonneg h1 0)]
  · have h2 : 0 ≤ s - 11 / 25 := by linarith
    linarith [mul_nonneg (pow_nonneg h2 0) (pow_nonneg h1 5),
      mul_nonneg (pow_nonneg h2 1) (pow_nonneg h1 4),
      mul_nonneg (pow_nonneg h2 2) (pow_nonneg h1 3),
      mul_nonneg (pow_nonneg h2 3) (pow_nonneg h1 2),
      mul_nonneg (pow_nonneg h2 4) (pow_nonneg h1 1),
      mul_nonneg (pow_nonneg h2 5) (pow_nonneg h1 0)]
  · have hs2 := sq_nonneg s
    linarith [mul_nonneg hs2 (mul_nonneg (pow_nonneg h0 0) (pow_nonneg h1 5)),
      mul_nonneg hs2 (mul_nonneg (pow_nonneg h0 1) (pow_nonneg h1 4)),
      mul_nonneg hs2 (mul_nonneg (pow_nonneg h0 2) (pow_nonneg h1 3)),
      mul_nonneg hs2 (mul_nonneg (pow_nonneg h0 3) (pow_nonneg h1 2)),
      mul_nonneg hs2 (mul_nonneg (pow_nonneg h0 4) (pow_nonneg h1 1)),
      mul_nonneg hs2 (mul_nonneg (pow_nonneg h0 5) (pow_nonneg h1 0))]

/-- **The comparison with the core of the band.**  Let `|s| ≤ 1` and `1 ≤ b ≤ 25 / 9`, and let
`a`, `p` be within `3 / 1000` of `b` and `μ` within `1 / 1250` of `s`.  Then
`K = 10/3 a p s - 2 (2 a - 1) b` is within `9 / 100` of its value `K₀` at `a = p = b`, and
`(1 - s²) K - 10/3 a μ (p - 5/3 s)` exceeds its value at `a = p = b`, `μ = s` by at most
`1 / 5`. -/
theorem star_core_perturbation {s b a p μ : ℝ} (hs : |s| ≤ 1) (hb1 : 1 ≤ b) (hb2 : b ≤ 25 / 9)
    (ha : |a - b| ≤ 3 / 1000) (hp : |p - b| ≤ 3 / 1000) (hμ : |μ - s| ≤ 1 / 1250) :
    |10 / 3 * a * p * s - 2 * (2 * a - 1) * b - (10 / 3 * b * b * s - 2 * (2 * b - 1) * b)| ≤
        9 / 100 ∧
      (1 - s ^ 2) * (10 / 3 * a * p * s - 2 * (2 * a - 1) * b) -
          10 / 3 * a * μ * (p - 5 / 3 * s) ≤
        (1 - s ^ 2) * (10 / 3 * b * b * s - 2 * (2 * b - 1) * b) -
          10 / 3 * b * s * (b - 5 / 3 * s) + 1 / 5 := by
  have key : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → |x * y| ≤ X * Y := fun {x y X Y} hx hy => by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)
  obtain ⟨ξ, rfl⟩ : ∃ ξ, a = b + ξ := ⟨a - b, by ring⟩
  obtain ⟨e, rfl⟩ : ∃ e, p = b + e := ⟨p - b, by ring⟩
  obtain ⟨δ, rfl⟩ : ∃ δ, μ = s + δ := ⟨μ - s, by ring⟩
  rw [add_sub_cancel_left] at ha hp hμ
  have hb : |b| ≤ 25 / 9 := by
    rw [abs_of_nonneg (by linarith)]
    exact hb2
  have hs' := abs_le.1 hs
  -- the products of the small quantities with the bounded ones
  have h1 := abs_le.1 (key hb hp)
  have h2 := abs_le.1 (key hb ha)
  have h3 := abs_le.1 (key ha hp)
  have hW : |b * e + b * ξ + ξ * e| ≤ 167 / 10000 :=
    abs_le.2 ⟨by linarith [h1.1, h2.1, h3.1], by linarith [h1.2, h2.2, h3.2]⟩
  have h4 := abs_le.1 (key hs hW)
  have hK : |10 / 3 * (b + ξ) * (b + e) * s - 2 * (2 * (b + ξ) - 1) * b -
      (10 / 3 * b * b * s - 2 * (2 * b - 1) * b)| ≤ 9 / 100 :=
    abs_le.2 ⟨by linarith [h4.1, h2.2], by linarith [h4.2, h2.1]⟩
  refine ⟨hK, ?_⟩
  have hs2 : |1 - s ^ 2| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith [sq_nonneg s]⟩
  have hss : |s ^ 2| ≤ 1 := abs_le.2 ⟨by nlinarith [sq_nonneg s], by nlinarith⟩
  have hP : |(b + ξ) * (b + e)| ≤ 774 / 100 := by
    have hbb := abs_le.1 (key hb hb)
    have hW' := abs_le.1 hW
    exact abs_le.2 ⟨by linarith [hbb.1, hW'.1], by linarith [hbb.2, hW'.2]⟩
  have haa : |b + ξ| ≤ 279 / 100 := by
    have ha' := abs_le.1 ha
    exact abs_le.2 ⟨by linarith [ha'.1], by linarith [ha'.2]⟩
  have h5 := abs_le.1 (key hs2 hK)
  have h6 := abs_le.1 (key hP hμ)
  have h7 := abs_le.1 (key ha hss)
  have h8 := abs_le.1 (key (key haa hμ) hs)
  linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]

/-- **The angular velocity in the shear zone is positive.**  Let `s`, `c` be the sine and the
cosine of an angle with `s ≥ -17 / 50`, and `s ≥ 11 / 25` if `c ≥ 0`; let `μ` be within
`1 / 1250` of `s`, let `N = √(1 + 16/9 μ²)` and `n = √(1 + 16/9 s²)`, and let `ϑ' ≤ -1 / 8` and
`μ' = c ϑ' + ε'` with `0 ≤ ε' ≤ 2 / 25`.  Then
`c n (10/3 N³ s - 2 (2 N² - 1) n) μ' - 10/3 N² μ (N n - 5/3 s) ϑ'` is positive. -/
theorem star_core_pos {N n s c μ μ' ϑ' ε' : ℝ} (hN : N ^ 2 = 1 + 16 / 9 * μ ^ 2)
    (hn : n ^ 2 = 1 + 16 / 9 * s ^ 2) (hsc : s ^ 2 + c ^ 2 = 1) (hN0 : 0 < N) (hn0 : 0 < n)
    (hμ : |μ - s| ≤ 1 / 1250) (hs : -17 / 50 ≤ s) (hcs : 0 ≤ c → 11 / 25 ≤ s)
    (hϑ' : ϑ' ≤ -1 / 8) (hε0 : 0 ≤ ε') (hε1 : ε' ≤ 2 / 25) (hμ' : μ' = c * ϑ' + ε') :
    0 < c * n * (10 / 3 * N ^ 3 * s - 2 * (2 * N ^ 2 - 1) * n) * μ' -
      10 / 3 * N ^ 2 * μ * (N * n - 5 / 3 * s) * ϑ' := by
  have hs1 : s ≤ 1 := by linarith [sq_nonneg c, sq_nonneg (s - 1)]
  have hsabs : |s| ≤ 1 := abs_le.2 ⟨by linarith, hs1⟩
  have hc1 : c ≤ 1 := by linarith [sq_nonneg s, sq_nonneg (c - 1)]
  obtain ⟨b, hb⟩ : ∃ b, b = n ^ 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = N ^ 2 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = N * n := ⟨_, rfl⟩
  have hb' : b = 1 + 16 / 9 * s ^ 2 := hb.trans hn
  have ha' : a = 1 + 16 / 9 * μ ^ 2 := ha.trans hN
  have hb1 : 1 ≤ b := by
    rw [hb']
    linarith [sq_nonneg s]
  have hb2 : b ≤ 25 / 9 := by
    rw [hb']
    linarith [sq_nonneg c]
  have hp0 : 0 < p := by
    rw [hp]
    exact mul_pos hN0 hn0
  have hpp : p * p = a * b := by
    rw [hp, ha, hb]
    ring
  -- the squares of the two norms are close, and their product lies between them
  have hδ := abs_le.1 hμ
  have hab : |a - b| ≤ 3 / 1000 := by
    have e : a - b = 16 / 9 * ((μ - s) * (μ + s)) := by
      rw [ha', hb']
      ring
    have h2 : |μ + s| ≤ 2 + 1 / 1250 := abs_le.2 ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    have h3 := (abs_mul (μ - s) (μ + s)).le.trans
      (mul_le_mul hμ h2 (abs_nonneg _) (by norm_num))
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16 / 9)]
    linarith
  have hab' := abs_le.1 hab
  have hpb : |p - b| ≤ 3 / 1000 := by
    rw [abs_le]
    constructor
    · by_contra hcon
      rw [not_le] at hcon
      have h1 := mul_pos (show 0 < b - p - 3 / 1000 by linarith) (show 0 < p + b by linarith)
      have h2 := mul_nonneg (show (0 : ℝ) ≤ b by linarith)
        (show 0 ≤ 3 / 1000 + (a - b) by linarith)
      linarith
    · by_contra hcon
      rw [not_le] at hcon
      have h1 := mul_pos (show 0 < p - b - 3 / 1000 by linarith) (show 0 < p + b by linarith)
      have h2 := mul_nonneg (show (0 : ℝ) ≤ b by linarith)
        (show 0 ≤ 3 / 1000 - (a - b) by linarith)
      linarith
  obtain ⟨hK, hG⟩ := star_core_perturbation hsabs hb1 hb2 hab hpb hμ
  obtain ⟨hK1, hK2, hG0⟩ := star_core_exact hb' hs hs1
  have hK' := abs_le.1 hK
  -- the expression in terms of the two bounded quantities
  have hgoal : c * n * (10 / 3 * N ^ 3 * s - 2 * (2 * N ^ 2 - 1) * n) * μ' -
      10 / 3 * N ^ 2 * μ * (N * n - 5 / 3 * s) * ϑ' =
      ϑ' * ((1 - s ^ 2) * (10 / 3 * a * p * s - 2 * (2 * a - 1) * b) -
        10 / 3 * a * μ * (p - 5 / 3 * s)) +
      ε' * (c * (10 / 3 * a * p * s - 2 * (2 * a - 1) * b)) := by
    rw [hμ', ha, hp, hb]
    linear_combination (ϑ' * (10 / 3 * N ^ 2 * (N * n) * s - 2 * (2 * N ^ 2 - 1) * n ^ 2)) * hsc
  rw [hgoal]
  generalize 10 / 3 * a * p * s - 2 * (2 * a - 1) * b = K at hK' hG ⊢
  generalize (1 - s ^ 2) * K - 10 / 3 * a * μ * (p - 5 / 3 * s) = G at hG ⊢
  have hG' : G ≤ -9 / 5 := by linarith
  have hH : -12 / 5 ≤ c * K := by
    rcases le_or_gt 0 c with hc | hc
    · have h1 := hK2 (hcs hc)
      have h2 := mul_nonneg hc (show 0 ≤ K + 12 / 5 by linarith [hK'.1])
      linarith
    · have h2 := mul_nonneg (neg_nonneg.2 hc.le) (show 0 ≤ 12 / 5 - K by linarith [hK'.2])
      have hc2 : -1 ≤ c := by linarith [sq_nonneg s, sq_nonneg (c + 1)]
      linarith
  have h1 := mul_nonneg (show 0 ≤ -1 / 8 - ϑ' by linarith) (show 0 ≤ -9 / 5 - G by linarith)
  have h2 := mul_nonneg hε0 (show 0 ≤ c * K + 12 / 5 by linarith)
  linarith

end Skein.TwicePuncturedDisc.Plumbing
