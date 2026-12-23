/-
The strip as the closed disc without two points of its boundary.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# The strip and the closed disc without two boundary points

The bigon is the closed disc without two points of its boundary; the library models it by the
strip `[0, 1] × ℝ`.  This file gives the identification: the map
`(x, y) ↦ ((2 x - 1) / √(1 + y²), y / √(1 + y²))` is a homeomorphism from the strip onto the
closed unit disc without the points `(0, -1)` and `(0, 1)`, it sends the two boundary lines of
the strip onto the two open half circles, and as a map of the plane it has a positive Jacobian
determinant.

## Main statements

* `Skein.Bigon.exists_homeomorph_disc`: the homeomorphism and the images of the edges.
* `Skein.Bigon.jacobian_disc_pos`: the Jacobian determinant is positive.
-/

open Set

namespace Skein

namespace Bigon

/-- In the closed unit disc without the points `(0, -1)` and `(0, 1)` the second coordinate has
absolute value less than `1`. -/
theorem Disc.snd_sq_lt_one {p : ℝ × ℝ} (h : p.1 ^ 2 + p.2 ^ 2 ≤ 1) (h1 : p ≠ (0, -1)) (h2 : p ≠ (0, 1)) :
    p.2 ^ 2 < 1 := by
  by_contra hc
  have hc' : p.2 ^ 2 = 1 := le_antisymm (by nlinarith [sq_nonneg p.1]) (not_lt.1 hc)
  have hu : p.1 = 0 := by
    have : p.1 ^ 2 ≤ 0 := by linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
  have h' : (p.2 - 1) * (p.2 + 1) = 0 := by linear_combination hc'
  rcases mul_eq_zero.1 h' with h3 | h3
  · exact h2 (Prod.ext hu (by linarith))
  · exact h1 (Prod.ext hu (by linarith))

/-- **The strip is the closed disc without two points of its boundary.**  The map
`(x, y) ↦ ((2 x - 1) / √(1 + y²), y / √(1 + y²))` is a homeomorphism from the strip `[0, 1] × ℝ`
onto the closed unit disc without the points `(0, -1)` and `(0, 1)`.  A point of the strip goes
to the unit circle exactly when it lies on one of the two boundary lines; the line over `0` goes
to the half of the circle with negative first coordinate and the line over `1` to the half with
positive first coordinate. -/
theorem exists_homeomorph_disc :
    ∃ e : Icc (0 : ℝ) 1 × ℝ ≃ₜ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1 ∧ p ≠ (0, -1) ∧ p ≠ (0, 1)},
      (∀ p : Icc (0 : ℝ) 1 × ℝ, (e p : ℝ × ℝ) =
        ((2 * (p.1 : ℝ) - 1) / √(1 + p.2 ^ 2), p.2 / √(1 + p.2 ^ 2))) ∧
      (∀ p : Icc (0 : ℝ) 1 × ℝ, (e p : ℝ × ℝ).1 ^ 2 + (e p : ℝ × ℝ).2 ^ 2 = 1 ↔
        (p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1) ∧
      (∀ p : Icc (0 : ℝ) 1 × ℝ, (p.1 : ℝ) = 0 → (e p : ℝ × ℝ).1 < 0) ∧
      ∀ p : Icc (0 : ℝ) 1 × ℝ, (p.1 : ℝ) = 1 → 0 < (e p : ℝ × ℝ).1 := by
  have hs : ∀ y : ℝ, 0 < √(1 + y ^ 2) := fun y => Real.sqrt_pos.2 (by positivity)
  have hs2 : ∀ y : ℝ, √(1 + y ^ 2) ^ 2 = 1 + y ^ 2 := fun y => Real.sq_sqrt (by positivity)
  have ht : ∀ q : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1 ∧ p ≠ (0, -1) ∧ p ≠ (0, 1)},
      0 < √(1 - q.1.2 ^ 2) := fun q =>
    Real.sqrt_pos.2 (by linarith [Disc.snd_sq_lt_one q.2.1 q.2.2.1 q.2.2.2])
  have ht2 : ∀ q : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1 ∧ p ≠ (0, -1) ∧ p ≠ (0, 1)},
      √(1 - q.1.2 ^ 2) ^ 2 = 1 - q.1.2 ^ 2 := fun q =>
    Real.sq_sqrt (by linarith [Disc.snd_sq_lt_one q.2.1 q.2.2.1 q.2.2.2])
  -- the second coordinate of the image is less than `1` in absolute value
  have hlt : ∀ y : ℝ, (y / √(1 + y ^ 2)) ^ 2 < 1 := by
    intro y
    rw [div_pow, hs2, div_lt_one (by positivity)]
    linarith
  -- the inverse square roots
  have hst : ∀ y : ℝ, √(1 - (y / √(1 + y ^ 2)) ^ 2) = 1 / √(1 + y ^ 2) := by
    intro y
    have h1 : 1 - (y / √(1 + y ^ 2)) ^ 2 = (1 / √(1 + y ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, hs2]
      field_simp
      ring
    rw [h1, Real.sqrt_sq (by positivity)]
  have hts : ∀ q : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1 ∧ p ≠ (0, -1) ∧ p ≠ (0, 1)},
      √(1 + (q.1.2 / √(1 - q.1.2 ^ 2)) ^ 2) = 1 / √(1 - q.1.2 ^ 2) := by
    intro q
    have hpos := ht q
    have h1 : 1 + (q.1.2 / √(1 - q.1.2 ^ 2)) ^ 2 = (1 / √(1 - q.1.2 ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, ht2 q]
      have hne : (1 : ℝ) - q.1.2 ^ 2 ≠ 0 := by
        have := Disc.snd_sq_lt_one q.2.1 q.2.2.1 q.2.2.2
        linarith
      field_simp
      ring
    rw [h1, Real.sqrt_sq (by positivity)]
  -- the first coordinate is at most the square root in absolute value
  have hub : ∀ q : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1 ∧ p ≠ (0, -1) ∧ p ≠ (0, 1)},
      -1 ≤ q.1.1 / √(1 - q.1.2 ^ 2) ∧ q.1.1 / √(1 - q.1.2 ^ 2) ≤ 1 := by
    intro q
    have hpos := ht q
    have h1 : q.1.1 ^ 2 ≤ √(1 - q.1.2 ^ 2) ^ 2 := by
      rw [ht2 q]
      linarith [q.2.1]
    have h2 := abs_le_of_sq_le_sq' h1 hpos.le
    exact ⟨by rw [le_div_iff₀ hpos]; linarith [h2.1], by rw [div_le_one hpos]; exact h2.2⟩
  refine ⟨{
    toFun := fun p => ⟨((2 * (p.1 : ℝ) - 1) / √(1 + p.2 ^ 2), p.2 / √(1 + p.2 ^ 2)), ?_, ?_, ?_⟩
    invFun := fun q => (⟨(q.1.1 / √(1 - q.1.2 ^ 2) + 1) / 2, by linarith [(hub q).1],
      by linarith [(hub q).2]⟩, q.1.2 / √(1 - q.1.2 ^ 2))
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun p => rfl, ?_, ?_, ?_⟩
  · show ((2 * (p.1 : ℝ) - 1) / √(1 + p.2 ^ 2)) ^ 2 + (p.2 / √(1 + p.2 ^ 2)) ^ 2 ≤ 1
    rw [div_pow, div_pow, hs2, ← add_div, div_le_one (by positivity)]
    nlinarith [p.1.2.1, p.1.2.2]
  · intro h
    have h1 := congrArg Prod.snd h
    have h2 := hlt p.2
    simp only at h1
    rw [h1] at h2
    norm_num at h2
  · intro h
    have h1 := congrArg Prod.snd h
    have h2 := hlt p.2
    simp only at h1
    rw [h1] at h2
    norm_num at h2
  · intro p
    refine Prod.ext (Subtype.ext ?_) ?_
    · show ((2 * (p.1 : ℝ) - 1) / √(1 + p.2 ^ 2) / √(1 - (p.2 / √(1 + p.2 ^ 2)) ^ 2) + 1) / 2 =
        (p.1 : ℝ)
      rw [hst]
      have := (hs p.2).ne'
      field_simp
      ring
    · show p.2 / √(1 + p.2 ^ 2) / √(1 - (p.2 / √(1 + p.2 ^ 2)) ^ 2) = p.2
      rw [hst]
      have := (hs p.2).ne'
      field_simp
  · intro q
    refine Subtype.ext (Prod.ext ?_ ?_)
    · show (2 * ((q.1.1 / √(1 - q.1.2 ^ 2) + 1) / 2) - 1) /
        √(1 + (q.1.2 / √(1 - q.1.2 ^ 2)) ^ 2) = q.1.1
      rw [hts]
      have := (ht q).ne'
      field_simp
      ring
    · show q.1.2 / √(1 - q.1.2 ^ 2) / √(1 + (q.1.2 / √(1 - q.1.2 ^ 2)) ^ 2) = q.1.2
      rw [hts]
      have := (ht q).ne'
      field_simp
  · have hc : Continuous fun p : Icc (0 : ℝ) 1 × ℝ => √(1 + p.2 ^ 2) :=
      Real.continuous_sqrt.comp (by fun_prop)
    have h1 : Continuous fun p : Icc (0 : ℝ) 1 × ℝ => (2 * (p.1 : ℝ) - 1) / √(1 + p.2 ^ 2) :=
      Continuous.div (by fun_prop) hc fun p => (hs p.2).ne'
    have h2 : Continuous fun p : Icc (0 : ℝ) 1 × ℝ => p.2 / √(1 + p.2 ^ 2) :=
      Continuous.div (by fun_prop) hc fun p => (hs p.2).ne'
    exact Continuous.subtype_mk (h1.prodMk h2) _
  · have hc : Continuous fun q : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1 ∧ p ≠ (0, -1) ∧ p ≠ (0, 1)} =>
        √(1 - q.1.2 ^ 2) := Real.continuous_sqrt.comp (by fun_prop)
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
    · exact ((Continuous.div (by fun_prop) hc fun q => (ht q).ne').add continuous_const).div_const _
    · exact Continuous.div (by fun_prop) hc fun q => (ht q).ne'
  · intro p
    show ((2 * (p.1 : ℝ) - 1) / √(1 + p.2 ^ 2)) ^ 2 + (p.2 / √(1 + p.2 ^ 2)) ^ 2 = 1 ↔ _
    rw [div_pow, div_pow, hs2, ← add_div, div_eq_one_iff_eq (by positivity)]
    constructor
    · intro h
      have h' : (p.1 : ℝ) * ((p.1 : ℝ) - 1) = 0 := by linear_combination h / 4
      rcases mul_eq_zero.1 h' with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    · rintro (h | h) <;> rw [h] <;> ring
  · intro p hp
    show (2 * (p.1 : ℝ) - 1) / √(1 + p.2 ^ 2) < 0
    rw [hp]
    exact div_neg_of_neg_of_pos (by norm_num) (hs p.2)
  · intro p hp
    show 0 < (2 * (p.1 : ℝ) - 1) / √(1 + p.2 ^ 2)
    rw [hp]
    exact div_pos (by norm_num) (hs p.2)

/-- **The identification with the disc preserves the orientation of the plane.**  The map
`(x, y) ↦ ((2 x - 1) / √(1 + y²), y / √(1 + y²))` of the plane has a positive Jacobian
determinant at every point. -/
theorem jacobian_disc_pos (x y : ℝ) :
    0 < deriv (fun x' : ℝ => (2 * x' - 1) / √(1 + y ^ 2)) x *
        deriv (fun y' : ℝ => y' / √(1 + y' ^ 2)) y -
      deriv (fun y' : ℝ => (2 * x - 1) / √(1 + y' ^ 2)) y *
        deriv (fun _ : ℝ => y / √(1 + y ^ 2)) x := by
  have hs : 0 < √(1 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs2 : √(1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : deriv (fun x' : ℝ => (2 * x' - 1) / √(1 + y ^ 2)) x = 2 / √(1 + y ^ 2) := by
    have h : HasDerivAt (fun x' : ℝ => (2 * x' - 1) / √(1 + y ^ 2)) (2 / √(1 + y ^ 2)) x := by
      have h0 : HasDerivAt (fun x' : ℝ => 2 * x' - 1) 2 x := by
        simpa using HasDerivAt.sub_const (1 : ℝ) (HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id x))
      exact HasDerivAt.div_const h0 _
    exact h.deriv
  have hsq : HasDerivAt (fun y' : ℝ => √(1 + y' ^ 2)) (2 * y / (2 * √(1 + y ^ 2))) y := by
    have h0 : HasDerivAt (fun y' : ℝ => 1 + y' ^ 2) (2 * y) y := by
      simpa using HasDerivAt.const_add (1 : ℝ) (hasDerivAt_pow 2 y)
    exact HasDerivAt.sqrt h0 (by positivity)
  have h2 : deriv (fun y' : ℝ => y' / √(1 + y' ^ 2)) y =
      (1 * √(1 + y ^ 2) - y * (2 * y / (2 * √(1 + y ^ 2)))) / √(1 + y ^ 2) ^ 2 :=
    (HasDerivAt.div (hasDerivAt_id y) hsq hs.ne').deriv
  have h3 : deriv (fun _ : ℝ => y / √(1 + y ^ 2)) x = 0 := deriv_const x _
  rw [h1, h2, h3, mul_zero, sub_zero]
  refine mul_pos (div_pos two_pos hs) (div_pos ?_ (by positivity))
  have h4 : y * (2 * y / (2 * √(1 + y ^ 2))) = y ^ 2 / √(1 + y ^ 2) := by
    field_simp
  rw [h4, one_mul, sub_pos, div_lt_iff₀ hs, ← sq, hs2]
  linarith

end Bigon

end Skein
