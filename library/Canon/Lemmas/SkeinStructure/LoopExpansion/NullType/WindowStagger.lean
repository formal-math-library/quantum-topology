/-
Changes of height that stagger the crossings of finitely many windows.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Staggered windows

All windows are put into one band of heights, the crossings of each between two levels of its own.
A change of height is a line of small slope to which smooth steps are added, one in each of the
five gaps between six given heights, so its values at the six heights are prescribed.

## Main definitions

* `SkeinStructure.NullType.staggerMap`: a change of height with prescribed inner levels.

## Main results

* `SkeinStructure.NullType.exists_windowStagger`: the staggered changes of height.
-/

open Set
open scoped ContDiff

noncomputable section

namespace SkeinStructure.NullType

open Real (smoothTransition)

/-- A line of slope `ε` with five smooth steps: it takes the values `-2`, `-1`, `l`, `h`, `1`, `2`
at `-133/100`, `-33/25`, `-131/100`, `231/100`, `58/25`, `233/100`. -/
def staggerMap (ε l h x : ℝ) : ℝ :=
  -1 + ε * (x + 33 / 25) + (1 - ε / 100) * (smoothTransition (100 * (x + 133 / 100)) - 1) +
    (l + 1 - ε / 100) * smoothTransition (100 * (x + 33 / 25)) +
    (h - l - ε * (181 / 50)) * smoothTransition ((x + 131 / 100) / (181 / 50)) +
    (1 - h - ε / 100) * smoothTransition (100 * (x - 231 / 100)) +
    (1 - ε / 100) * smoothTransition (100 * (x - 58 / 25))

/-- The change of height is smooth. -/
theorem contDiff_staggerMap (ε l h : ℝ) : ContDiff ℝ ∞ (staggerMap ε l h) := by
  have hs : ContDiff ℝ ∞ smoothTransition := Real.smoothTransition.contDiff
  unfold staggerMap
  exact ((((((contDiff_const.add (contDiff_const.mul (contDiff_id.add contDiff_const))).add
    (contDiff_const.mul ((hs.comp (contDiff_const.mul (contDiff_id.add contDiff_const))).sub
      contDiff_const))).add
    (contDiff_const.mul (hs.comp (contDiff_const.mul (contDiff_id.add contDiff_const))))).add
    (contDiff_const.mul (hs.comp ((contDiff_id.add contDiff_const).div_const _)))).add
    (contDiff_const.mul (hs.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))).add
    (contDiff_const.mul (hs.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))))

variable {ε l h : ℝ} (h0 : 0 < ε) (h1 : ε / 100 ≤ l + 1) (h2 : ε * (181 / 50) ≤ h - l)
  (h3 : ε / 100 ≤ 1 - h) (h4 : ε / 100 ≤ 1)

include h1 h2 h3 h4 in
/-- The change of height grows at least as fast as its line. -/
theorem staggerMap_mono {x y : ℝ} (hxy : x ≤ y) :
    staggerMap ε l h x + ε * (y - x) ≤ staggerMap ε l h y := by
  have hm := Real.smoothTransition.monotone
  have e1 := mul_le_mul_of_nonneg_left
    (hm (show 100 * (x + 133 / 100) ≤ 100 * (y + 133 / 100) by linarith)) (sub_nonneg.2 h4)
  have e2 := mul_le_mul_of_nonneg_left
    (hm (show 100 * (x + 33 / 25) ≤ 100 * (y + 33 / 25) by linarith)) (sub_nonneg.2 h1)
  have e3 := mul_le_mul_of_nonneg_left
    (hm (show (x + 131 / 100) / (181 / 50) ≤ (y + 131 / 100) / (181 / 50) by
      gcongr)) (sub_nonneg.2 h2)
  have e4 := mul_le_mul_of_nonneg_left
    (hm (show 100 * (x - 231 / 100) ≤ 100 * (y - 231 / 100) by linarith)) (sub_nonneg.2 h3)
  have e5 := mul_le_mul_of_nonneg_left
    (hm (show 100 * (x - 58 / 25) ≤ 100 * (y - 58 / 25) by linarith)) (sub_nonneg.2 h4)
  simp only [staggerMap]
  linarith

include h0 h1 h2 h3 h4 in
/-- The change of height has positive derivative. -/
theorem deriv_staggerMap_pos (x : ℝ) : 0 < deriv (staggerMap ε l h) x := by
  have hd := (contDiff_staggerMap ε l h).differentiable (by simp) x
  have hmono : Monotone fun y => staggerMap ε l h y - ε * y := fun a b hab => by
    have := staggerMap_mono h1 h2 h3 h4 hab
    dsimp only
    linarith
  have hg := hd.hasDerivAt.sub ((hasDerivAt_id x).const_mul ε)
  have := hg.deriv ▸ hmono.deriv_nonneg (x := x)
  linarith

include h0 h1 h2 h3 h4 in
/-- The change of height is onto. -/
theorem surjective_staggerMap : Function.Surjective (staggerMap ε l h) := by
  intro y
  set a := staggerMap ε l h 0 with ha
  refine intermediate_value_univ (-(|y - a| / ε)) (|y - a| / ε)
    (contDiff_staggerMap ε l h).continuous ⟨?_, ?_⟩
  all_goals
    have hu : (0 : ℝ) ≤ |y - a| / ε := div_nonneg (abs_nonneg _) h0.le
    have hmul : ε * (|y - a| / ε) = |y - a| := by field_simp
  · have := staggerMap_mono h1 h2 h3 h4 (neg_nonpos.2 hu)
    linarith [neg_abs_le (y - a)]
  · have := staggerMap_mono h1 h2 h3 h4 hu
    linarith [le_abs_self (y - a)]

/-- The prescribed values. -/
theorem staggerMap_values (ε l h : ℝ) :
    staggerMap ε l h (-133 / 100) = -2 ∧ staggerMap ε l h (-33 / 25) = -1 ∧
      staggerMap ε l h (-131 / 100) = l ∧ staggerMap ε l h (231 / 100) = h ∧
      staggerMap ε l h (58 / 25) = 1 ∧ staggerMap ε l h (233 / 100) = 2 := by
  have z : ∀ u : ℝ, u ≤ 0 → smoothTransition u = 0 := fun u =>
    Real.smoothTransition.zero_of_nonpos
  have o : ∀ u : ℝ, 1 ≤ u → smoothTransition u = 1 := fun u =>
    Real.smoothTransition.one_of_one_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [staggerMap] <;>
    norm_num [z, o] <;> ring

/-- **Staggered windows.**  For `m` windows there are increasing changes of height carrying the
band `[-33/25, 58/25]` onto `[-1, 1]` and more than `[-133/100, 233/100]` beyond `± 2`, such that
the images of `[-131/100, 231/100]` follow each other inside `(-1, 1)`. -/
theorem exists_windowStagger (m : ℕ) :
    ∃ (sigma : Fin m → ℝ → ℝ) (lo hi : Fin m → ℝ),
      (∀ i, ContDiff ℝ ∞ (sigma i) ∧ (∀ x, 0 < deriv (sigma i) x) ∧
        Function.Surjective (sigma i)) ∧
      (∀ i, sigma i (-(33 / 25)) = -1 ∧ sigma i (58 / 25) = 1 ∧ sigma i (-(133 / 100)) ≤ -2 ∧
        2 ≤ sigma i (233 / 100)) ∧
      (∀ i, lo i = sigma i (-(131 / 100)) ∧ hi i = sigma i (231 / 100) ∧ -1 < lo i ∧ hi i < 1) ∧
      ∀ i j, i < j → hi i < lo j := by
  let d : ℝ := 1 / (m + 1)
  let lo : Fin m → ℝ := fun i => -1 + (2 * (i : ℝ) + 1) * d
  let hi : Fin m → ℝ := fun i => -1 + (2 * (i : ℝ) + 2) * d
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have hd : 0 < d := by positivity
  have hdm : ((m : ℝ) + 1) * d = 1 := by simp only [d]; field_simp
  have hd1 : d ≤ 1 := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hi1 : ∀ i : Fin m, (i : ℝ) + 1 ≤ m := fun i => by exact_mod_cast i.2
  have key : ∀ i : Fin m, (d / 4) / 100 ≤ lo i + 1 ∧ d / 4 * (181 / 50) ≤ hi i - lo i ∧
      (d / 4) / 100 ≤ 1 - hi i := fun i => by
    have := hi1 i
    have hn : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    refine ⟨?_, ?_, ?_⟩ <;> simp only [lo, hi] <;> nlinarith
  refine ⟨fun i => staggerMap (d / 4) (lo i) (hi i), lo, hi, fun i => ?_, fun i => ?_,
    fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨k1, k2, k3⟩ := key i
    exact ⟨contDiff_staggerMap _ _ _,
      deriv_staggerMap_pos (by positivity) k1 k2 k3 (by linarith),
      surjective_staggerMap (by positivity) k1 k2 k3 (by linarith)⟩
  · obtain ⟨e0, e1, -, -, e4, e5⟩ := staggerMap_values (d / 4) (lo i) (hi i)
    simp only [neg_div'] at *
    exact ⟨e1, e4, e0.le, e5.ge⟩
  · obtain ⟨-, -, e2, e3, -, -⟩ := staggerMap_values (d / 4) (lo i) (hi i)
    have := hi1 i
    have hn : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    refine ⟨?_, e3.symm, ?_, ?_⟩
    · simp only [neg_div'] at *
      exact e2.symm
    · simp only [lo]
      nlinarith
    · simp only [hi]
      nlinarith
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast Fin.lt_def.1 hij
    simp only [lo, hi]
    nlinarith

end SkeinStructure.NullType

end
