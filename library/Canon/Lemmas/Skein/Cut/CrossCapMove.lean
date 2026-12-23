/-
The move of the standard cap to the cap of the crossing at the boundary, as a ribbon move.
-/
import Canon.Lemmas.Skein.CapProfile
import Canon.Lemmas.Skein.Cut.CrossPictures
import Canon.Lemmas.Skein.Cut.CupNormCurve
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.Wall.RibbonTube

/-!
# The move of the standard cap to the cap of the crossing

In the coordinates `(d, s)` of the chart of the crossing of two strands at the boundary
(`Skein.twistCoord`), the standard cap `Skein.endCap` lies over the curve
`τ ↦ (-g τ, s₁ τ)` and the cap `Skein.crossCap` of the crossing over the curve
`τ ↦ (-smoothAbs (s₁ τ), s₁ τ)`, where `g τ = 2 + 16 τ²` and
`s₁ τ = g τ * capCoord τ / √(2 - capCoord τ ^ 2)`.  The two curves coincide for `τ² ≥ 1/2`,
where they run along the rays `d = -|s|`, and the straight-line homotopy between their first
coordinates is a ribbon move (`Skein.IsRibbonMove`): the second coordinate `s₁` does not depend
on the time and has positive derivative, so that the curves are regular and injective.

## Main definitions and results

* `Skein.capMoveDepth`, `Skein.capMoveSide`: the functions `g` and `s₁`.
* `Skein.capMoveCurve`: the family of curves.
* `Skein.capMoveRegion`: the region `-26 < d < -1/2`, `|h| < 3` of the move.
* `Skein.deriv_capMoveSide_pos`, `Skein.strictMono_capMoveSide`,
  `Skein.surjective_capMoveSide`: the second coordinate is an increasing bijection of the line.
* `Skein.isRibbonMove_capMove`: the family is a ribbon move.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein

/-! ### The coordinate of the cap -/

/-- The coordinate of the cap has its values in `[-1, 1]`. -/
theorem capCoord_sq_le_one (τ : ℝ) : capCoord τ ^ 2 ≤ 1 := by
  rw [capCoord_sq]
  exact capProfile_le_one _

/-! ### The two functions of the move -/

/-- The depth `g τ = 2 + 16 τ²` of the standard cap in the coordinates of the chart of the
crossing: its point of parameter `τ` has the first coordinate `d = -g τ`. -/
def capMoveDepth (τ : ℝ) : ℝ :=
  2 + 16 * τ ^ 2

/-- The second coordinate `s₁ τ = g τ * capCoord τ / √(2 - capCoord τ ^ 2)` of the standard cap
in the coordinates of the chart of the crossing.  It is an increasing bijection of the line,
equal to `± g τ` for `τ² ≥ 1/2`. -/
def capMoveSide (τ : ℝ) : ℝ :=
  capMoveDepth τ * capCoord τ / √(2 - capCoord τ ^ 2)

theorem two_le_capMoveDepth (τ : ℝ) : 2 ≤ capMoveDepth τ := by
  rw [capMoveDepth]
  nlinarith [sq_nonneg τ]

theorem contDiff_capMoveDepth : ContDiff ℝ ∞ capMoveDepth :=
  contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))

theorem one_le_two_sub_capCoord_sq (τ : ℝ) : 1 ≤ 2 - capCoord τ ^ 2 := by
  linarith [capCoord_sq_le_one τ]

theorem one_le_sqrt_two_sub_capCoord_sq (τ : ℝ) : 1 ≤ √(2 - capCoord τ ^ 2) := by
  rw [show (1 : ℝ) = √1 by simp]
  exact Real.sqrt_le_sqrt (one_le_two_sub_capCoord_sq τ)

theorem contDiff_capMoveSide : ContDiff ℝ ∞ capMoveSide :=
  (contDiff_capMoveDepth.mul contDiff_capCoord).div
    ((contDiff_const.sub (contDiff_capCoord.pow 2)).sqrt fun τ =>
      (lt_of_lt_of_le one_pos (one_le_two_sub_capCoord_sq τ)).ne')
    fun τ => (lt_of_lt_of_le one_pos (one_le_sqrt_two_sub_capCoord_sq τ)).ne'

/-- For `τ² ≥ 1/2` and `τ > 0` the second coordinate is the depth. -/
theorem capMoveSide_of_pos {τ : ℝ} (hτ : 0 < τ) (h : 1 / 2 ≤ τ ^ 2) :
    capMoveSide τ = capMoveDepth τ := by
  rw [capMoveSide, capCoord_eq_one hτ h]
  norm_num

/-- For `τ² ≥ 1/2` and `τ < 0` the second coordinate is the opposite of the depth. -/
theorem capMoveSide_of_neg {τ : ℝ} (hτ : τ < 0) (h : 1 / 2 ≤ τ ^ 2) :
    capMoveSide τ = -capMoveDepth τ := by
  rw [capMoveSide, capCoord_eq_neg_one hτ h]
  norm_num

/-- The second coordinate is at most the depth in absolute value. -/
theorem abs_capMoveSide_le (τ : ℝ) : |capMoveSide τ| ≤ capMoveDepth τ := by
  have hg := two_le_capMoveDepth τ
  have hc : |capCoord τ| ≤ 1 := by
    rw [← abs_one, ← sq_le_sq]
    simpa using capCoord_sq_le_one τ
  have hs := one_le_sqrt_two_sub_capCoord_sq τ
  rw [capMoveSide, abs_div, abs_mul, abs_of_nonneg (by linarith : 0 ≤ capMoveDepth τ),
    abs_of_pos (by linarith : 0 < √(2 - capCoord τ ^ 2)), div_le_iff₀ (by linarith)]
  nlinarith [abs_nonneg (capCoord τ)]

/-- The identity behind the second coordinate of the chart along the standard cap. -/
theorem capMoveSide_sq_add (τ : ℝ) :
    capMoveSide τ ^ 2 + capMoveDepth τ ^ 2 =
      2 * capMoveDepth τ ^ 2 / (2 - capCoord τ ^ 2) := by
  have h1 := one_le_two_sub_capCoord_sq τ
  rw [capMoveSide, div_pow, Real.sq_sqrt (by linarith)]
  field_simp
  ring

/-- Along the standard cap the second coordinate of the chart of the crossing is the coordinate
of the cap. -/
theorem twistCoord_neg_capMoveDepth (τ : ℝ) :
    twistCoord (-capMoveDepth τ) (capMoveSide τ) = capCoord τ := by
  have hg := two_le_capMoveDepth τ
  have h1 := one_le_two_sub_capCoord_sq τ
  have hs := one_le_sqrt_two_sub_capCoord_sq τ
  have h0 : Real.smoothTransition (2 - -capMoveDepth τ * -capMoveDepth τ) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by nlinarith)
  have h2 : -capMoveDepth τ * -capMoveDepth τ + capMoveSide τ * capMoveSide τ =
      (√2 * capMoveDepth τ / √(2 - capCoord τ ^ 2)) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by linarith),
      ← capMoveSide_sq_add]
    ring
  rw [twistCoord, h0, add_zero, h2, Real.sqrt_sq (by positivity), capMoveSide]
  have h3 : √2 ≠ 0 := by positivity
  field_simp

/-! ### The second coordinate is an increasing bijection -/

/-- The function `c ↦ c / √(2 - c²)` is nondecreasing on `[-1, 1]`. -/
theorem div_sqrt_two_sub_sq_le {c c' : ℝ} (hc : c ^ 2 ≤ 1) (hc' : c' ^ 2 ≤ 1) (h : c ≤ c') :
    c / √(2 - c ^ 2) ≤ c' / √(2 - c' ^ 2) := by
  have h1 : 0 < √(2 - c ^ 2) := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < √(2 - c' ^ 2) := Real.sqrt_pos.2 (by linarith)
  rw [div_le_div_iff₀ h1 h2]
  rcases le_total 0 c with h0 | h0
  · have h3 : √(2 - c' ^ 2) ≤ √(2 - c ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [pow_le_pow_left₀ h0 h 2])
    nlinarith
  · rcases le_total 0 c' with h0' | h0'
    · nlinarith
    · have h3 : √(2 - c ^ 2) ≤ √(2 - c' ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [pow_le_pow_left₀ (neg_nonneg.2 h0') (neg_le_neg h) 2])
      nlinarith

/-- The second coordinate of the move has positive derivative. -/
theorem deriv_capMoveSide_pos (τ : ℝ) : 0 < deriv capMoveSide τ := by
  -- the second coordinate is the depth times a nondecreasing function of the sign of `τ`
  let w : ℝ → ℝ := fun τ => (√(2 - capCoord τ ^ 2))⁻¹
  let h : ℝ → ℝ := fun τ => capCoord τ * w τ
  have hw : ContDiff ℝ ∞ w :=
    ((contDiff_const.sub (contDiff_capCoord.pow 2)).sqrt fun τ =>
      (lt_of_lt_of_le one_pos (one_le_two_sub_capCoord_sq τ)).ne').inv
      fun τ => (lt_of_lt_of_le one_pos (one_le_sqrt_two_sub_capCoord_sq τ)).ne'
  have hh : ContDiff ℝ ∞ h := contDiff_capCoord.mul hw
  have hwpos : ∀ τ, 0 < w τ := fun τ =>
    inv_pos.2 (lt_of_lt_of_le one_pos (one_le_sqrt_two_sub_capCoord_sq τ))
  have hmono : Monotone h := by
    intro x y hxy
    have := div_sqrt_two_sub_sq_le (capCoord_sq_le_one x) (capCoord_sq_le_one y)
      (monotone_capCoord hxy)
    simpa [h, w, div_eq_mul_inv] using this
  have hside : capMoveSide = fun τ => capMoveDepth τ * h τ := by
    funext τ
    simp only [capMoveSide, h, w, div_eq_mul_inv, mul_assoc]
  have hdg : HasDerivAt capMoveDepth (32 * τ) τ := by
    have h1 : HasDerivAt (fun τ : ℝ => 2 + 16 * τ ^ 2) (0 + 16 * ((2 : ℕ) * τ ^ (2 - 1) * 1)) τ :=
      (hasDerivAt_const τ (2 : ℝ)).add (((hasDerivAt_id τ).pow 2).const_mul 16)
    have e : (0 + 16 * (((2 : ℕ) : ℝ) * τ ^ (2 - 1) * 1)) = 32 * τ := by
      norm_num
      ring
    rw [e] at h1
    exact h1
  have hdh : HasDerivAt h (deriv h τ) τ := ((hh.differentiable (by simp)) τ).hasDerivAt
  have hd : HasDerivAt capMoveSide (32 * τ * h τ + capMoveDepth τ * deriv h τ) τ := by
    rw [hside]
    exact hdg.mul hdh
  rw [hd.deriv]
  have hg := two_le_capMoveDepth τ
  have h1 : 0 ≤ deriv h τ := hmono.deriv_nonneg
  rcases lt_trichotomy τ 0 with hτ | rfl | hτ
  · have h2 : h τ < 0 := mul_neg_of_neg_of_pos (capCoord_neg_of_neg hτ) (hwpos τ)
    nlinarith [mul_pos_of_neg_of_neg hτ h2, mul_nonneg (by linarith : 0 ≤ capMoveDepth τ) h1]
  · have hdc : HasDerivAt capCoord (deriv capCoord 0) 0 :=
      ((contDiff_capCoord.differentiable (by simp)) 0).hasDerivAt
    have hdw : HasDerivAt w (deriv w 0) 0 := ((hw.differentiable (by simp)) 0).hasDerivAt
    have h3 : deriv h 0 = deriv capCoord 0 * w 0 + capCoord 0 * deriv w 0 := (hdc.mul hdw).deriv
    rw [deriv_capCoord_zero, capCoord_zero, zero_mul, add_zero] at h3
    rw [h3]
    nlinarith [hwpos 0]
  · have h2 : 0 < h τ := mul_pos (capCoord_pos hτ) (hwpos τ)
    nlinarith [mul_pos hτ h2, mul_nonneg (by linarith : 0 ≤ capMoveDepth τ) h1]

/-- The second coordinate of the move is increasing. -/
theorem strictMono_capMoveSide : StrictMono capMoveSide :=
  strictMono_of_deriv_pos deriv_capMoveSide_pos

/-- The second coordinate of the move takes every value. -/
theorem surjective_capMoveSide : Function.Surjective capMoveSide := by
  intro s
  have hT : (1 : ℝ) ≤ max 1 |s| := le_max_left _ _
  have hs : |s| ≤ max 1 |s| := le_max_right _ _
  have hsq : 1 / 2 ≤ max 1 |s| ^ 2 := by nlinarith
  have hsq' : 1 / 2 ≤ (-max 1 |s|) ^ 2 := by nlinarith
  have h1 : capMoveSide (max 1 |s|) = capMoveDepth (max 1 |s|) :=
    capMoveSide_of_pos (by linarith) hsq
  have h2 : capMoveSide (-max 1 |s|) = -capMoveDepth (-max 1 |s|) :=
    capMoveSide_of_neg (by linarith) hsq'
  have h3 : max 1 |s| ≤ capMoveDepth (max 1 |s|) := by
    rw [capMoveDepth]
    nlinarith
  have h4 : capMoveDepth (-max 1 |s|) = capMoveDepth (max 1 |s|) := by
    simp [capMoveDepth]
  obtain ⟨τ, -, hτ⟩ := intermediate_value_Icc (show -max 1 |s| ≤ max 1 |s| by linarith)
    contDiff_capMoveSide.continuous.continuousOn
    (show s ∈ Icc (capMoveSide (-max 1 |s|)) (capMoveSide (max 1 |s|)) by
      rw [h1, h2, h4]
      constructor <;> linarith [neg_abs_le s, le_abs_self s])
  exact ⟨τ, hτ⟩

/-! ### The ribbon move -/

/-- The curves of the move of the standard cap to the cap of the crossing, in the coordinates
`(d, s)` of the chart of the crossing: `capMoveCurve 0` is the curve `τ ↦ (-g τ, s₁ τ)` of the
standard cap, `capMoveCurve 1` the curve `τ ↦ (-smoothAbs (s₁ τ), s₁ τ)` of the cap of the
crossing, and the first coordinate at the time `u` is the straight-line homotopy between
theirs. -/
def capMoveCurve (u τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-(1 - u) * capMoveDepth τ - u * smoothAbs (capMoveSide τ), capMoveSide τ]

@[simp]
theorem capMoveCurve_apply_zero (u τ : ℝ) :
    capMoveCurve u τ 0 = -(1 - u) * capMoveDepth τ - u * smoothAbs (capMoveSide τ) :=
  rfl

@[simp]
theorem capMoveCurve_apply_one (u τ : ℝ) : capMoveCurve u τ 1 = capMoveSide τ :=
  rfl

/-- For `τ² ≥ 1/2` the rounded absolute value of the second coordinate is the depth. -/
theorem smoothAbs_capMoveSide {τ : ℝ} (h : 1 / 2 ≤ τ ^ 2) :
    smoothAbs (capMoveSide τ) = capMoveDepth τ := by
  have hg := two_le_capMoveDepth τ
  rcases lt_trichotomy τ 0 with hτ | rfl | hτ
  · rw [capMoveSide_of_neg hτ h, smoothAbs_neg, smoothAbs_eq_abs (by nlinarith),
      abs_of_nonneg (by linarith)]
  · norm_num at h
  · rw [capMoveSide_of_pos hτ h, smoothAbs_eq_abs (by nlinarith), abs_of_nonneg (by linarith)]

/-- For `τ² ≥ 1/2` the curves of the move do not depend on the time. -/
theorem capMoveCurve_eq_of_le_sq {τ : ℝ} (h : 1 / 2 ≤ τ ^ 2) (u : ℝ) :
    capMoveCurve u τ = capMoveCurve 0 τ := by
  have e : -(1 - u) * capMoveDepth τ - u * capMoveDepth τ =
      -(1 - 0) * capMoveDepth τ - 0 * capMoveDepth τ := by ring
  rw [capMoveCurve, capMoveCurve, smoothAbs_capMoveSide h, e]

/-- The curves of the move depend smoothly on the time and the parameter. -/
theorem contDiff_capMoveCurve : ContDiff ℝ ∞ fun p : ℝ × ℝ => capMoveCurve p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact ((contDiff_const.sub contDiff_fst).neg.mul
      (contDiff_capMoveDepth.comp contDiff_snd)).sub
      (contDiff_fst.mul (contDiff_smoothAbs.comp (contDiff_capMoveSide.comp contDiff_snd)))
  · exact contDiff_capMoveSide.comp contDiff_snd

/-- The curves of the move are regular. -/
theorem deriv_capMoveCurve_ne_zero (u τ : ℝ) : deriv (capMoveCurve u) τ ≠ 0 := by
  intro h0
  have hγ : DifferentiableAt ℝ (capMoveCurve u) τ :=
    ((contDiff_capMoveCurve.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)) τ
  let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h1 : HasDerivAt (fun τ => P (capMoveCurve u τ)) (P (deriv (capMoveCurve u) τ)) τ :=
    P.hasFDerivAt.comp_hasDerivAt τ hγ.hasDerivAt
  have h2 : (fun τ => P (capMoveCurve u τ)) = capMoveSide := rfl
  rw [h2, h0, map_zero] at h1
  exact (deriv_capMoveSide_pos τ).ne' h1.deriv

/-- The curves of the move are injective. -/
theorem injective_capMoveCurve (u : ℝ) : Function.Injective (capMoveCurve u) := fun τ τ' h =>
  strictMono_capMoveSide.injective (by simpa using congrFun (congrArg (⇑) h) 1)

/-- The region of the move of the cap in the coordinates `(d, s)` of the chart of the crossing
and the height: `-26 < d < -1/2` and `|h| < 3`. -/
def capMoveRegion : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {z | -26 < z.1 0 ∧ z.1 0 < -1 / 2 ∧ |z.2| < 3}

theorem isOpen_capMoveRegion : IsOpen capMoveRegion := by
  have h0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) × ℝ => z.1 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_fst
  exact (isOpen_lt continuous_const h0).inter ((isOpen_lt h0 continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const))

/-- **The move of the standard cap to the cap of the crossing is a ribbon move**, with the
moving parameters `[-1, 1]` and the parameters `[-5/4, 5/4]` of the region. -/
theorem isRibbonMove_capMove :
    IsRibbonMove capMoveRegion capMoveCurve (fun _ _ => 0) (-5 / 4) (-1) 1 (5 / 4) where
  isOpen := isOpen_capMoveRegion
  contDiff_curve := contDiff_capMoveCurve
  contDiff_height := contDiff_const
  le := by norm_num
  eq_zero := fun u τ hτ => by
    refine ⟨capMoveCurve_eq_of_le_sq ?_ u, rfl⟩
    by_contra hlt
    exact hτ ⟨by nlinarith, by nlinarith⟩
  deriv_ne_zero := fun u _ τ _ => deriv_capMoveCurve_ne_zero u τ
  injOn := fun u _ => (injective_capMoveCurve u).injOn
  mem := by
    intro u hu τ hτ σ hσ
    have hg := two_le_capMoveDepth τ
    have hg' : capMoveDepth τ ≤ 18 := by
      rw [capMoveDepth]
      nlinarith [hτ.1, hτ.2]
    have hA1 := one_le_smoothAbs (capMoveSide τ)
    have hA2 : smoothAbs (capMoveSide τ) ≤ 19 :=
      (smoothAbs_le _).trans (by linarith [abs_capMoveSide_le τ])
    have hu0 : 0 ≤ u := hu.1
    have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    refine ⟨?_, ?_, ?_⟩
    · show -26 < -(1 - u) * capMoveDepth τ - u * smoothAbs (capMoveSide τ)
      nlinarith [mul_le_mul_of_nonneg_left hg' hu1, mul_le_mul_of_nonneg_left hA2 hu0]
    · show -(1 - u) * capMoveDepth τ - u * smoothAbs (capMoveSide τ) < -1 / 2
      nlinarith [mul_le_mul_of_nonneg_left hg hu1, mul_le_mul_of_nonneg_left hA1 hu0]
    · show |(0 : ℝ) + σ / 4| < 3
      rw [abs_lt]
      constructor <;> linarith [hσ.1, hσ.2]
  param_mem := by
    intro τ σ _ hmem
    have h1 : -26 < -(1 - (0 : ℝ)) * capMoveDepth τ - 0 * smoothAbs (capMoveSide τ) := hmem.1
    rw [capMoveDepth] at h1
    constructor <;> nlinarith

end Skein
