/-
The stabilised hemisphere along the meridians of a pair of linked circles.
-/
import Canon.Lemmas.Manifold3.HemisphereTube.Chart
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The crossing along a meridian

For a pair `U` of unit vectors of the plane the vectors `rayVec U τ`, `0 < τ`, run from a circle
through the core of the handle to a circle around it.  Along each the rounded boundary of the
stabilised hemisphere is crossed once, transversally, at a parameter that depends smoothly on
`U`, between `1/8` and `10`.

## Main results

* `Manifold3.HemisphereTube.inSide_rayVec_iff`: the ray is inside exactly up to `crossing`.
* `Manifold3.HemisphereTube.exists_smooth_crossing`: the crossing is smooth.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Manifold3.HemisphereTube

/-- A pair of unit vectors of the plane, as one vector. -/
def IsUnitPair (U : E4) : Prop := U 0 ^ 2 + U 1 ^ 2 = 1 ∧ U 2 ^ 2 + U 3 ^ 2 = 1

/-- The meridian of a pair of unit vectors. -/
def rayVec (U : E4) (τ : ℝ) : E4 :=
  !₂[√3 / 2 * U 0, √3 / 2 * (τ * U 2), √3 / 2 * (τ * U 3), -(U 1 + √(1 + τ ^ 2) / 2)]

/-- The meridians are smooth in both arguments. -/
theorem contDiff_rayVec : ContDiff ℝ ∞ fun p : E4 × ℝ => rayVec p.1 p.2 := by
  have h : ∀ x : E4 × ℝ, (1 + x.2 ^ 2) ≠ 0 := fun x => by positivity
  refine PiLp.contDiff_toLp.comp (contDiff_pi.2 fun i => ?_)
  fin_cases i <;> simp <;> fun_prop (disch := exact h)

/-- The squares of the coordinates of a meridian. -/
theorem rayVec_spec {U : E4} (hU : IsUnitPair U) (τ : ℝ) :
    rayVec U τ 1 ^ 2 + rayVec U τ 2 ^ 2 = 3 / 4 * τ ^ 2 ∧
      rayVec U τ 0 ^ 2 = 3 / 4 * (1 - U 1 ^ 2) ∧
      rayVec U τ 3 = -(U 1 + √(1 + τ ^ 2) / 2) ∧
      rayVec U τ 2 = √3 / 2 * (τ * U 3) := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  simp only [rayVec]
  simp
  constructor
  · linear_combination (τ ^ 2 * (U 2 ^ 2 + U 3 ^ 2) / 4) * h3 + (3 / 4 * τ ^ 2) * hU.2
  · linear_combination (U 0 ^ 2 / 4) * h3 + (3 / 4 : ℝ) * hU.1

/-- A nonnegative function that vanishes from `1/16` on. -/
theorem profile_nonneg {χ : ℝ → ℝ} (ha : Antitone χ) (hχ : ∀ s, 1 / 16 ≤ s → χ s = 0) (s : ℝ) :
    0 ≤ χ s := by
  rw [← hχ (max s (1 / 16)) (le_max_right _ _)]
  exact ha (le_max_left _ _)

/-- On the negative side of the last coordinate, being inside bounds the tube function. -/
theorem thick_lt_of_level_le {χ : ℝ → ℝ} (hχ : ∀ s, 1 / 16 ≤ s → χ s = 0) {V : E4}
    (h3 : V 3 < 0) (hl : level χ V ≤ 0) : thick V < 1 / 16 := by
  have hg : 0 < gap V := gap_pos (Or.inr h3.ne)
  have hz : 0 < height V := neg_pos.2 (mul_neg_of_pos_of_neg (div_pos (by norm_num) hg) h3)
  by_contra hn
  push Not at hn
  rw [level, hχ _ (by linarith), sub_zero] at hl
  nlinarith

/-- The estimates where the tube function is at most `1/16`. -/
theorem bounds_of_thick_le {U : E4} (hU : IsUnitPair U) {τ : ℝ} (hτ : 0 < τ)
    (hg : 0 < gap (rayVec U τ)) (ht : thick (rayVec U τ) ≤ 1 / 16) :
    scale (rayVec U τ) * τ * (√3 / 2) ≤ 18 / 25 ∧
      |scale (rayVec U τ) * rayVec U τ 2| ≤ 18 / 25 ∧
      16 / 25 ≤ scale (rayVec U τ) ^ 2 * (rayVec U τ 0 ^ 2 + rayVec U τ 3 ^ 2) ∧
      τ ^ 2 ≤ 21 / 20 * (rayVec U τ 0 ^ 2 + rayVec U τ 3 ^ 2) := by
  obtain ⟨hc, -, -, h2⟩ := rayVec_spec hU τ
  have hJ : 0 < scale (rayVec U τ) := div_pos (by norm_num) hg
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  set J := scale (rayVec U τ)
  have hsq : J ^ 2 * τ ^ 2 * (3 / 4) ≤ 1 / 2 := by
    rw [thick, hc] at ht
    nlinarith
  have hA : J * τ * (√3 / 2) ≤ 18 / 25 := by
    have : (J * τ * (√3 / 2)) ^ 2 ≤ (18 / 25 : ℝ) ^ 2 := by nlinarith
    exact (sq_le_sq₀ (by positivity) (by norm_num)).1 this
  have hU3 : |U 3| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [hU.2, sq_nonneg (U 2)]
  have hd : |J * rayVec U τ 2| ≤ 18 / 25 := by
    rw [h2, show J * (√3 / 2 * (τ * U 3)) = J * τ * (√3 / 2) * U 3 by ring, abs_mul,
      abs_of_nonneg (by positivity)]
    calc J * τ * (√3 / 2) * |U 3| ≤ J * τ * (√3 / 2) * 1 :=
          mul_le_mul_of_nonneg_left hU3 (by positivity)
      _ ≤ 18 / 25 := by linarith
  have hs := scale_spec hg
  have hlo : 16 / 25 ≤ J ^ 2 * (rayVec U τ 0 ^ 2 + rayVec U τ 3 ^ 2) := by
    have := (abs_le.1 hd).1
    linarith
  refine ⟨hA, hd, hlo, ?_⟩
  refine le_of_mul_le_mul_left ?_ (pow_pos hJ 2)
  nlinarith

/-- Near the core the handle is thick enough. -/
theorem thick_neg_of_small {U : E4} (hU : IsUnitPair U) {τ : ℝ} (hτ : 0 < τ) (h8 : τ ≤ 1 / 8) :
    0 < gap (rayVec U τ) ∧ thick (rayVec U τ) < 0 := by
  obtain ⟨hc, h0, h3, h2⟩ := rayVec_spec hU τ
  have hU1 : U 1 ^ 2 ≤ 1 := by nlinarith [hU.1, sq_nonneg (U 0)]
  set r := √(1 + τ ^ 2)
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 (by nlinarith)
  have hr2 : r ≤ 101 / 100 := (Real.sqrt_le_left (by norm_num)).2 (by nlinarith)
  have hden : 24 / 100 ≤ rayVec U τ 0 ^ 2 + rayVec U τ 3 ^ 2 := by
    rw [h0, h3]
    have : 0 ≤ (U 1 + 1) * (U 1 - 1 + 4 * r) :=
      mul_nonneg (by nlinarith) (by nlinarith)
    nlinarith
  have hg : 0 < gap (rayVec U τ) := by
    refine gap_pos ?_
    by_contra hn
    simp only [not_or, not_not] at hn
    rw [hn.1, hn.2] at hden
    norm_num at hden
  have hJ : 0 < scale (rayVec U τ) := div_pos (by norm_num) hg
  set J := scale (rayVec U τ)
  have hs := scale_spec hg
  have hw : √3 / 2 ≤ 7 / 8 := by
    rw [div_le_iff₀ two_pos]
    exact (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hd : rayVec U τ 2 ≤ 7 / 64 := by
    have hU3 : U 3 ≤ 1 := by nlinarith [hU.2, sq_nonneg (U 2)]
    rw [h2]
    calc √3 / 2 * (τ * U 3) ≤ √3 / 2 * (τ * 1) := by gcongr
      _ ≤ 7 / 64 := by nlinarith
  have hJ3 : J ≤ 3 := by
    by_contra hn
    push Not at hn
    nlinarith [mul_le_mul_of_nonneg_left hden (sq_nonneg J), mul_le_mul_of_nonneg_left hd hJ.le]
  refine ⟨hg, ?_⟩
  rw [thick, hc]
  have : J * τ ≤ 3 / 8 := by nlinarith
  nlinarith [mul_pos hJ hτ]

/-- Far from the core the ray is outside. -/
theorem not_inSide_of_large {χ : ℝ → ℝ} (hχ : ∀ s, 1 / 16 ≤ s → χ s = 0) {U : E4}
    (hU : IsUnitPair U) {τ : ℝ} (hτ : 10 ≤ τ) : ¬ InSide χ (rayVec U τ) := by
  obtain ⟨-, h0, h3, -⟩ := rayVec_spec hU τ
  have hU1 := abs_le.1 (show |U 1| ≤ 1 by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [hU.1, sq_nonneg (U 0)])
  set r := √(1 + τ ^ 2)
  have hr : τ ≤ r := Real.le_sqrt_of_sq_le (by linarith)
  have hr' : r ≤ τ + 1 := (Real.sqrt_le_left (by linarith)).2 (by nlinarith)
  have h3' : rayVec U τ 3 < 0 := by rw [h3]; linarith
  rintro (h | ⟨hg, hl⟩)
  · linarith
  have hb := (bounds_of_thick_le hU (by linarith) hg (thick_lt_of_level_le hχ h3' hl).le).2.2.2
  rw [h0, h3] at hb
  have : (U 1 + r / 2) ^ 2 ≤ (1 + (τ + 1) / 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith [sq_nonneg (U 1)]

/-- The arithmetic of the increase of the tube function. -/
theorem thick_increase {D r τ y : ℝ} (hD : 0 < D) (hr : 1 ≤ r) (hτ : τ ^ 2 ≤ 21 / 20 * D)
    (hy : -(1 + r / 2) ≤ y) : 0 < D + y * τ ^ 2 / (2 * r) := by
  have h1 : -(1 + r / 2) * τ ^ 2 ≤ y * τ ^ 2 := mul_le_mul_of_nonneg_right hy (sq_nonneg τ)
  have h2 : (1 + r / 2) * τ ^ 2 ≤ (1 + r / 2) * (21 / 20 * D) :=
    mul_le_mul_of_nonneg_left hτ (by positivity)
  have h3 : D ≤ r * D := le_mul_of_one_le_left hD.le hr
  have h4 : 0 < D * (2 * r) + y * τ ^ 2 := by linarith
  have h5 : D + y * τ ^ 2 / (2 * r) = (D * (2 * r) + y * τ ^ 2) / (2 * r) := by field_simp
  rw [h5]
  positivity

/-- The arithmetic of the increase of the height: `a = J x₀`, `z` the height, `w = √3/2`,
`A = J τ w`, `u` the last coordinate of the pair. -/
theorem height_increase {a z w A u r τ : ℝ} (ha : 16 / 25 ≤ a ^ 2 + z ^ 2) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1 / 16) (hw0 : 0 ≤ w) (hw : w ≤ 7 / 8) (hA0 : 0 ≤ A) (hA : A ≤ 18 / 25)
    (hu : |u| ≤ 1) (hr0 : 0 ≤ r) (hr : r ≤ 1 + τ) (hτ : 1 / 8 ≤ τ) :
    0 < 2 * τ * a ^ 2 + u * (w * z * r - A * τ / 2) := by
  have hτ0 : 0 ≤ τ := by linarith
  have h1 : w * z * r ≤ 7 / 8 * (1 / 16) * (1 + τ) := by gcongr
  have h2 : 0 ≤ w * z * r := by positivity
  have h3 : A * τ / 2 ≤ 18 / 25 * τ / 2 := by gcongr
  have h4 : 0 ≤ A * τ / 2 := by positivity
  have h5 : |u * (w * z * r - A * τ / 2)| ≤ 7 / 128 * (1 + τ) + 9 / 25 * τ := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hu).trans (abs_le.2 ⟨?_, ?_⟩) <;> linarith
  have h6 : z ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ hz0 hz1 2
  have h7 : (16 / 25 - 1 / 256) * (2 * τ) ≤ a ^ 2 * (2 * τ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have := (abs_le.1 h5).1
  linarith

/-- Along a meridian, where the tube function is at most `1/16`, it increases, and in the
rounding so does the height. -/
theorem exists_deriv_model {U : E4} (hU : IsUnitPair U) {τ : ℝ} (hτ : 0 < τ)
    (hg : 0 < gap (rayVec U τ)) (ht : thick (rayVec U τ) ≤ 1 / 16) :
    ∃ z' v' : ℝ, HasDerivAt (fun t => height (rayVec U t)) z' τ ∧
      HasDerivAt (fun t => thick (rayVec U t)) v' τ ∧ 0 < v' ∧
      (0 ≤ height (rayVec U τ) → height (rayVec U τ) ≤ 1 / 16 → 1 / 8 ≤ τ → 0 < z') := by
  obtain ⟨hc, h0, h3, h2⟩ := rayVec_spec hU τ
  obtain ⟨hA, hd, hlo, hτ2⟩ := bounds_of_thick_le hU hτ hg ht
  have hs := scale_spec hg
  have hpos := radicand_pos hg
  set V := rayVec U τ with hV
  set r := √(1 + τ ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 (by nlinarith)
  set S := √(V 2 ^ 2 + 16 * (V 0 ^ 2 + V 3 ^ 2)) with hS
  have hS0 : 0 < S := Real.sqrt_pos.2 hpos
  have hD : S - V 2 = gap V := rfl
  set J := scale V with hJdef
  have hJ : 0 < J := div_pos (by norm_num) hg
  have hJgap : J * (S - V 2) = 4 := by rw [hJdef, scale, hD, div_mul_cancel₀ _ hg.ne']
  -- the derivatives of the coordinates
  have dr : HasDerivAt (fun t : ℝ => √(1 + t ^ 2)) (τ / r) τ := by
    refine (((hasDerivAt_pow 2 τ).const_add 1).sqrt (by positivity)).congr_deriv ?_
    rw [← hr]; field_simp; ring
  have d3 : HasDerivAt (fun t => rayVec U t 3) (-(τ / r / 2)) τ := by
    have e : (fun t => rayVec U t 3) = fun t => -(U 1 + √(1 + t ^ 2) / 2) :=
      funext fun t => (rayVec_spec hU t).2.2.1
    rw [e]
    exact ((dr.div_const 2).const_add (U 1)).neg
  have d2 : HasDerivAt (fun t => rayVec U t 2) (√3 / 2 * U 3) τ := by
    simpa [rayVec] using ((hasDerivAt_id τ).mul_const (U 3)).const_mul (√3 / 2)
  have d0 : HasDerivAt (fun t => rayVec U t 0) 0 τ := by
    simpa [rayVec] using hasDerivAt_const τ (√3 / 2 * U 0)
  have dS := ((d2.pow 2).add (((d0.pow 2).add (d3.pow 2)).const_mul 16)).sqrt hpos.ne'
  have dgap := dS.sub d2
  have dJ : HasDerivAt (fun t => scale (rayVec U t))
      (-4 * (((V 2 * (√3 / 2 * U 3) - 16 * V 3 * (τ / r / 2)) / S) - √3 / 2 * U 3) /
        gap V ^ 2) τ := by
    refine ((hasDerivAt_const τ (4 : ℝ)).div dgap hg.ne').congr_deriv ?_
    show (0 * _ - 4 * (_ - _)) / gap V ^ 2 = _
    simp only [Pi.add_apply, Pi.pow_apply, ← hV, ← hS]
    field_simp
    ring
  set J' := -4 * (((V 2 * (√3 / 2 * U 3) - 16 * V 3 * (τ / r / 2)) / S) - √3 / 2 * U 3) /
    gap V ^ 2 with hJ'
  have dz : HasDerivAt (fun t => height (rayVec U t)) (-(J' * V 3 + J * -(τ / r / 2))) τ :=
    (dJ.mul d3).neg
  have dv : HasDerivAt (fun t => thick (rayVec U t))
      (3 / 8 * (J * τ) * (J + τ * J')) τ := by
    have h := (((dJ.mul (hasDerivAt_id τ)).pow 2).const_mul (3 / 16 : ℝ)).sub_const (1 / 16)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp only [thick, (rayVec_spec hU t).1, Pi.mul_apply, id_eq, Pi.pow_apply]
      ring
    · simp [← hV, ← hJdef]; ring
  -- closed forms
  have hSd : S + V 2 = 4 * J * (V 0 ^ 2 + V 3 ^ 2) := by
    have hsq := Real.sq_sqrt hpos.le
    rw [← hS] at hsq
    refine mul_left_cancel₀ hg.ne' ?_
    rw [← hD]
    linear_combination hsq + 4 * (V 0 ^ 2 + V 3 ^ 2) * hJgap * (-1)
  have hd2 : V 2 = τ * (√3 / 2 * U 3) := by rw [h2]; ring
  set k := √3 / 2 * U 3 with hk
  have hJS : J' * S = J * k + 2 * J ^ 2 * V 3 * τ / r := by
    have hg' : S - V 2 ≠ 0 := hD ▸ hg.ne'
    have hJ4 : J = 4 / (S - V 2) := by rw [hJdef, scale, hD]
    rw [hJ', ← hD, hJ4]
    field_simp
    ring
  have hv' : (J + τ * J') * S = 4 * J ^ 2 * (V 0 ^ 2 + V 3 ^ 2 + V 3 * τ ^ 2 / (2 * r)) := by
    linear_combination τ * hJS + J * hSd - J * hd2
  have hz' : -(J' * V 3 + J * -(τ / r / 2)) * (S * r) =
      J * (2 * J * V 0 ^ 2 * τ + k * (-V 3 * r - τ ^ 2 / 2)) := by
    have e1 : τ / r / 2 * r = τ / 2 := by field_simp
    have e2 : 2 * J ^ 2 * V 3 * τ / r * r = 2 * J ^ 2 * V 3 * τ := div_mul_cancel₀ _ hr0.ne'
    linear_combination (-V 3 * r) * hJS + J * S * e1 - V 3 * e2 + J * τ / 2 * (hSd - hd2)
  refine ⟨_, _, dz, dv, ?_, fun hz0 hz1 h8 => ?_⟩
  · have hU1 := abs_le.1 (show |U 1| ≤ 1 by
      rw [← sq_le_one_iff_abs_le_one]; exact le_of_add_le_of_nonneg_right hU.1.le (sq_nonneg _))
    have hDen : 0 < V 0 ^ 2 + V 3 ^ 2 := by
      have := pow_pos hτ 2
      linarith
    have hpos' := thick_increase hDen hr1 hτ2 (y := V 3) (by rw [h3]; linarith)
    have : 0 < J + τ * J' := by
      rw [← mul_pos_iff_of_pos_right hS0, hv']
      positivity
    positivity
  · rw [← mul_pos_iff_of_pos_right (mul_pos hS0 hr0), hz', mul_pos_iff_of_pos_left hJ,
      ← mul_pos_iff_of_pos_left hJ]
    have hz : height V = -(J * V 3) := rfl
    have hU3 : |U 3| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      exact le_of_add_le_of_nonneg_right hU.2.le (sq_nonneg _)
    have hw : √3 / 2 ≤ 7 / 8 := by
      rw [div_le_iff₀ two_pos]
      exact (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    have h := height_increase (a := J * V 0) (z := height V) (w := √3 / 2)
      (A := J * τ * (√3 / 2)) (u := U 3) (r := r) (τ := τ) (by rw [hz]; linarith) hz0 hz1
      (by positivity) hw (by positivity) hA hU3 hr0.le
      ((Real.sqrt_le_left (by linarith)).2 (by linarith [sq_nonneg τ])) h8
    refine h.trans_le (le_of_eq ?_)
    rw [hz, hk]
    ring

/-- Near each point of a meridian the stabilised hemisphere is everything, nothing, or the
sublevel set of a function that increases along the meridian. -/
theorem exists_local_equation {χ : ℝ → ℝ} (hs : ContDiff ℝ ∞ χ) (ha : Antitone χ)
    (h0 : 0 < χ 0) (hχ : ∀ s, 1 / 16 ≤ s → χ s = 0) {U : E4} (hU : IsUnitPair U) {τ : ℝ}
    (hτ : 0 < τ) :
    (∀ᶠ p : E4 × ℝ in 𝓝 (U, τ), InSide χ (rayVec p.1 p.2)) ∨
      (∀ᶠ p : E4 × ℝ in 𝓝 (U, τ), ¬ InSide χ (rayVec p.1 p.2)) ∨
      ∃ G : E4 × ℝ → ℝ, ∃ k : ℝ, ContDiffAt ℝ ∞ G (U, τ) ∧ G (U, τ) = 0 ∧
        HasDerivAt (fun t => G (U, t)) k τ ∧ 0 < k ∧
        ∀ᶠ p in 𝓝 (U, τ), (InSide χ (rayVec p.1 p.2) ↔ G p ≤ 0) := by
  obtain ⟨hc, -, h3, -⟩ := rayVec_spec hU τ
  have hray : Continuous fun p : E4 × ℝ => rayVec p.1 p.2 := contDiff_rayVec.continuous
  have hray3 : ContinuousAt (fun p : E4 × ℝ => rayVec p.1 p.2 3) (U, τ) := by fun_prop
  have hnn := profile_nonneg ha hχ
  have hlevel : 0 < gap (rayVec U τ) → ContDiffAt ℝ ∞
      (fun p : E4 × ℝ => level χ (rayVec p.1 p.2)) (U, τ) := fun hg => by
    have h1 := contDiffAt_scale hg
    have : ContDiffAt ℝ ∞ (level χ) (rayVec U τ) := by
      unfold level height thick; fun_prop
    exact this.comp (U, τ) contDiff_rayVec.contDiffAt
  have hgap : 0 < gap (rayVec U τ) → ∀ᶠ p : E4 × ℝ in 𝓝 (U, τ), 0 < gap (rayVec p.1 p.2) :=
    fun hg => (continuous_gap.comp hray).continuousAt.eventually (lt_mem_nhds hg)
  -- the derivative of the bound of the handle at a zero of it
  have hder : 0 < gap (rayVec U τ) → level χ (rayVec U τ) = 0 → 0 ≤ height (rayVec U τ) →
      thick (rayVec U τ) ≤ 1 / 16 → (0 < height (rayVec U τ) ∨ 0 < thick (rayVec U τ)) →
      ∃ k, HasDerivAt (fun t => level χ (rayVec U t)) k τ ∧ 0 < k := by
    intro hg hl hz ht hpos
    obtain ⟨z', v', dz, dv, hv', hz'⟩ := exists_deriv_model hU hτ hg ht
    rw [level, sub_eq_zero] at hl
    set z := height (rayVec U τ)
    set v := thick (rayVec U τ)
    have hd : HasDerivAt χ (deriv χ (z + v)) (z + v) :=
      ((hs.differentiable (by simp)) _).hasDerivAt
    refine ⟨_, (dz.mul dv).sub (hd.comp τ (dz.add dv)), ?_⟩
    have hv0 : 0 ≤ v := by
      rcases hpos with h | h
      · exact nonneg_of_mul_nonneg_right (hl ▸ hnn _) h
      · exact h.le
    have h8 : 1 / 8 ≤ τ := by
      by_contra h
      exact absurd (thick_neg_of_small hU hτ (le_of_not_ge h)).2 (not_lt.2 hv0)
    have hd0 : deriv χ (z + v) ≤ 0 := ha.deriv_nonpos
    show 0 < z' * v + z * v' - deriv χ (z + v) * (z' + v')
    rcases (hnn (z + v)).eq_or_lt with h | h
    · have hd' : deriv χ (z + v) = 0 :=
        IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => h ▸ hnn s)
      rw [hd', zero_mul, sub_zero]
      rw [← h, mul_eq_zero] at hl
      rcases hl with hl | hl
      · rcases hpos with hp | hp
        · linarith
        · simp only [hl, zero_mul, add_zero]
          exact mul_pos (hz' hz (by rw [hl]; norm_num) h8) hp
      · simp only [hl, mul_zero, zero_add]
        exact mul_pos (hpos.resolve_right (by linarith)) hv'
    · have hs16 : z + v < 1 / 16 := lt_of_not_ge fun hn => h.ne' (hχ _ hn)
      have hzv : 0 < z * v := hl ▸ h
      have hzp : 0 < z := lt_of_le_of_ne hz fun e => by simp [← e] at hzv
      have hvp : 0 < v := lt_of_le_of_ne hv0 fun e => by simp [← e] at hzv
      have := hz' hz (by linarith) h8
      nlinarith [mul_pos this hvp, mul_pos hzp hv']
  rcases lt_trichotomy (rayVec U τ 3) 0 with hneg | hzero | hpos
  · have hg : 0 < gap (rayVec U τ) := gap_pos (Or.inr hneg.ne)
    have hev : ∀ᶠ p : E4 × ℝ in 𝓝 (U, τ), rayVec p.1 p.2 3 < 0 :=
      hray3.eventually (gt_mem_nhds hneg)
    rcases lt_trichotomy (level χ (rayVec U τ)) 0 with hl | hl | hl
    · left
      filter_upwards [(hlevel hg).continuousAt.eventually (gt_mem_nhds hl), hgap hg]
        with p h1 h2
      exact Or.inr ⟨h2, h1.le⟩
    · right; right
      have hz : 0 < height (rayVec U τ) :=
        neg_pos.2 (mul_neg_of_pos_of_neg (div_pos (by norm_num) hg) hneg)
      obtain ⟨k, hk, hk0⟩ := hder hg hl hz.le (thick_lt_of_level_le hχ hneg hl.le).le (Or.inl hz)
      refine ⟨_, k, hlevel hg, hl, hk, hk0, ?_⟩
      filter_upwards [hev, hgap hg] with p h1 h2
      exact ⟨fun h => (h.resolve_left (not_le.2 h1)).2, fun h => Or.inr ⟨h2, h⟩⟩
    · right; left
      filter_upwards [hev, (hlevel hg).continuousAt.eventually (lt_mem_nhds hl)] with p h1 h2
      rintro (h | ⟨-, h⟩) <;> linarith
  · by_cases hout : gap (rayVec U τ) ^ 2 < 32 * (rayVec U τ 1 ^ 2 + rayVec U τ 2 ^ 2)
    · right; right
      refine ⟨fun p => -rayVec p.1 p.2 3, τ / √(1 + τ ^ 2) / 2, ?_, by simp [hzero], ?_,
        by positivity, ?_⟩
      · exact ((contDiff_piLp_apply (p := 2) (i := (3 : Fin 4))).comp
            contDiff_rayVec).neg.contDiffAt
      · have hd : HasDerivAt (fun t : ℝ => √(1 + t ^ 2)) (τ / √(1 + τ ^ 2)) τ := by
          refine (((hasDerivAt_pow 2 τ).const_add 1).sqrt (by positivity)).congr_deriv ?_
          field_simp; ring
        exact ((hd.div_const 2).const_add (U 1)).congr_of_eventuallyEq
          (Eventually.of_forall fun t => by simp [rayVec])
      · have hcont : ContinuousAt (fun p : E4 × ℝ =>
            32 * (rayVec p.1 p.2 1 ^ 2 + rayVec p.1 p.2 2 ^ 2) - gap (rayVec p.1 p.2) ^ 2)
            (U, τ) := by
          have := continuous_gap
          fun_prop
        filter_upwards [hcont.eventually (lt_mem_nhds (sub_pos.2 hout))] with p hp
        rw [neg_nonpos]
        refine ⟨fun h => h.elim id fun ⟨hg, hl⟩ => ?_, Or.inl⟩
        by_contra hn
        have ht := thick_lt_of_level_le hχ (not_le.1 hn) hl
        rw [thick, scale, div_pow, sub_lt_iff_lt_add, div_mul_eq_mul_div, div_div,
          div_lt_iff₀ (by positivity)] at ht
        linarith
    · push Not at hout
      have hg : 0 < gap (rayVec U τ) := by
        refine lt_of_le_of_ne (gap_nonneg _) fun e => ?_
        rw [← e, hc] at hout
        nlinarith [pow_pos hτ 2]
      have hz : height (rayVec U τ) = 0 := by simp [height, hzero]
      have ht : thick (rayVec U τ) ≤ 1 / 16 := by
        rw [thick, scale, div_pow, sub_le_iff_le_add, div_mul_eq_mul_div, div_div,
          div_le_iff₀ (by positivity)]
        linarith
      have hl : level χ (rayVec U τ) = -χ (thick (rayVec U τ)) := by simp [level, hz]
      rcases (hnn (thick (rayVec U τ))).eq_or_lt with h | h
      · right; right
        have hvp : 0 < thick (rayVec U τ) :=
          lt_of_not_ge fun hn => absurd ((ha hn).trans_eq h.symm) (not_le.2 h0)
        rw [← h, neg_zero] at hl
        obtain ⟨k, hk, hk0⟩ := hder hg hl hz.ge ht (Or.inr hvp)
        refine ⟨_, k, hlevel hg, hl, hk, hk0, ?_⟩
        have h1 := contDiffAt_scale hg
        have hcont : ContinuousAt (fun p : E4 × ℝ => thick (rayVec p.1 p.2)) (U, τ) := by
          have : ContDiffAt ℝ ∞ thick (rayVec U τ) := by unfold thick; fun_prop
          exact ContinuousAt.comp (x := (U, τ)) (g := thick) this.continuousAt hray.continuousAt
        filter_upwards [hcont.eventually (lt_mem_nhds hvp), hgap hg] with p h1 h2
        refine ⟨fun h => h.elim (fun h3 => ?_) And.right, fun h => Or.inr ⟨h2, h⟩⟩
        have hz : height (rayVec p.1 p.2) ≤ 0 :=
          neg_nonpos.2 (mul_nonneg (div_nonneg (by norm_num) h2.le) h3)
        rw [level, sub_nonpos]
        exact (mul_nonpos_of_nonpos_of_nonneg hz h1.le).trans (hnn _)
      · left
        filter_upwards [(hlevel hg).continuousAt.eventually (gt_mem_nhds (by
          rw [hl]; linarith : level χ (rayVec U τ) < 0)), hgap hg] with p h1 h2
        exact Or.inr ⟨h2, h1.le⟩
  · left
    filter_upwards [hray3.eventually (lt_mem_nhds hpos)] with p hp
    exact Or.inl hp.le

variable {χ : ℝ → ℝ}

/-- The parameter where a meridian leaves the stabilised hemisphere. -/
def crossing (χ : ℝ → ℝ) (U : E4) : ℝ := sSup {τ | 0 < τ ∧ InSide χ (rayVec U τ)}

/-- **One crossing.** A meridian is inside exactly up to `crossing`, between `1/8` and `10`. -/
theorem inSide_rayVec_iff (hs : ContDiff ℝ ∞ χ) (ha : Antitone χ) (h0 : 0 < χ 0)
    (hχ : ∀ s, 1 / 16 ≤ s → χ s = 0) {U : E4} (hU : IsUnitPair U) :
    (1 / 8 ≤ crossing χ U ∧ crossing χ U ≤ 10) ∧
      ∀ τ, 0 < τ → (InSide χ (rayVec U τ) ↔ τ ≤ crossing χ U) := by
  set T := {τ : ℝ | 0 < τ ∧ InSide χ (rayVec U τ)} with hT
  have hloc := fun τ hτ => exists_local_equation hs ha h0 hχ hU (τ := τ) hτ
  have hline : ∀ (τ : ℝ) {P : E4 × ℝ → Prop}, (∀ᶠ p in 𝓝 (U, τ), P p) →
      ∀ᶠ t in 𝓝 τ, P (U, t) := fun τ P h =>
    ((continuous_const.prodMk continuous_id).tendsto τ).eventually h
  have hleft : ∀ {τ : ℝ} {G : E4 × ℝ → ℝ} {k : ℝ}, G (U, τ) = 0 →
      HasDerivAt (fun t => G (U, t)) k τ → 0 < k →
      (∀ᶠ t in 𝓝[<] τ, G (U, t) ≤ 0) ∧ ∀ᶠ t in 𝓝[>] τ, 0 < G (U, t) := by
    intro τ G k hG hd hk
    have h := (hd.tendsto_slope).eventually (lt_mem_nhds hk)
    constructor
    · filter_upwards [h.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_lt ht),
        self_mem_nhdsWithin] with t ht (hlt : t < τ)
      rw [slope_def_field, hG, sub_zero] at ht
      nlinarith [(div_pos_iff.1 ht).resolve_left fun h => by linarith [h.2]]
    · filter_upwards [h.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_gt ht),
        self_mem_nhdsWithin] with t ht (hlt : τ < t)
      rw [slope_def_field, hG, sub_zero] at ht
      exact ((div_pos_iff.1 ht).resolve_right fun h => by linarith [h.2]).1
  have hsmall : (1 / 8 : ℝ) ∈ T := by
    obtain ⟨hg, ht⟩ := thick_neg_of_small hU (by norm_num : (0 : ℝ) < 1 / 8) le_rfl
    refine ⟨by norm_num, ?_⟩
    by_cases h3 : 0 ≤ rayVec U (1 / 8) 3
    · exact Or.inl h3
    refine Or.inr ⟨hg, sub_nonpos.2 ?_⟩
    exact (mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (by norm_num) hg.le) (le_of_not_ge h3))) ht.le).trans (profile_nonneg ha hχ _)
  have hup : ∀ τ ∈ T, τ ≤ 10 := fun τ hτ =>
    le_of_not_gt fun h => not_inSide_of_large hχ hU h.le hτ.2
  have hne : T.Nonempty := ⟨_, hsmall⟩
  have hbdd : BddAbove T := ⟨10, hup⟩
  -- the inside part of the meridian is an initial segment
  have hdown : ∀ t₁ t₂, 0 < t₁ → t₁ ≤ t₂ → t₂ ∈ T → t₁ ∈ T := by
    intro t₁ t₂ h1 h12 h2
    by_contra hn
    set s := sInf {t | t₁ ≤ t ∧ t ∈ T} with hsdef
    have hne' : {t | t₁ ≤ t ∧ t ∈ T}.Nonempty := ⟨t₂, h12, h2⟩
    have hbb : BddBelow {t | t₁ ≤ t ∧ t ∈ T} := ⟨t₁, fun t ht => ht.1⟩
    have hs1 : t₁ ≤ s := le_csInf hne' fun t ht => ht.1
    have hbefore : ∀ t, t₁ ≤ t → t < s → t ∉ T := fun t ht hts htT =>
      not_le.2 hts (csInf_le hbb ⟨ht, htT⟩)
    have hafter : ∃ᶠ t in 𝓝 s, t ∈ T :=
      (mem_closure_iff_frequently.1 (csInf_mem_closure hne' hbb)).mono fun t ht => ht.2
    rcases hloc s (h1.trans_le hs1) with h | h | ⟨G, k, -, hG, hd, hk, hiff⟩
    · have h' := hline s h
      rcases hs1.eq_or_lt with e | e
      · exact hn ⟨h1, e ▸ h'.self_of_nhds⟩
      · obtain ⟨t, ht, ht1, htlt⟩ := ((h'.filter_mono nhdsWithin_le_nhds).and
          ((eventually_gt_nhds e).filter_mono nhdsWithin_le_nhds |>.and
            (self_mem_nhdsWithin (s := Iio s)))).exists (f := 𝓝[<] s)
        exact hbefore t ht1.le htlt ⟨h1.trans ht1, ht⟩
    · exact hafter ((hline s h).mono fun t ht htT => ht htT.2)
    · rcases hs1.eq_or_lt with e | e
      · exact hn ⟨h1, e ▸ (hline s hiff).self_of_nhds.2 hG.le⟩
      · obtain ⟨t, ⟨ht, hti⟩, ht1, htlt⟩ := (((hleft hG hd hk).1.and
          ((hline s hiff).filter_mono nhdsWithin_le_nhds)).and
          ((eventually_gt_nhds e).filter_mono nhdsWithin_le_nhds |>.and
            (self_mem_nhdsWithin (s := Iio s)))).exists (f := 𝓝[<] s)
        exact hbefore t ht1.le htlt ⟨h1.trans ht1, hti.2 ht⟩
  set L := crossing χ U with hL
  have h18 : 1 / 8 ≤ L := le_csSup hbdd hsmall
  have hfreq : ∃ᶠ t in 𝓝 L, t ∈ T :=
    mem_closure_iff_frequently.1 (csSup_mem_closure hne hbdd)
  have hLT : InSide χ (rayVec U L) := by
    rcases hloc L (by linarith) with h | h | ⟨G, k, -, hG, -, -, hiff⟩
    · exact (hline L h).self_of_nhds
    · exact absurd ((hline L h).mono fun t ht (htT : t ∈ T) => ht htT.2) hfreq
    · exact (hline L hiff).self_of_nhds.2 hG.le
  refine ⟨⟨h18, csSup_le hne hup⟩, fun τ hτ => ⟨fun h => le_csSup hbdd ⟨hτ, h⟩,
    fun h => (hdown τ L hτ h ⟨by linarith, hLT⟩).2⟩⟩

/-- **The crossing is smooth** in the pair of unit vectors. -/
theorem exists_smooth_crossing (hs : ContDiff ℝ ∞ χ) (ha : Antitone χ) (h0 : 0 < χ 0)
    (hχ : ∀ s, 1 / 16 ≤ s → χ s = 0) {U₀ : E4} (hU₀ : IsUnitPair U₀) :
    ∃ lam : E4 → ℝ, ContDiffAt ℝ ∞ lam U₀ ∧
      ∀ᶠ U in 𝓝 U₀, IsUnitPair U → lam U = crossing χ U := by
  obtain ⟨⟨h18, -⟩, hiff₀⟩ := inSide_rayVec_iff hs ha h0 hχ hU₀
  set L := crossing χ U₀
  have hL0 : 0 < L := by linarith
  rcases exists_local_equation hs ha h0 hχ hU₀ hL0 with h | h | ⟨G, k, hGs, hG, hd, hk, hiff⟩
  · obtain ⟨t, ht, hLt⟩ := (((((continuous_const.prodMk continuous_id).tendsto L).eventually h)
      ).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi L))).exists
        (f := 𝓝[>] L)
    exact absurd ((hiff₀ t (hL0.trans hLt)).1 ht) (not_le.2 hLt)
  · exact absurd ((hiff₀ L hL0).2 le_rfl) h.self_of_nhds
  set D := fderiv ℝ G (U₀, L) with hD
  have hGd : HasFDerivAt G D (U₀, L) := (hGs.differentiableAt (by simp)).hasFDerivAt
  have hD1 : D (0, 1) = k := by
    have := hGd.comp_hasDerivAt L
      (HasDerivAt.prodMk (hasDerivAt_const L U₀) (hasDerivAt_id L))
    exact this.unique hd
  have hDsplit : ∀ u r, D (u, r) = D (u, 0) + r * k := fun u r => by
    rw [← hD1, ← smul_eq_mul, ← D.map_smul, ← D.map_add]; simp
  let e : (E4 × ℝ) ≃L[ℝ] (E4 × ℝ) := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ E4 ℝ).prod D)
    ((ContinuousLinearMap.fst ℝ E4 ℝ).prod (k⁻¹ • (ContinuousLinearMap.snd ℝ E4 ℝ -
      D.comp ((ContinuousLinearMap.inl ℝ E4 ℝ).comp (ContinuousLinearMap.fst ℝ E4 ℝ)))))
    (fun x => Prod.ext rfl (by
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        smul_apply, sub_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, smul_eq_mul]
      rw [hDsplit x.1 x.2]
      field_simp
      ring))
    (fun x => Prod.ext rfl (by
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        smul_apply, sub_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, smul_eq_mul]
      rw [hDsplit x.1 (k⁻¹ * (x.2 - D (x.1, 0)))]
      field_simp
      ring))
  set H : E4 × ℝ → E4 × ℝ := fun p => (p.1, G p)
  have hHs : ContDiffAt ℝ ∞ H (U₀, L) := contDiffAt_fst.prodMk hGs
  have hHd : HasFDerivAt H (e : E4 × ℝ →L[ℝ] E4 × ℝ) (U₀, L) := hasFDerivAt_fst.prodMk hGd
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set inv := hHs.localInverse hHd hn
  have hH0 : H (U₀, L) = (U₀, 0) := Prod.ext rfl hG
  have hinv0 : inv (U₀, 0) = (U₀, L) := hH0 ▸ hHs.localInverse_apply_image hHd hn
  have hinvs : ContDiffAt ℝ ∞ inv (U₀, 0) := hH0 ▸ hHs.to_localInverse hHd hn
  refine ⟨fun U => (inv (U, 0)).2, contDiffAt_snd.comp U₀
    (hinvs.comp U₀ (contDiffAt_id.prodMk contDiffAt_const)), ?_⟩
  -- a box on which the equation increases along the meridians
  have hcont : ContinuousAt (fun p => fderiv ℝ G p (0, 1)) (U₀, L) :=
    ((hGs.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply continuousAt_const)
  have hbox : ∀ᶠ p in 𝓝 (U₀, L), (InSide χ (rayVec p.1 p.2) ↔ G p ≤ 0) ∧
      0 < fderiv ℝ G p (0, 1) ∧ DifferentiableAt ℝ G p ∧ 0 < p.2 := by
    have hdiff : ∀ᶠ p in 𝓝 (U₀, L), DifferentiableAt ℝ G p := by
      filter_upwards [(hGs.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)]
        with p hp
      exact hp.differentiableAt (by simp)
    filter_upwards [hiff, hcont.eventually (lt_mem_nhds (hD1.symm ▸ hk)), hdiff,
      continuousAt_snd.eventually (lt_mem_nhds hL0)] with p h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hbox
  have hrinv : ∀ᶠ y in 𝓝 (U₀, (0 : ℝ)), H (inv y) = y := by
    have := (hHs.hasStrictFDerivAt' hHd hn).eventually_right_inverse
    rw [hH0] at this
    exact this
  have htend : Tendsto (fun U : E4 => (U, (0 : ℝ))) (𝓝 U₀) (𝓝 (U₀, 0)) :=
    (continuous_id.prodMk continuous_const).tendsto U₀
  filter_upwards [htend.eventually hrinv,
    ((show Tendsto (fun U => inv (U, 0)) (𝓝 U₀) (𝓝 (U₀, L)) from
      hinv0 ▸ hinvs.continuousAt.tendsto.comp htend).eventually (Metric.ball_mem_nhds _ hδ)),
    Metric.ball_mem_nhds U₀ hδ] with U h1 h2 h3 hU
  have hfst : (inv (U, 0)).1 = U := congrArg Prod.fst h1
  have hG0 : G (inv (U, 0)) = 0 := congrArg Prod.snd h1
  set l := (inv (U, 0)).2
  have hpl : inv (U, 0) = (U, l) := Prod.ext hfst rfl
  simp only [hpl, Prod.dist_eq, max_lt_iff] at h2 hG0
  have hl := hball (y := (U, l)) (by rw [Prod.dist_eq]; exact max_lt h2.1 h2.2)
  obtain ⟨-, hiffU⟩ := inSide_rayVec_iff hs ha h0 hχ hU
  have hle : l ≤ crossing χ U := (hiffU l hl.2.2.2).1 (hl.1.2 hG0.le)
  refine hle.antisymm (le_of_not_gt fun hgt => ?_)
  -- beyond the root the equation is positive
  have hI : ∀ t ∈ Metric.ball L δ, dist (U, t) (U₀, L) < δ := fun t ht => by
    rw [Prod.dist_eq]; exact max_lt h2.1 ht
  have hmono : StrictMonoOn (fun t => G (U, t)) (Metric.ball L δ) := by
    have hderiv : ∀ t ∈ Metric.ball L δ,
        HasDerivAt (fun t => G (U, t)) (fderiv ℝ G (U, t) (0, 1)) t := fun t ht =>
      (hball (hI t ht)).2.2.1.hasFDerivAt.comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_const t U) (hasDerivAt_id t))
    refine strictMonoOn_of_deriv_pos (convex_ball _ _)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [(hderiv t (interior_subset ht)).deriv]
    exact (hball (hI t (interior_subset ht))).2.1
  obtain ⟨t, ht1, ht2⟩ : ∃ t ∈ Metric.ball L δ, l < t ∧ t < crossing χ U := by
    obtain ⟨t, ht⟩ := ((Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds h2.2) (fun t ht =>
        ht) :
        ∀ᶠ t in 𝓝 l, t ∈ Metric.ball L δ).filter_mono
      nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsGT hgt)).exists (f := 𝓝[>] l)
    exact ⟨t, ht.1, ht.2.1, ht.2.2⟩
  have h4 := hball (hI t ht1)
  have h5 := h4.1.1 ((hiffU t h4.2.2.2).2 ht2.2.le)
  have h6 := hmono h2.2 ht1 ht2.1
  simp only at h6
  linarith

end Manifold3.HemisphereTube
