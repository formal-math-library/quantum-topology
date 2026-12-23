/-
The plane map that bends the strip between the bottom line and the top line of a box around a
point to the right of the box, so that the top line comes to lie on the level of the bottom line,
to its right and reversed.
-/
import Canon.Lemmas.Tangle.CollaredCurves
import Canon.Lemmas.Tangle.Reparam
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Tangle.Diagram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bending a strip of the plane

For a number `C` and a function `f` the map `TangleB.bendMap f C` of the plane `ℝ × ℝ` sends the
point at the distance `r = C - x` to the left of the centre line `x = C` and at the height `z` to
the point whose height is `smoothHump z + r * sin θ` and whose abscissa is the image under `f` of
`C - r * cos θ`, with the angle `θ = π * smoothStep z`.  Up to the height `1 / 3` it is the map
`(x, z) ↦ (f x, z)`, from the height `2 / 3` on it is `(x, z) ↦ (f (2 * C - x), 1 - z)`, and in
between the half plane to the left of the centre line is turned around the centre by half a turn.

## Main results

* `TangleB.exists_isIncrDiffeo_shift`: an increasing diffeomorphism of the line that is the
  identity up to `a` and a translation to the left by `d` from `a + 1 + d` on.
* `TangleB.bendMap_of_le`, `TangleB.bendMap_of_ge`: the map below the height `1 / 3` and above the
  height `2 / 3`.
* `TangleB.injOn_bendMap`: the map is injective on the half plane to the left of the centre line
  when `f` is injective.
* `TangleB.det2_fderiv_bendMap_pos`: it preserves the orientation there when `f` is an increasing
  diffeomorphism.
-/

open Set Filter
open scoped ContDiff Topology

namespace TangleB

open Curve

/-! ### A diffeomorphism of the line that closes a gap -/

/-- For `d ≥ 0` there is an increasing diffeomorphism of the line that is the identity up to `a`
and the translation by `-d` from `a + 1 + d` on. -/
theorem exists_isIncrDiffeo_shift (a : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ∃ f : ℝ → ℝ, IsIncrDiffeo f ∧ (∀ x, x ≤ a → f x = x) ∧ ∀ x, a + 1 + d ≤ x → f x = x - d := by
  have hab : a < a + 1 := by linarith
  set h : ℝ → ℝ := fun y => y + d * MonotoneInterpolation.switch a (a + 1) y with hh
  have hsm : ContDiff ℝ ∞ h :=
    contDiff_id.add (contDiff_const.mul (MonotoneInterpolation.contDiff_switch a (a + 1)))
  have hder : ∀ y, 0 < deriv h y := by
    intro y
    have hs : HasDerivAt (MonotoneInterpolation.switch a (a + 1))
        (deriv (MonotoneInterpolation.switch a (a + 1)) y) y :=
      (((MonotoneInterpolation.contDiff_switch a (a + 1)).differentiable (by simp)) y).hasDerivAt
    have h1 : HasDerivAt h (1 + d * deriv (MonotoneInterpolation.switch a (a + 1)) y) y :=
      (hasDerivAt_id y).add (hs.const_mul d)
    rw [h1.deriv]
    have := mul_nonneg hd (MonotoneInterpolation.deriv_switch_nonneg hab y)
    linarith
  have hsurj : Function.Surjective h := by
    refine Continuous.surjective hsm.continuous ?_ ?_
    · refine tendsto_atTop_mono (fun y => ?_) tendsto_id
      have := mul_nonneg hd (MonotoneInterpolation.switch_nonneg a (a + 1) y)
      show y ≤ y + d * MonotoneInterpolation.switch a (a + 1) y
      linarith
    · refine tendsto_atBot_mono (fun y => ?_) (tendsto_atBot_add_const_right atBot d tendsto_id)
      have := mul_le_mul_of_nonneg_left (MonotoneInterpolation.switch_le_one a (a + 1) y) hd
      show y + d * MonotoneInterpolation.switch a (a + 1) y ≤ y + d
      linarith
  have hdiff : IsIncrDiffeo h := ⟨hsm, hder, hsurj⟩
  refine ⟨Function.invFun h, hdiff.invFun, fun x hx => ?_, fun x hx => ?_⟩
  · have e : h x = x := by
      simp [hh, MonotoneInterpolation.switch_of_le hab hx]
    conv_lhs => rw [← e]
    exact hdiff.invFun_apply x
  · have e : h (x - d) = x := by
      simp [hh, MonotoneInterpolation.switch_of_ge hab (by linarith : a + 1 ≤ x - d)]
    conv_lhs => rw [← e]
    exact hdiff.invFun_apply (x - d)

/-! ### The bend -/

/-- The bend of the plane around the point `(C, 1 / 2)`, followed by the map `f` on the
abscissa: the point at the distance `r = C - x` to the left of the line `x = C` and at the height
`z` goes to the height `smoothHump z + r * sin θ` over the abscissa `f (C - r * cos θ)`, where
`θ = π * smoothStep z`. -/
noncomputable def bendMap (f : ℝ → ℝ) (C : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (f (C - (C - p.1) * Real.cos (Real.pi * smoothStep p.2)),
    smoothHump p.2 + (C - p.1) * Real.sin (Real.pi * smoothStep p.2))

/-- The bend is smooth when `f` is. -/
theorem contDiff_bendMap {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (C : ℝ) :
    ContDiff ℝ ∞ (bendMap f C) := by
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.pi * smoothStep p.2 :=
    contDiff_const.mul (smoothStep_contDiff.comp contDiff_snd)
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ => C - p.1 := contDiff_const.sub contDiff_fst
  exact (hf.comp (contDiff_const.sub (hr.mul (Real.contDiff_cos.comp hθ)))).prodMk
    ((smoothHump_contDiff.comp contDiff_snd).add (hr.mul (Real.contDiff_sin.comp hθ)))

/-- Up to the height `1 / 3` the bend is the map `(x, z) ↦ (f x, z)`. -/
theorem bendMap_of_le (f : ℝ → ℝ) (C : ℝ) {p : ℝ × ℝ} (hp : p.2 ≤ 1 / 3) :
    bendMap f C p = (f p.1, p.2) := by
  simp [bendMap, smoothStep_of_le hp, smoothHump_of_le hp]

/-- From the height `2 / 3` on the bend is the map `(x, z) ↦ (f (2 * C - x), 1 - z)`. -/
theorem bendMap_of_ge (f : ℝ → ℝ) (C : ℝ) {p : ℝ × ℝ} (hp : 2 / 3 ≤ p.2) :
    bendMap f C p = (f (2 * C - p.1), 1 - p.2) := by
  simp only [bendMap, smoothStep_of_ge hp, smoothHump_of_ge hp, mul_one, Real.cos_pi,
    Real.sin_pi, mul_zero, add_zero, mul_neg, sub_neg_eq_add]
  congr 2
  ring

/-! ### The angle of the bend -/

/-- The angle of the bend lies between `0` and `π`. -/
theorem bendAngle_mem (z : ℝ) :
    0 ≤ Real.pi * smoothStep z ∧ Real.pi * smoothStep z ≤ Real.pi := by
  have h0 := smoothStep_nonneg z
  have h1 := smoothStep_le_one z
  have hπ := Real.pi_pos
  exact ⟨mul_nonneg hπ.le h0, by nlinarith⟩

/-- The sine of the angle of the bend is not negative. -/
theorem sin_bendAngle_nonneg (z : ℝ) : 0 ≤ Real.sin (Real.pi * smoothStep z) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (bendAngle_mem z).1 (bendAngle_mem z).2

/-- Below the middle height the cosine of the angle of the bend is positive. -/
theorem cos_bendAngle_pos {z : ℝ} (hz : z < 1 / 2) : 0 < Real.cos (Real.pi * smoothStep z) := by
  have h0 := smoothStep_nonneg z
  have h1 := smoothStep_lt_half hz
  have hπ := Real.pi_pos
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · have := mul_nonneg hπ.le h0
    linarith
  · nlinarith

/-- At the middle height the angle of the bend is a right angle. -/
theorem cos_bendAngle_half : Real.cos (Real.pi * smoothStep (1 / 2)) = 0 := by
  rw [smoothStep_eq_half_iff.2 rfl, mul_one_div, Real.cos_pi_div_two]

/-- Above the middle height the cosine of the angle of the bend is negative. -/
theorem cos_bendAngle_neg {z : ℝ} (hz : 1 / 2 < z) : Real.cos (Real.pi * smoothStep z) < 0 := by
  have h0 := smoothStep_le_one z
  have h1 := half_lt_smoothStep hz
  have hπ := Real.pi_pos
  refine Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_
  · nlinarith
  · nlinarith

/-- The cosine of the angle of the bend is positive exactly below the middle height. -/
theorem cos_bendAngle_pos_iff {z : ℝ} : 0 < Real.cos (Real.pi * smoothStep z) ↔ z < 1 / 2 := by
  refine ⟨fun h => ?_, cos_bendAngle_pos⟩
  by_contra hz
  rcases (not_lt.1 hz).eq_or_lt with e | e
  · rw [← e, cos_bendAngle_half] at h
    exact lt_irrefl _ h
  · exact lt_asymm h (cos_bendAngle_neg e)

/-! ### The hump -/

/-- The hump at `z` is at least the smaller of the numbers `z` and `1 - z`. -/
theorem min_le_smoothHump (z : ℝ) : min z (1 - z) ≤ smoothHump z := by
  have a := smoothStep_nonneg z
  have b := smoothStep_le_one z
  rw [smoothHump_eq]
  rcases le_total z (1 - z) with h | h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith

/-- The difference of two values of the hump. -/
theorem smoothHump_sub (z z' : ℝ) :
    smoothHump z' - smoothHump z =
      (z' - z) * (1 - 2 * smoothStep z) + (1 - 2 * z') * (smoothStep z' - smoothStep z) := by
  unfold smoothHump
  ring

/-- The hump rises up to the middle height. -/
theorem smoothHump_le_of_le_half {z z' : ℝ} (h : z ≤ z') (hz' : z' ≤ 1 / 2) :
    smoothHump z ≤ smoothHump z' := by
  have e := smoothHump_sub z z'
  have a : smoothStep z ≤ 1 / 2 := by
    rcases (h.trans hz').eq_or_lt with e | e
    · exact (smoothStep_eq_half_iff.2 e).le
    · exact (smoothStep_lt_half e).le
  have b := smoothStep_monotone h
  have c : 0 ≤ (z' - z) * (1 - 2 * smoothStep z) := mul_nonneg (by linarith) (by linarith)
  have d : 0 ≤ (1 - 2 * z') * (smoothStep z' - smoothStep z) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- The hump falls from the middle height on. -/
theorem smoothHump_le_of_half_le {z z' : ℝ} (hz : 1 / 2 ≤ z) (h : z ≤ z') :
    smoothHump z' ≤ smoothHump z := by
  have e := smoothHump_sub z z'
  have a : 1 / 2 ≤ smoothStep z := by
    rcases hz.eq_or_lt with e | e
    · exact (smoothStep_eq_half_iff.2 e.symm).ge
    · exact (half_lt_smoothStep e).le
  have b := smoothStep_monotone h
  have c : (z' - z) * (1 - 2 * smoothStep z) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have d : (1 - 2 * z') * (smoothStep z' - smoothStep z) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

/-! ### Where the bend takes the half plane to the left of the centre line -/

/-- Before `f` is applied, the abscissa of the image of a point to the left of the centre line
lies between the abscissa `x` of the point and its mirror image `2 * C - x`. -/
theorem bend_abscissa_mem {C : ℝ} {p : ℝ × ℝ} (hp : p.1 ≤ C) :
    p.1 ≤ C - (C - p.1) * Real.cos (Real.pi * smoothStep p.2) ∧
      C - (C - p.1) * Real.cos (Real.pi * smoothStep p.2) ≤ 2 * C - p.1 := by
  have h1 := Real.cos_le_one (Real.pi * smoothStep p.2)
  have h2 := Real.neg_one_le_cos (Real.pi * smoothStep p.2)
  constructor <;> nlinarith

/-- The image of a point to the left of the centre line lies at least as high as the hump. -/
theorem smoothHump_le_bendMap_snd (f : ℝ → ℝ) {C : ℝ} {p : ℝ × ℝ} (hp : p.1 ≤ C) :
    smoothHump p.2 ≤ (bendMap f C p).2 := by
  have := mul_nonneg (sub_nonneg.2 hp) (sin_bendAngle_nonneg p.2)
  show smoothHump p.2 ≤ smoothHump p.2 + (C - p.1) * Real.sin (Real.pi * smoothStep p.2)
  linarith

/-- The image of a point to the left of the centre line lies at most at the height
`1 / 2 + (C - x)`. -/
theorem bendMap_snd_le (f : ℝ → ℝ) {C : ℝ} {p : ℝ × ℝ} (hp : p.1 ≤ C) :
    (bendMap f C p).2 ≤ 1 / 2 + (C - p.1) := by
  have h1 := Real.sin_le_one (Real.pi * smoothStep p.2)
  have h2 : smoothHump p.2 ≤ 1 / 2 := by
    rcases eq_or_ne p.2 (1 / 2) with e | e
    · rw [e]
      exact smoothHump_half.le
    · exact (smoothHump_lt_half e).le
  show smoothHump p.2 + (C - p.1) * Real.sin (Real.pi * smoothStep p.2) ≤ 1 / 2 + (C - p.1)
  nlinarith

/-! ### Injectivity -/

/-- Two points to the left of the centre line with the same image under the bend are equal; here
the first is not higher than the second. -/
theorem bendMap_eq_of_le {f : ℝ → ℝ} (hf : Function.Injective f) {C : ℝ} {p q : ℝ × ℝ}
    (hp : p.1 < C) (hq : q.1 < C) (hz : p.2 ≤ q.2) (h : bendMap f C p = bendMap f C q) :
    p = q := by
  have hX : (C - p.1) * Real.cos (Real.pi * smoothStep p.2) =
      (C - q.1) * Real.cos (Real.pi * smoothStep q.2) := by
    have := hf (congrArg Prod.fst h)
    linarith
  have hY : smoothHump p.2 + (C - p.1) * Real.sin (Real.pi * smoothStep p.2) =
      smoothHump q.2 + (C - q.1) * Real.sin (Real.pi * smoothStep q.2) := congrArg Prod.snd h
  have hr : 0 < C - p.1 := sub_pos.2 hp
  have hr' : 0 < C - q.1 := sub_pos.2 hq
  have hθ : Real.pi * smoothStep p.2 ≤ Real.pi * smoothStep q.2 :=
    mul_le_mul_of_nonneg_left (smoothStep_monotone hz) Real.pi_pos.le
  have hsin : 0 ≤ Real.sin (Real.pi * smoothStep q.2 - Real.pi * smoothStep p.2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hθ)
      (by linarith [(bendAngle_mem q.2).2, (bendAngle_mem p.2).1])
  have key : (smoothHump p.2 - smoothHump q.2) * Real.cos (Real.pi * smoothStep q.2) =
      (C - p.1) * Real.sin (Real.pi * smoothStep q.2 - Real.pi * smoothStep p.2) := by
    rw [Real.sin_sub]
    linear_combination Real.cos (Real.pi * smoothStep q.2) * hY -
      Real.sin (Real.pi * smoothStep q.2) * hX
  have hpos := mul_nonneg hr.le hsin
  -- the two points lie at the same height of the hump
  have hρ : smoothHump p.2 = smoothHump q.2 := by
    rcases lt_trichotomy p.2 (1 / 2) with hp2 | hp2 | hp2
    · have hc : 0 < Real.cos (Real.pi * smoothStep q.2) := by
        have h1 := mul_pos hr (cos_bendAngle_pos hp2)
        rw [hX] at h1
        exact (pos_iff_pos_of_mul_pos h1).1 hr'
      have hq2 : q.2 < 1 / 2 := cos_bendAngle_pos_iff.1 hc
      have hmono := smoothHump_le_of_le_half hz hq2.le
      have h0 : (smoothHump p.2 - smoothHump q.2) * Real.cos (Real.pi * smoothStep q.2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
      have h1 : (smoothHump p.2 - smoothHump q.2) * Real.cos (Real.pi * smoothStep q.2) = 0 :=
        le_antisymm h0 (key ▸ hpos)
      rcases mul_eq_zero.1 h1 with h2 | h2
      · linarith
      · exact absurd h2 hc.ne'
    · have hc : Real.cos (Real.pi * smoothStep q.2) = 0 := by
        rw [hp2, cos_bendAngle_half, mul_zero] at hX
        rcases mul_eq_zero.1 hX.symm with h1 | h1
        · exact absurd h1 hr'.ne'
        · exact h1
      have hq2 : q.2 = 1 / 2 := by
        rcases lt_trichotomy q.2 (1 / 2) with h1 | h1 | h1
        · exact absurd hc (cos_bendAngle_pos h1).ne'
        · exact h1
        · exact absurd hc (cos_bendAngle_neg h1).ne
      rw [hp2, hq2]
    · have hq2 : 1 / 2 < q.2 := lt_of_lt_of_le hp2 hz
      have hc := cos_bendAngle_neg hq2
      have hmono := smoothHump_le_of_half_le hp2.le hz
      have h0 : (smoothHump p.2 - smoothHump q.2) * Real.cos (Real.pi * smoothStep q.2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hc.le
      have h1 : (smoothHump p.2 - smoothHump q.2) * Real.cos (Real.pi * smoothStep q.2) = 0 :=
        le_antisymm h0 (key ▸ hpos)
      rcases mul_eq_zero.1 h1 with h2 | h2
      · linarith
      · exact absurd h2 hc.ne
  -- hence at the same distance from the centre and at the same angle
  have hY' : (C - p.1) * Real.sin (Real.pi * smoothStep p.2) =
      (C - q.1) * Real.sin (Real.pi * smoothStep q.2) := by linarith
  have hsq : (C - p.1) ^ 2 = (C - q.1) ^ 2 := by
    have e1 := Real.sin_sq_add_cos_sq (Real.pi * smoothStep p.2)
    have e2 := Real.sin_sq_add_cos_sq (Real.pi * smoothStep q.2)
    have e3 : (C - p.1) ^ 2 = ((C - p.1) * Real.sin (Real.pi * smoothStep p.2)) ^ 2 +
        ((C - p.1) * Real.cos (Real.pi * smoothStep p.2)) ^ 2 := by
      linear_combination (-(C - p.1) ^ 2) * e1
    have e4 : (C - q.1) ^ 2 = ((C - q.1) * Real.sin (Real.pi * smoothStep q.2)) ^ 2 +
        ((C - q.1) * Real.cos (Real.pi * smoothStep q.2)) ^ 2 := by
      linear_combination (-(C - q.1) ^ 2) * e2
    rw [e3, e4, hX, hY']
  have hrr : C - p.1 = C - q.1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
    · exact e
    · linarith
  have hcos : Real.cos (Real.pi * smoothStep p.2) = Real.cos (Real.pi * smoothStep q.2) := by
    rw [hrr] at hX
    exact mul_left_cancel₀ hr'.ne' hX
  have hang : Real.pi * smoothStep p.2 = Real.pi * smoothStep q.2 :=
    Real.injOn_cos ⟨(bendAngle_mem p.2).1, (bendAngle_mem p.2).2⟩
      ⟨(bendAngle_mem q.2).1, (bendAngle_mem q.2).2⟩ hcos
  have hS : smoothStep p.2 = smoothStep q.2 := mul_left_cancel₀ Real.pi_ne_zero hang
  exact Prod.ext (by linarith) (smoothStep_smoothHump_injective hS hρ)

/-- The bend is injective on the open half plane to the left of the centre line when `f` is
injective. -/
theorem injOn_bendMap {f : ℝ → ℝ} (hf : Function.Injective f) (C : ℝ) :
    InjOn (bendMap f C) {p | p.1 < C} := by
  intro p hp q hq h
  rcases le_total p.2 q.2 with hz | hz
  · exact bendMap_eq_of_le hf hp hq hz h
  · exact (bendMap_eq_of_le hf hq hp hz h.symm).symm

/-! ### The derivative -/

/-- The derivative of the bend along the horizontal direction. -/
theorem fderiv_bendMap_fst {f : ℝ → ℝ} (hf : IsIncrDiffeo f) (C : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (bendMap f C) p (1, 0) =
      (deriv f (C - (C - p.1) * Real.cos (Real.pi * smoothStep p.2)) *
          Real.cos (Real.pi * smoothStep p.2),
        -Real.sin (Real.pi * smoothStep p.2)) := by
  have hψ : HasFDerivAt (bendMap f C) (fderiv ℝ (bendMap f C) p) p :=
    ((contDiff_bendMap hf.contDiff C).differentiable (by simp) p).hasFDerivAt
  have hg : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hx : HasDerivAt (fun s => bendMap f C (s, p.2)) (fderiv ℝ (bendMap f C) p (1, 0)) p.1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p.2)) p.1 hψ hg
  have h1 : HasDerivAt (fun s : ℝ => C - (C - s) * Real.cos (Real.pi * smoothStep p.2))
      (Real.cos (Real.pi * smoothStep p.2)) p.1 := by
    have h := (((hasDerivAt_id p.1).const_sub C).mul_const
      (Real.cos (Real.pi * smoothStep p.2))).const_sub C
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ => f (C - (C - s) * Real.cos (Real.pi * smoothStep p.2)))
      (deriv f (C - (C - p.1) * Real.cos (Real.pi * smoothStep p.2)) *
        Real.cos (Real.pi * smoothStep p.2)) p.1 :=
    (hf.hasDerivAt _).comp p.1 h1
  have h3 : HasDerivAt
      (fun s : ℝ => smoothHump p.2 + (C - s) * Real.sin (Real.pi * smoothStep p.2))
      (-Real.sin (Real.pi * smoothStep p.2)) p.1 := by
    have h := (((hasDerivAt_id p.1).const_sub C).mul_const
      (Real.sin (Real.pi * smoothStep p.2))).const_add (smoothHump p.2)
    exact h.congr_deriv (by ring)
  exact hx.unique (h2.prodMk h3)

/-- The derivative of the bend along the vertical direction. -/
theorem fderiv_bendMap_snd {f : ℝ → ℝ} (hf : IsIncrDiffeo f) (C : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (bendMap f C) p (0, 1) =
      (deriv f (C - (C - p.1) * Real.cos (Real.pi * smoothStep p.2)) *
          ((C - p.1) * Real.sin (Real.pi * smoothStep p.2) *
            (Real.pi * deriv smoothStep p.2)),
        1 + ((-2) * smoothStep p.2 + (1 - 2 * p.2) * deriv smoothStep p.2) +
          (C - p.1) * Real.cos (Real.pi * smoothStep p.2) *
            (Real.pi * deriv smoothStep p.2)) := by
  have hψ : HasFDerivAt (bendMap f C) (fderiv ℝ (bendMap f C) p) p :=
    ((contDiff_bendMap hf.contDiff C).differentiable (by simp) p).hasFDerivAt
  have hg : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hz : HasDerivAt (fun s => bendMap f C (p.1, s)) (fderiv ℝ (bendMap f C) p (0, 1)) p.2 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (p.1, s)) p.2 hψ hg
  have hθ : HasDerivAt (fun s : ℝ => Real.pi * smoothStep s)
      (Real.pi * deriv smoothStep p.2) p.2 :=
    (smoothStep_differentiableAt p.2).hasDerivAt.const_mul Real.pi
  have h1 : HasDerivAt (fun s : ℝ => C - (C - p.1) * Real.cos (Real.pi * smoothStep s))
      ((C - p.1) * Real.sin (Real.pi * smoothStep p.2) * (Real.pi * deriv smoothStep p.2))
      p.2 := by
    have h := (hθ.cos.const_mul (C - p.1)).const_sub C
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ => f (C - (C - p.1) * Real.cos (Real.pi * smoothStep s)))
      (deriv f (C - (C - p.1) * Real.cos (Real.pi * smoothStep p.2)) *
        ((C - p.1) * Real.sin (Real.pi * smoothStep p.2) *
          (Real.pi * deriv smoothStep p.2))) p.2 :=
    (hf.hasDerivAt _).comp p.2 h1
  have h3 : HasDerivAt
      (fun s : ℝ => smoothHump s + (C - p.1) * Real.sin (Real.pi * smoothStep s))
      (1 + ((-2) * smoothStep p.2 + (1 - 2 * p.2) * deriv smoothStep p.2) +
        (C - p.1) * Real.cos (Real.pi * smoothStep p.2) * (Real.pi * deriv smoothStep p.2))
      p.2 := by
    have h := (smoothHump_hasDerivAt p.2).add (hθ.sin.const_mul (C - p.1))
    exact h.congr_deriv (by ring)
  exact hz.unique (h2.prodMk h3)

/-- The bend preserves the orientation of the open half plane to the left of the centre line
when `f` is an increasing diffeomorphism. -/
theorem det2_fderiv_bendMap_pos {f : ℝ → ℝ} (hf : IsIncrDiffeo f) {C : ℝ} {p : ℝ × ℝ}
    (hp : p.1 < C) :
    0 < det2 (fderiv ℝ (bendMap f C) p (1, 0)) (fderiv ℝ (bendMap f C) p (0, 1)) := by
  rw [fderiv_bendMap_fst hf, fderiv_bendMap_snd hf]
  have hr : 0 < C - p.1 := sub_pos.2 hp
  have hS' := deriv_smoothStep_nonneg p.2
  have hπ := Real.pi_pos
  have hf' := hf.deriv_pos (C - (C - p.1) * Real.cos (Real.pi * smoothStep p.2))
  have e1 := Real.sin_sq_add_cos_sq (Real.pi * smoothStep p.2)
  have e : det2 (deriv f (C - (C - p.1) * Real.cos (Real.pi * smoothStep p.2)) *
          Real.cos (Real.pi * smoothStep p.2), -Real.sin (Real.pi * smoothStep p.2))
      (deriv f (C - (C - p.1) * Real.cos (Real.pi * smoothStep p.2)) *
          ((C - p.1) * Real.sin (Real.pi * smoothStep p.2) *
            (Real.pi * deriv smoothStep p.2)),
        1 + ((-2) * smoothStep p.2 + (1 - 2 * p.2) * deriv smoothStep p.2) +
          (C - p.1) * Real.cos (Real.pi * smoothStep p.2) *
            (Real.pi * deriv smoothStep p.2)) =
      deriv f (C - (C - p.1) * Real.cos (Real.pi * smoothStep p.2)) *
        (Real.cos (Real.pi * smoothStep p.2) *
            (1 + ((-2) * smoothStep p.2 + (1 - 2 * p.2) * deriv smoothStep p.2)) +
          (C - p.1) * (Real.pi * deriv smoothStep p.2)) := by
    simp only [det2]
    linear_combination (deriv f (C - (C - p.1) * Real.cos (Real.pi * smoothStep p.2)) *
      ((C - p.1) * (Real.pi * deriv smoothStep p.2))) * e1
  rw [e]
  refine mul_pos hf' ?_
  have h2 : 0 ≤ (C - p.1) * (Real.pi * deriv smoothStep p.2) :=
    mul_nonneg hr.le (mul_nonneg hπ.le hS')
  rcases lt_trichotomy p.2 (1 / 2) with hz | hz | hz
  · have hc := cos_bendAngle_pos hz
    have hS := smoothStep_lt_half hz
    have h3 : 0 ≤ (1 - 2 * p.2) * deriv smoothStep p.2 := mul_nonneg (by linarith) hS'
    have h4 : 0 < Real.cos (Real.pi * smoothStep p.2) *
        (1 + ((-2) * smoothStep p.2 + (1 - 2 * p.2) * deriv smoothStep p.2)) :=
      mul_pos hc (by linarith)
    linarith
  · rw [hz, cos_bendAngle_half, smoothStep_hasDerivAt_half.deriv, ← hz, zero_mul, zero_add]
    exact mul_pos hr (mul_pos hπ (by norm_num))
  · have hc := cos_bendAngle_neg hz
    have hS := half_lt_smoothStep hz
    have h3 : (1 - 2 * p.2) * deriv smoothStep p.2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hS'
    have h4 : 0 < Real.cos (Real.pi * smoothStep p.2) *
        (1 + ((-2) * smoothStep p.2 + (1 - 2 * p.2) * deriv smoothStep p.2)) :=
      mul_pos_of_neg_of_neg hc (by linarith)
    linarith

end TangleB
