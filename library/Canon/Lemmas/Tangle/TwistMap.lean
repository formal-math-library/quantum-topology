/-
The half twist of space about a vertical axis, as a map of space.
-/
import Canon.Lemmas.Tangle.ClosureGeometry

/-!
# The half twist of space about a vertical axis

The half twist `TangleB.twistMap c ζ s` turns every horizontal plane about the vertical axis through
`(c, 0)`, by an angle that depends on the height and on the distance from the axis.  This file
collects what is true of the map itself, before any tangle is twisted.

## Main results

* `TangleB.twistProfile_of_le`, `TangleB.twistProfile_of_ge`, `TangleB.twistProfile_eq_half_iff`,
  `TangleB.twistProfile_hasDerivAt`: the share of the twist made at a height is `1` up to `ζ / 2`,
  `0` from `ζ` on, and `1 / 2` exactly at the height `3 ζ / 4`, where its slope is `-4 / ζ`.
* `TangleB.twistMap_of_ge`, `TangleB.twistMap_of_far`: the twist moves nothing from the height `ζ`
  on, nor at the distance `4 / 5` or more from the axis.
* `TangleB.twistMap_neg_twistMap`, `TangleB.twistMap_injective`: the twist with the opposite sign
  undoes the twist.
* `TangleB.contDiff_twistMap`, `TangleB.fderiv_twistMap_injective`: the twist is smooth, and its
  derivative at every point is injective.
* `TangleB.twistMap_left`, `TangleB.twistMap_right`: the images of the two vertical lines at the
  distance `1 / 2` from the axis in the plane `y = 0`.
* `TangleB.twistMap_mem_openBox`: the twist maps the open box into itself when the axis is at the
  distance `4 / 5` at least from its left and right faces.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {c ζ s : ℝ}

/-- Up to the height `ζ / 2` the whole twist is made. -/
theorem twistProfile_of_le (hζ : 0 < ζ) {z : ℝ} (h : z ≤ ζ / 2) : twistProfile ζ z = 1 := by
  have h1 : 2 * z / (3 * ζ) ≤ 1 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  simp [twistProfile, Curve.smoothStep_of_le h1]

/-- From the height `ζ` on nothing of the twist is made. -/
theorem twistProfile_of_ge (hζ : 0 < ζ) {z : ℝ} (h : ζ ≤ z) : twistProfile ζ z = 0 := by
  have h1 : 2 / 3 ≤ 2 * z / (3 * ζ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  simp [twistProfile, Curve.smoothStep_of_ge h1]

/-- The share of the twist made at a height is not negative. -/
theorem twistProfile_nonneg (ζ z : ℝ) : 0 ≤ twistProfile ζ z :=
  sub_nonneg.2 (Curve.smoothStep_le_one _)

/-- The share of the twist made at a height is at most `1`. -/
theorem twistProfile_le_one (ζ z : ℝ) : twistProfile ζ z ≤ 1 :=
  sub_le_self _ (Curve.smoothStep_nonneg _)

/-- Exactly one half of the twist is made at the height `3 ζ / 4`, and at no other height. -/
theorem twistProfile_eq_half_iff (hζ : 0 < ζ) {z : ℝ} :
    twistProfile ζ z = 1 / 2 ↔ z = 3 * ζ / 4 := by
  have h1 : twistProfile ζ z = 1 / 2 ↔ Curve.smoothStep (2 * z / (3 * ζ)) = 1 / 2 := by
    unfold twistProfile
    constructor <;> intro h <;> linarith
  rw [h1, Curve.smoothStep_eq_half_iff, div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- At the height `3 ζ / 4` the share of the twist decreases with the slope `-4 / ζ`. -/
theorem twistProfile_hasDerivAt (hζ : 0 < ζ) :
    HasDerivAt (twistProfile ζ) (-4 / ζ) (3 * ζ / 4) := by
  have h1 : HasDerivAt (fun z : ℝ => 2 * z / (3 * ζ)) (2 / (3 * ζ)) (3 * ζ / 4) := by
    simpa using ((hasDerivAt_id (3 * ζ / 4)).const_mul 2).div_const (3 * ζ)
  have h2 : 2 * (3 * ζ / 4) / (3 * ζ) = 1 / 2 := by
    field_simp
    norm_num
  have h3 : HasDerivAt Curve.smoothStep 6 (2 * (3 * ζ / 4) / (3 * ζ)) := by
    rw [h2]
    exact Curve.smoothStep_hasDerivAt_half
  have h4 := (h3.comp (3 * ζ / 4) h1).const_sub 1
  have h5 : -4 / ζ = -(6 * (2 / (3 * ζ))) := by
    field_simp
    ring
  rw [h5]
  exact h4

/-- Up to the distance `3 / 5` from the axis the whole twist is made. -/
theorem twistRadial_of_le {r : ℝ} (h : r ≤ 9 / 25) : twistRadial r = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

/-- From the distance `4 / 5` from the axis on nothing of the twist is made. -/
theorem twistRadial_of_ge {r : ℝ} (h : 16 / 25 ≤ r) : twistRadial r = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

/-- The twist keeps the height of every point. -/
theorem twistMap_snd_snd (c ζ s : ℝ) (p : ℝ × ℝ × ℝ) : (twistMap c ζ s p).2.2 = p.2.2 := rfl

/-- A point at which the angle of the twist vanishes is not moved. -/
theorem twistMap_of_twistAngle_eq_zero {p : ℝ × ℝ × ℝ} (h : twistAngle c ζ s p = 0) :
    twistMap c ζ s p = p := by
  simp [twistMap, h]

/-- The twist does not move the points of height `ζ` or more. -/
theorem twistMap_of_ge (hζ : 0 < ζ) (c s : ℝ) {p : ℝ × ℝ × ℝ} (h : ζ ≤ p.2.2) :
    twistMap c ζ s p = p :=
  twistMap_of_twistAngle_eq_zero (by simp [twistAngle, twistProfile_of_ge hζ h])

/-- The twist does not move the points at the distance `4 / 5` or more from the axis. -/
theorem twistMap_of_far (c ζ s : ℝ) {p : ℝ × ℝ × ℝ}
    (h : 16 / 25 ≤ (p.1 - c) ^ 2 + p.2.1 ^ 2) : twistMap c ζ s p = p :=
  twistMap_of_twistAngle_eq_zero (by simp [twistAngle, twistRadial_of_ge h])

/-- The twist keeps the distance of every point from the axis. -/
theorem twistMap_radius (c ζ s : ℝ) (p : ℝ × ℝ × ℝ) :
    ((twistMap c ζ s p).1 - c) ^ 2 + (twistMap c ζ s p).2.1 ^ 2 =
      (p.1 - c) ^ 2 + p.2.1 ^ 2 := by
  simp only [twistMap]
  linear_combination ((p.1 - c) ^ 2 + p.2.1 ^ 2) * Real.cos_sq_add_sin_sq (twistAngle c ζ s p)

/-- At the image of a point the twist with the opposite sign turns by the opposite angle. -/
theorem twistAngle_neg_twistMap (c ζ s : ℝ) (p : ℝ × ℝ × ℝ) :
    twistAngle c ζ (-s) (twistMap c ζ s p) = -twistAngle c ζ s p := by
  simp only [twistAngle, twistMap_radius, twistMap_snd_snd]
  ring

/-- The twist with the opposite sign undoes the twist. -/
theorem twistMap_neg_twistMap (c ζ s : ℝ) (p : ℝ × ℝ × ℝ) :
    twistMap c ζ (-s) (twistMap c ζ s p) = p := by
  have h := twistAngle_neg_twistMap c ζ s p
  have hcs := Real.cos_sq_add_sin_sq (twistAngle c ζ s p)
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change c + ((twistMap c ζ s p).1 - c) * Real.cos (twistAngle c ζ (-s) (twistMap c ζ s p)) -
      (twistMap c ζ s p).2.1 * Real.sin (twistAngle c ζ (-s) (twistMap c ζ s p)) = p.1
    rw [h, Real.cos_neg, Real.sin_neg]
    simp only [twistMap]
    linear_combination (p.1 - c) * hcs
  · change ((twistMap c ζ s p).1 - c) * Real.sin (twistAngle c ζ (-s) (twistMap c ζ s p)) +
      (twistMap c ζ s p).2.1 * Real.cos (twistAngle c ζ (-s) (twistMap c ζ s p)) = p.2.1
    rw [h, Real.cos_neg, Real.sin_neg]
    simp only [twistMap]
    linear_combination p.2.1 * hcs

/-- The twist is injective. -/
theorem twistMap_injective (c ζ s : ℝ) : Function.Injective (twistMap c ζ s) :=
  Function.LeftInverse.injective (twistMap_neg_twistMap c ζ s)

/-- The share of the twist made at a height depends smoothly on the height. -/
theorem contDiff_twistProfile (ζ : ℝ) : ContDiff ℝ ∞ (twistProfile ζ) :=
  contDiff_const.sub
    (Curve.smoothStep_contDiff.comp ((contDiff_const.mul contDiff_id).div_const _))

/-- The share of the twist made at a squared distance from the axis depends smoothly on it. -/
theorem contDiff_twistRadial : ContDiff ℝ ∞ twistRadial :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul contDiff_id)).div_const _)

/-- The angle of the twist depends smoothly on the point. -/
theorem contDiff_twistAngle (c ζ s : ℝ) : ContDiff ℝ ∞ (twistAngle c ζ s) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 := contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  exact (contDiff_const.mul ((contDiff_twistProfile ζ).comp h3)).mul
    (contDiff_twistRadial.comp (((h1.sub contDiff_const).pow 2).add (h2.pow 2)))

/-- The twist is a smooth map of space. -/
theorem contDiff_twistMap (c ζ s : ℝ) : ContDiff ℝ ∞ (twistMap c ζ s) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 := contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hc := Real.contDiff_cos.comp (contDiff_twistAngle c ζ s)
  have hs := Real.contDiff_sin.comp (contDiff_twistAngle c ζ s)
  exact (((contDiff_const.add ((h1.sub contDiff_const).mul hc)).sub (h2.mul hs)).prodMk
    ((((h1.sub contDiff_const).mul hs).add (h2.mul hc)).prodMk h3))

/-- The derivative of the twist at a point is injective. -/
theorem fderiv_twistMap_injective (c ζ s : ℝ) (p v : ℝ × ℝ × ℝ)
    (h : fderiv ℝ (twistMap c ζ s) p v = 0) : v = 0 := by
  have hd : ∀ (s : ℝ) (q : ℝ × ℝ × ℝ), DifferentiableAt ℝ (twistMap c ζ s) q := fun s q =>
    ((contDiff_twistMap c ζ s).differentiable (by simp)).differentiableAt
  have hcomp : twistMap c ζ (-s) ∘ twistMap c ζ s = id := funext (twistMap_neg_twistMap c ζ s)
  have h1 := fderiv_comp p (hd (-s) (twistMap c ζ s p)) (hd s p)
  rw [hcomp, fderiv_id] at h1
  have h2 := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) => L v) h1
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, h, map_zero] at h2
  exact h2

/-- At the points of height `ζ` or more the derivative of the twist is the identity. -/
theorem fderiv_twistMap_of_ge (hζ : 0 < ζ) (c s : ℝ) {p : ℝ × ℝ × ℝ} (h : ζ ≤ p.2.2) :
    fderiv ℝ (twistMap c ζ s) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
  have hclosed : IsClosed {q : ℝ × ℝ × ℝ |
      fderiv ℝ (twistMap c ζ s) q = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)} :=
    isClosed_eq ((contDiff_twistMap c ζ s).continuous_fderiv (by simp)) continuous_const
  have hopen : ∀ q : ℝ × ℝ × ℝ, ζ < q.2.2 →
      fderiv ℝ (twistMap c ζ s) q = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
    intro q hq
    have ho : IsOpen {q : ℝ × ℝ × ℝ | ζ < q.2.2} :=
      isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
    have he : twistMap c ζ s =ᶠ[nhds q] id :=
      Filter.eventually_of_mem (ho.mem_nhds hq) fun r hr => twistMap_of_ge hζ c s (le_of_lt hr)
    rw [he.fderiv_eq, fderiv_id]
  have hlim : Filter.Tendsto (fun n : ℕ => (p.1, p.2.1, p.2.2 + 1 / ((n : ℝ) + 1)))
      Filter.atTop (nhds (p.1, p.2.1, p.2.2 + 0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat))
  rw [add_zero] at hlim
  exact hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n =>
    hopen _ (lt_of_le_of_lt h (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)))

/-- The line on the left of the axis, at the distance `1 / 2` in the plane `y = 0`, is turned
about the axis by the angle of the height. -/
theorem twistMap_left (c ζ s z : ℝ) :
    twistMap c ζ s (c - 1 / 2, 0, z) =
      (c - Real.cos (s * Real.pi * twistProfile ζ z) / 2,
        -Real.sin (s * Real.pi * twistProfile ζ z) / 2, z) := by
  have hr : twistRadial ((c - 1 / 2 - c) ^ 2 + (0 : ℝ) ^ 2) = 1 := twistRadial_of_le (by norm_num)
  have ha : twistAngle c ζ s (c - 1 / 2, 0, z) = s * Real.pi * twistProfile ζ z := by
    simp only [twistAngle, hr, mul_one]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only [twistMap, ha]
    ring
  · simp only [twistMap, ha]
    ring

/-- The line on the right of the axis, at the distance `1 / 2` in the plane `y = 0`, is turned
about the axis by the angle of the height. -/
theorem twistMap_right (c ζ s z : ℝ) :
    twistMap c ζ s (c + 1 / 2, 0, z) =
      (c + Real.cos (s * Real.pi * twistProfile ζ z) / 2,
        Real.sin (s * Real.pi * twistProfile ζ z) / 2, z) := by
  have hr : twistRadial ((c + 1 / 2 - c) ^ 2 + (0 : ℝ) ^ 2) = 1 := twistRadial_of_le (by norm_num)
  have ha : twistAngle c ζ s (c + 1 / 2, 0, z) = s * Real.pi * twistProfile ζ z := by
    simp only [twistAngle, hr, mul_one]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only [twistMap, ha]
    ring
  · simp only [twistMap, ha]
    ring

/-- The twist maps the open box into itself, when its axis is at the distance `4 / 5` at least
from the left and the right face. -/
theorem twistMap_mem_openBox {w h : ℝ} (hc : 4 / 5 ≤ c) (hw : c + 4 / 5 ≤ w) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ openBox w h) : twistMap c ζ s p ∈ openBox w h := by
  by_cases hfar : 16 / 25 ≤ (p.1 - c) ^ 2 + p.2.1 ^ 2
  · rw [twistMap_of_far c ζ s hfar]
    exact hp
  · have hr := twistMap_radius c ζ s p
    have hlt : ((twistMap c ζ s p).1 - c) ^ 2 + (twistMap c ζ s p).2.1 ^ 2 < 16 / 25 := by
      rw [hr]
      exact not_le.1 hfar
    have hx : |(twistMap c ζ s p).1 - c| < 4 / 5 := by
      refine abs_lt_of_sq_lt_sq' ?_ (by norm_num) |>.elim fun h1 h2 => abs_lt.2 ⟨h1, h2⟩
      nlinarith [sq_nonneg (twistMap c ζ s p).2.1]
    have hy : |(twistMap c ζ s p).2.1| < 4 / 5 := by
      refine abs_lt_of_sq_lt_sq' ?_ (by norm_num) |>.elim fun h1 h2 => abs_lt.2 ⟨h1, h2⟩
      nlinarith [sq_nonneg ((twistMap c ζ s p).1 - c)]
    rw [abs_lt] at hx hy
    obtain ⟨-, -, -, -, h5, h6⟩ := hp
    exact ⟨by linarith, by linarith, by linarith, by linarith, h5, h6⟩

end TangleB
