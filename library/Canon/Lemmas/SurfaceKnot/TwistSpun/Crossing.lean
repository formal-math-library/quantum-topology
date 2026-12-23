/-
The crossings of the turning long trefoil.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.Sheet

/-!
# Crossings of the turning trefoil

Two points that are seen as one after the turn by `φ` lie in one plane orthogonal to the axis, and
`φ` is then the direction of their chord.  Three are seen as one only in the planes where the
cubic is `±1`, and then the three normals are independent, with a determinant that is a multiple
of the Vandermonde product of the three parameters.

## Main results

* `SurfaceKnot.TwistSpun.chord_of_turnedY_eq`: the direction of the chord;
* `SurfaceKnot.TwistSpun.eq_of_branch`: a branch point is alone;
* `SurfaceKnot.TwistSpun.triple_condition`, `SurfaceKnot.TwistSpun.det_triple`: triple points.
-/

noncomputable section

open Real Set Filter
open scoped ContDiff Topology

namespace SurfaceKnot.TwistSpun

theorem deriv_trefoil_eq {t : ℝ} (h : |t| ≤ 2) :
    deriv trefoilX t = 3 * t ^ 2 - 3 ∧ deriv trefoilY t = 4 * t ^ 3 - 8 * t ∧
      deriv trefoilZ t = 5 * t ^ 4 - 10 := by
  have : |t| < 9 / 4 := by linarith
  exact ⟨(hasDerivAt_trefoilX this).deriv, (hasDerivAt_trefoilY this).deriv,
    (hasDerivAt_trefoilZ this).deriv⟩

theorem eq_one_or_of_deriv_trefoilX_eq_zero {t : ℝ} (h : deriv trefoilX t = 0) :
    t = 1 ∨ t = -1 := by
  rcases le_or_gt 2 |t| with h2 | h2
  · exact absurd h (deriv_trefoilX_pos h2).ne'
  · rw [(deriv_trefoil_eq h2.le).1] at h
    exact sq_eq_one_iff.1 (by linarith)

/-- Two turned points with the same two seen coordinates and the same height are equal. -/
theorem eq_of_turned_eq {φ s t : ℝ} (hX : trefoilX s = trefoilX t)
    (hY : turnedY φ s = turnedY φ t) (hZ : turnedZ φ s = turnedZ φ t) : s = t := by
  refine injective_trefoil ?_
  simp only [turnedY, turnedZ] at hY hZ
  simp only [Prod.mk.injEq, hX, true_and]
  have e := sin_sq_add_cos_sq φ
  constructor
  · linear_combination cos φ * hY - sin φ * hZ - (trefoilY s - trefoilY t) * e
  · linear_combination sin φ * hY + cos φ * hZ - (trefoilZ s - trefoilZ t) * e

/-- Two different points seen as one lie in one plane, and the angle is that of their chord. -/
theorem chord_of_turnedY_eq {φ s t : ℝ} (hne : s ≠ t) (hX : trefoilX s = trefoilX t)
    (hY : turnedY φ s = turnedY φ t) :
    |s| ≤ 2 ∧ |t| ≤ 2 ∧ s ^ 2 + s * t + t ^ 2 = 3 ∧
      cos φ * chordP (-t - s) = sin φ * chordQ (-t - s) := by
  obtain ⟨hs, ht, hc⟩ := (eq_or_of_trefoilX_eq hX).resolve_left hne
  have hq : s ^ 2 + s * t + t ^ 2 = 3 := by
    have := cubic_sub s t
    rw [hc, sub_self] at this
    linarith [(mul_eq_zero.1 this.symm).resolve_left (sub_ne_zero.2 hne)]
  have h1 := trefoilY_sub (s := s) (t := t) (by linarith) (by linarith) hq
  have h2 := trefoilZ_sub (s := s) (t := t) (by linarith) (by linarith) hq
  refine ⟨hs, ht, hq, mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm hne)) ?_⟩
  simp only [turnedY] at hY
  linear_combination -hY - cos φ * h1 - sin φ * h2

/-- A point at which the projection is no immersion is alone over its image. -/
theorem eq_of_branch {φ s t : ℝ} (hX' : deriv trefoilX s = 0) (hH : turnedSlope φ s = 0)
    (hX : trefoilX s = trefoilX t) (hY : turnedY φ s = turnedY φ t) : s = t := by
  by_contra hne
  obtain ⟨hs, ht, hq, hch⟩ := chord_of_turnedY_eq hne hX hY
  obtain ⟨-, hY', hZ'⟩ := deriv_trefoil_eq hs
  rw [turnedSlope, hY', hZ'] at hH
  have hnum : cos φ = 0 ∧ sin φ = 0 := by
    rcases eq_one_or_of_deriv_trefoilX_eq_zero hX' with rfl | rfl
    · have ht' : t = -2 := by
        have : (t - 1) * (t + 2) = 0 := by linarith
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 fun h => hne h.symm))
      subst ht'
      norm_num [chordP, chordQ] at hch hH
      constructor <;> linarith
    · have ht' : t = 2 := by
        have : (t + 1) * (t - 2) = 0 := by linarith
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left fun h => hne (by linarith))
      subst ht'
      norm_num [chordP, chordQ] at hch hH
      constructor <;> linarith
  have := sin_sq_add_cos_sq φ
  rw [hnum.1, hnum.2] at this
  norm_num at this

/-- Three different points seen as one lie in a plane where the cubic is `±1`, and the angle is
then `±π / 4` modulo `π` accordingly. -/
theorem triple_condition {φ r s t : ℝ} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hX : trefoilX r = trefoilX s) (hX' : trefoilX r = trefoilX t)
    (hY : turnedY φ r = turnedY φ s) (hY' : turnedY φ r = turnedY φ t) :
    |r| ≤ 2 ∧ |s| ≤ 2 ∧ |t| ≤ 2 ∧ r + s + t = 0 ∧ cubic s = cubic r ∧ cubic t = cubic r ∧
      cubic r ^ 2 = 1 ∧ sin φ = cubic r * cos φ := by
  obtain ⟨hr, hs, hq, h1⟩ := chord_of_turnedY_eq hrs hX hY
  obtain ⟨-, ht, hq', h2⟩ := chord_of_turnedY_eq hrt hX' hY'
  have hsum : r + s + t = 0 := by
    have : (s - t) * (r + s + t) = 0 := by linear_combination hq - hq'
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hst)
  have hcs : cubic s = cubic r := by
    have := cubic_sub r s
    rw [hq, sub_self, mul_zero] at this
    linarith
  have hct : cubic t = cubic r := by
    have := cubic_sub r t
    rw [hq', sub_self, mul_zero] at this
    linarith
  rw [show -s - r = t by linarith, chordP_eq, chordQ_eq, hct] at h1
  rw [show -t - r = s by linarith, chordP_eq, chordQ_eq, hcs] at h2
  set C := cubic r
  have hC : C ^ 2 = 1 := by
    have hc : cos φ * ((s - t) * (1 - C ^ 2)) = 0 := by
      linear_combination (C * t + 1) * h2 - (C * s + 1) * h1
    have hsn : sin φ * ((s - t) * (1 - C ^ 2)) = 0 := by
      linear_combination (C + t) * h2 - (C + s) * h1
    have : (s - t) * (1 - C ^ 2) = 0 := by
      linear_combination cos φ * hc + sin φ * hsn -
        (s - t) * (1 - C ^ 2) * sin_sq_add_cos_sq φ
    linarith [(mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hst)]
  refine ⟨hr, hs, ht, hsum, hcs, hct, hC, ?_⟩
  have e1 : (1 + C * t) * (sin φ - C * cos φ) = 0 := by linear_combination -h1 - t * cos φ * hC
  have e2 : (1 + C * s) * (sin φ - C * cos φ) = 0 := by linear_combination -h2 - s * cos φ * hC
  rcases mul_eq_zero.1 e1 with a | a
  · rcases mul_eq_zero.1 e2 with b | b
    · exact absurd (by linear_combination C * b - C * a - (s - t) * hC : s = t) hst
    · linarith
  · linarith

/-- The determinant of the ingredients of the normals at three points of a plane where the cubic
is `±1`. -/
theorem det_triple {φ C : ℝ} (u : Fin 3 → ℝ) (hu : ∀ i, |u i| ≤ 2) (hc : ∀ i, cubic (u i) = C)
    (hC : C ^ 2 = 1) (hφ : sin φ = C * cos φ) :
    (Matrix.of fun i => ![turnedSlope φ (u i), deriv trefoilX (u i),
      deriv trefoilX (u i) * turnedZ φ (u i)]).det =
      cos φ ^ 2 * C * 324 * ((u 1 - u 0) * (u 2 - u 0) * (u 2 - u 1)) := by
  have key : ∀ i, turnedSlope φ (u i) = cos φ * (15 * C * u i ^ 2 + 9 * u i - 6 * C) ∧
      deriv trefoilX (u i) = 3 * u i ^ 2 - 3 ∧
      deriv trefoilX (u i) * turnedZ φ (u i) =
        cos φ * (21 * C * u i ^ 2 - 6 * u i - 15 * C) := fun i => by
    obtain ⟨eX, eY, eZ⟩ := deriv_trefoil_eq (hu i)
    have hY := trefoilY_eq (show |u i| ≤ 9 / 4 by linarith [hu i])
    have hZ := trefoilZ_eq (show |u i| ≤ 9 / 4 by linarith [hu i])
    have h := hc i
    generalize u i = x at eX eY eZ hY hZ h ⊢
    simp only [cubic] at h
    refine ⟨?_, eX, ?_⟩
    · rw [turnedSlope, eY, eZ, hφ]
      linear_combination (cos φ * (4 + 5 * C * x)) * h + cos φ * 5 * x * hC
    · rw [turnedZ, eX, hY, hZ, hφ]
      have e1 : x ^ 4 - 4 * x ^ 2 = -x ^ 2 + C * x := by linear_combination x * h
      have e2 : x ^ 5 - 10 * x = C * x ^ 2 - x + 3 * C := by
        linear_combination (x ^ 2 + 3) * h
      rw [e1, e2]
      linear_combination (cos φ * 3 * (2 * C * x - 2)) * h +
        cos φ * (3 * (2 * x - x * (x ^ 2 - 1))) * hC
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [(key 0).1, (key 1).1, (key 2).1, (key 0).2.2, (key 1).2.2, (key 2).2.2, (key 0).2.1,
    (key 1).2.1, (key 2).2.1]
  ring

/-- The rate of change of the height along the arc. -/
def turnedRise (φ t : ℝ) : ℝ := -sin φ * deriv trefoilY t + cos φ * deriv trefoilZ t

theorem hasDerivAt_turnedZ_right (φ t : ℝ) :
    HasDerivAt (fun s => turnedZ φ s) (turnedRise φ t) t :=
  (((contDiff_trefoilY.differentiable (by simp) t).hasDerivAt.const_mul _).add
    ((contDiff_trefoilZ.differentiable (by simp) t).hasDerivAt.const_mul _)).congr_deriv
      (by simp [turnedRise])

/-- At a branch point the height changes along the arc and the first coordinate bends. -/
theorem branch_data {φ t : ℝ} (hX : deriv trefoilX t = 0) (hH : turnedSlope φ t = 0) :
    turnedRise φ t ≠ 0 ∧ deriv (deriv trefoilX) t = 6 * t ∧ t ≠ 0 := by
  have ht : |t| ≤ 2 := by
    rcases eq_one_or_of_deriv_trefoilX_eq_zero hX with rfl | rfl <;> norm_num
  have ht2 : |t| < 9 / 4 := by linarith
  have hne : t ≠ 0 := by
    rcases eq_one_or_of_deriv_trefoilX_eq_zero hX with rfl | rfl <;> norm_num
  refine ⟨fun h0 => ?_, ?_, hne⟩
  · obtain ⟨-, eY, eZ⟩ := deriv_trefoil_eq ht
    simp only [turnedSlope, turnedRise, eY, eZ] at hH h0
    have h1 : (4 * t ^ 3 - 8 * t) = 0 := by
      linear_combination cos φ * hH - sin φ * h0 - (4 * t ^ 3 - 8 * t) * sin_sq_add_cos_sq φ
    rcases eq_one_or_of_deriv_trefoilX_eq_zero hX with rfl | rfl <;> norm_num at h1
  · have hev : deriv trefoilX =ᶠ[𝓝 t] fun s => 3 * s ^ 2 - 3 := by
      filter_upwards [(continuous_abs.tendsto t).eventually (eventually_lt_nhds ht2)] with s hs
      exact (hasDerivAt_trefoilX hs).deriv
    rw [hev.deriv_eq, (((hasDerivAt_pow 2 t).const_mul 3).sub_const 3).deriv]
    push_cast
    ring

end SurfaceKnot.TwistSpun
