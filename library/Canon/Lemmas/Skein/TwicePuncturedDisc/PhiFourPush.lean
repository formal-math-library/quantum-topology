/-
The push of the twice-punctured disc away from the places where the curve `Φ₄` passes its walls.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PolarLoop
import Canon.Lemmas.Skein.TwicePuncturedDisc.StripPush

/-!
# The push of the plane for the curve `Φ₄`

The curve `Φ₄` on the boundary of the thickened twice-punctured disc passes from the upper face
to the lower face along the wall of the right hole at the point `(1, 0)` and along the outer
wall at the point `(-4, 0)`.  To insert the curve next to a link, the link is first pushed away
from these two places: the points next to `(1, 0)` to the left and the points next to `(-4, 0)`
to the right, inside the strip `|y| < 3 / 4`.

## Main definitions and results

* `Skein.TwicePuncturedDisc.phiFourProfile`: the reparametrisation of the first coordinate, the
  push to the left at `1 / 2` after the push to the right at `-7 / 2`.
* `Skein.TwicePuncturedDisc.stripPush_phiFourProfile_mem`: the pushes preserve the interior of
  the twice-punctured disc.
* `Skein.TwicePuncturedDisc.stripPush_phiFourProfile_notMem`: the pushed disc misses the points
  `(x, y)` with `|y| ≤ 5 / 8` and `3 / 4 ≤ x < 2` or `x ≤ -15 / 4`.
-/

open scoped ContDiff
open Set Real TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-- The reparametrisation of the first coordinate for the curve `Φ₄`: the push to the right at
`-7 / 2` followed by the push to the left at `1 / 2`. -/
def phiFourProfile (x : ℝ) : ℝ := pushLeft (1 / 2) (pushRight (-7 / 2) x)

/-- On the right of `-7 / 2` the profile is the push to the left at `1 / 2`. -/
theorem phiFourProfile_of_ge {x : ℝ} (h : -7 / 2 ≤ x) : phiFourProfile x = pushLeft (1 / 2) x := by
  unfold phiFourProfile
  rw [pushRight_of_ge h]

/-- On the left of `-7 / 2` the profile is the push to the right at `-7 / 2`. -/
theorem phiFourProfile_of_le {x : ℝ} (h : x ≤ -7 / 2) :
    phiFourProfile x = pushRight (-7 / 2) x := by
  unfold phiFourProfile
  rcases eq_or_lt_of_le h with rfl | h'
  · rw [pushRight_of_ge le_rfl, pushLeft_of_le (by norm_num)]
  · exact pushLeft_of_le (by linarith [pushRight_lt h'])

/-- The profile fixes the points of `[-7 / 2, 1 / 2]`. -/
theorem phiFourProfile_of_mem {x : ℝ} (h : x ∈ Icc (-7 / 2 : ℝ) (1 / 2)) :
    phiFourProfile x = x := by
  rw [phiFourProfile_of_ge h.1, pushLeft_of_le h.2]

/-- The profile is smooth. -/
theorem contDiff_phiFourProfile : ContDiff ℝ ∞ phiFourProfile :=
  (contDiff_pushLeft _).comp (contDiff_pushRight _)

/-- The profile has positive derivative. -/
theorem deriv_phiFourProfile_pos (x : ℝ) : 0 < deriv phiFourProfile x :=
  Collar.deriv_comp_pos ((contDiff_pushLeft _).differentiable (by simp))
    ((contDiff_pushRight _).differentiable (by simp)) (deriv_pushLeft_pos _)
    (deriv_pushRight_pos _) x

/-- The profile is strictly increasing. -/
theorem strictMono_phiFourProfile : StrictMono phiFourProfile :=
  strictMono_of_deriv_pos deriv_phiFourProfile_pos

/-- The pushes of the plane by the profile, with parameter in `[0, 1]`, map the interior of the
twice-punctured disc into itself. -/
theorem stripPush_phiFourProfile_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Opens.interior twicePuncturedDisc) :
    stripPush phiFourProfile (u, p) ∈ Opens.interior twicePuncturedDisc := by
  rcases le_or_gt (3 / 4) |p 1| with hy | hy
  · rwa [stripPush_of_le_abs _ _ hy]
  rw [← euclidean_two_eta p] at hp
  obtain ⟨h16, h1, h2⟩ := sq_lt_of_mk_mem_interior_twicePuncturedDisc hp
  have hb : p 1 ^ 2 < 9 / 16 := by
    have := abs_nonneg (p 1)
    rw [← sq_abs]
    nlinarith
  obtain ⟨s, hs, hx⟩ := exists_stripPush_apply_zero phiFourProfile hu p
  rw [← euclidean_two_eta (stripPush phiFourProfile (u, p)), stripPush_apply_one, hx]
  have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  rcases le_or_gt (p 0) (-7 / 2) with ha | ha
  · -- the point is pushed to the right, and stays on the left of `-7 / 2`
    rw [phiFourProfile_of_le ha]
    have e1 := le_pushRight (-7 / 2) (p 0)
    have e2 : pushRight (-7 / 2) (p 0) ≤ -7 / 2 := by
      rcases eq_or_lt_of_le ha with h | h
      · rw [h, pushRight_of_ge le_rfl]
      · exact (pushRight_lt h).le
    have l1 : p 0 ≤ (1 - s) * p 0 + s * pushRight (-7 / 2) (p 0) := by nlinarith [hs.1]
    have l2 : (1 - s) * p 0 + s * pushRight (-7 / 2) (p 0) ≤ -7 / 2 := by nlinarith [hs.1]
    refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_ <;> nlinarith
  rcases le_or_gt (p 0) (1 / 2) with ha' | ha'
  · -- the point is fixed
    rw [phiFourProfile_of_mem ⟨ha.le, ha'⟩]
    have e : (1 - s) * p 0 + s * p 0 = p 0 := by ring
    rw [e]
    exact mk_mem_interior_twicePuncturedDisc h16 h1 h2
  · rw [phiFourProfile_of_ge ha.le]
    rcases le_or_gt (5 / 2) (p 0) with hc | hc
    · -- the point is fixed
      rw [pushLeft_of_ge (by linarith)]
      have e : (1 - s) * p 0 + s * p 0 = p 0 := by ring
      rw [e]
      exact mk_mem_interior_twicePuncturedDisc h16 h1 h2
    · -- the point is on the left of the right hole and is pushed to the left
      have e1 := pushLeft_le (1 / 2) (p 0)
      have e2 := lt_pushLeft ha'
      have l1 : (1 - s) * p 0 + s * pushLeft (1 / 2) (p 0) ≤ p 0 := by nlinarith [hs.1]
      have l2 : 1 / 2 < (1 - s) * p 0 + s * pushLeft (1 / 2) (p 0) := by nlinarith [hs.1]
      have hleft : p 0 < 2 := by nlinarith
      refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_ <;> nlinarith

/-- The push of the plane by the profile, with parameter `1`, sends no point of the interior of
the twice-punctured disc to a point `(x, y)` with `|y| ≤ 5 / 8` and `3 / 4 ≤ x < 2` or
`x ≤ -15 / 4`. -/
theorem stripPush_phiFourProfile_notMem {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Opens.interior twicePuncturedDisc)
    (hy : |stripPush phiFourProfile (1, p) 1| ≤ 5 / 8) :
    ¬ (3 / 4 ≤ stripPush phiFourProfile (1, p) 0 ∧ stripPush phiFourProfile (1, p) 0 < 2) ∧
      -15 / 4 < stripPush phiFourProfile (1, p) 0 := by
  rw [stripPush_apply_one] at hy
  rw [← euclidean_two_eta p] at hp
  obtain ⟨h16, h1, h2⟩ := sq_lt_of_mk_mem_interior_twicePuncturedDisc hp
  have hb : p 1 ^ 2 ≤ 25 / 64 := by
    have := abs_nonneg (p 1)
    rw [← sq_abs]
    nlinarith
  have e : stripPush phiFourProfile (1, p) 0 = phiFourProfile (p 0) := by
    rw [stripPush_one_of_abs_le _ hy]
    rfl
  rw [e]
  rcases le_or_gt (p 0) (-7 / 2) with ha | ha
  · rw [phiFourProfile_of_le ha]
    have e1 : -7 / 2 - 1 / 4 < pushRight (-7 / 2) (p 0) := lt_pushRight (by nlinarith)
    have e2 : pushRight (-7 / 2) (p 0) ≤ -7 / 2 := by
      rcases eq_or_lt_of_le ha with h | h
      · rw [h, pushRight_of_ge le_rfl]
      · exact (pushRight_lt h).le
    exact ⟨fun h => by linarith [h.1], by linarith⟩
  rcases le_or_gt (p 0) (1 / 2) with ha' | ha'
  · rw [phiFourProfile_of_mem ⟨ha.le, ha'⟩]
    exact ⟨fun h => by linarith [h.1], by linarith⟩
  · rw [phiFourProfile_of_ge ha.le]
    rcases le_or_gt (5 / 2) (p 0) with hc | hc
    · rw [pushLeft_of_ge (by linarith)]
      exact ⟨fun h => by linarith [h.2], by linarith⟩
    · have hleft : p 0 ≤ 3 / 2 := by nlinarith
      have e1 : pushLeft (1 / 2) (p 0) < 1 / 2 + 1 / 4 := pushLeft_lt (by linarith)
      have e2 := lt_pushLeft ha'
      exact ⟨fun h => by linarith [h.1], by linarith⟩

/-- The pushes of the plane by the profile fix the points with first coordinate in
`[-7 / 2, 1 / 2]`. -/
theorem stripPush_phiFourProfile_of_mem (u : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (h : p 0 ∈ Icc (-7 / 2 : ℝ) (1 / 2)) : stripPush phiFourProfile (u, p) = p :=
  stripPush_of_eq u (phiFourProfile_of_mem h)

end Skein.TwicePuncturedDisc
