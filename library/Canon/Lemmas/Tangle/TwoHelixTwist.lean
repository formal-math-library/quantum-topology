/-
The twist of space that carries two vertical strands to the strands of the twist of two strands.
-/
import Canon.Lemmas.Tangle.ComplementWinding

/-!
# The twist of space around the axis of two twisted strands

`TangleB.helixTwist h a` turns the horizontal plane at the height `z` around the point
`(1 / 2, 0)` by the angle `a (1 - z / h)` near the axis, and not at all far from it.  It is a
continuous map of space with the inverse `TangleB.helixTwist h (-a)`, it fixes the top face and
the part of the box far from the axis, and it carries the two vertical strands over the points
`1 / 4` and `3 / 4` to the strands of `TangleB.twoHelix` with the total angle `a`.  So it maps the
complement of the vertical strands into the complement of the twisted ones, and loops around
the twisted strands can be studied around vertical strands.
-/

open Set
open scoped Real

noncomputable section

namespace TangleB

/-- A function of the distance from an axis that is `1` up to the distance `3 / 8`, `0` from the
distance `1 / 2` on, and linear in between. -/
def helixTaper (ρ : ℝ) : ℝ :=
  max 0 (min 1 (4 - 8 * ρ))

/-- Up to the distance `3 / 8` the function is `1`. -/
theorem helixTaper_of_le {ρ : ℝ} (h : ρ ≤ 3 / 8) : helixTaper ρ = 1 := by
  unfold helixTaper
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- From the distance `1 / 2` on the function is `0`. -/
theorem helixTaper_of_ge {ρ : ℝ} (h : 1 / 2 ≤ ρ) : helixTaper ρ = 0 := by
  unfold helixTaper
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

/-- The function of the distance is continuous. -/
theorem continuous_helixTaper : Continuous helixTaper := by
  unfold helixTaper
  fun_prop

/-- The angle by which `TangleB.helixTwist` turns the point `q`. -/
def helixTwistAngle (h a : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  a * (1 - q.2.2 / h) * helixTaper (Real.sqrt ((q.1 - 1 / 2) ^ 2 + q.2.1 ^ 2))

/-- The twist of space around the vertical axis over the point `(1 / 2, 0)`: the horizontal
plane at the height `z` is turned by the angle `a (1 - z / h)` within the distance `3 / 8` from
the axis, it is left fixed from the distance `1 / 2` on, and it is turned by an intermediate
angle in between. The twist by the angle `a` carries two vertical strands at the distance
`1 / 4` from the axis to the strands of `TangleB.twoHelix` with the total angle `a`. -/
def helixTwist (h a : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + ((q.1 - 1 / 2) * Real.cos (helixTwistAngle h a q) -
      q.2.1 * Real.sin (helixTwistAngle h a q)),
    (q.1 - 1 / 2) * Real.sin (helixTwistAngle h a q) + q.2.1 * Real.cos (helixTwistAngle h a q),
    q.2.2)

/-- The angle of the twist depends continuously on the point. -/
theorem continuous_helixTwistAngle (h a : ℝ) : Continuous (helixTwistAngle h a) := by
  unfold helixTwistAngle
  have := continuous_helixTaper
  fun_prop

/-- The twist is continuous. -/
theorem continuous_helixTwist (h a : ℝ) : Continuous (helixTwist h a) := by
  unfold helixTwist
  have := continuous_helixTwistAngle h a
  fun_prop

/-- The twist preserves the distance from the axis. -/
theorem helixTwist_radius (h a : ℝ) (q : ℝ × ℝ × ℝ) :
    ((helixTwist h a q).1 - 1 / 2) ^ 2 + (helixTwist h a q).2.1 ^ 2 =
      (q.1 - 1 / 2) ^ 2 + q.2.1 ^ 2 := by
  have hcs := Real.cos_sq_add_sin_sq (helixTwistAngle h a q)
  simp only [helixTwist]
  linear_combination ((q.1 - 1 / 2) ^ 2 + q.2.1 ^ 2) * hcs

/-- A twist does not change the angle by which another twist turns a point. -/
theorem helixTwistAngle_helixTwist (h a b : ℝ) (q : ℝ × ℝ × ℝ) :
    helixTwistAngle h b (helixTwist h a q) = helixTwistAngle h b q := by
  unfold helixTwistAngle
  rw [helixTwist_radius]
  rfl

/-- The angle of the twist is additive in the total angle. -/
theorem helixTwistAngle_add (h a b : ℝ) (q : ℝ × ℝ × ℝ) :
    helixTwistAngle h (a + b) q = helixTwistAngle h a q + helixTwistAngle h b q := by
  unfold helixTwistAngle
  ring

/-- Twists compose by adding their angles. -/
theorem helixTwist_helixTwist (h a b : ℝ) (q : ℝ × ℝ × ℝ) :
    helixTwist h b (helixTwist h a q) = helixTwist h (a + b) q := by
  have e : ∀ q' : ℝ × ℝ × ℝ, helixTwist h b q' =
      (1 / 2 + ((q'.1 - 1 / 2) * Real.cos (helixTwistAngle h b q') -
        q'.2.1 * Real.sin (helixTwistAngle h b q')),
      (q'.1 - 1 / 2) * Real.sin (helixTwistAngle h b q') +
        q'.2.1 * Real.cos (helixTwistAngle h b q'), q'.2.2) := fun _ => rfl
  rw [e, helixTwistAngle_helixTwist]
  simp only [helixTwist, helixTwistAngle_add, Real.cos_add, Real.sin_add]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only
    ring
  · simp only
    ring

/-- The twist by the angle zero is the identity. -/
theorem helixTwist_zero (h : ℝ) (q : ℝ × ℝ × ℝ) : helixTwist h 0 q = q := by
  have e : helixTwistAngle h 0 q = 0 := by
    unfold helixTwistAngle
    ring
  simp [helixTwist, e]

/-- The twist fixes the points at the height `h`. -/
theorem helixTwist_of_top {h : ℝ} (hh : h ≠ 0) (a : ℝ) {q : ℝ × ℝ × ℝ} (hq : q.2.2 = h) :
    helixTwist h a q = q := by
  have e : helixTwistAngle h a q = 0 := by
    unfold helixTwistAngle
    rw [hq, div_self hh]
    ring
  simp [helixTwist, e]

/-- The twist fixes the points at distance at least `1 / 2` from the axis. -/
theorem helixTwist_of_le (h a : ℝ) {q : ℝ × ℝ × ℝ} (hq : 1 / 4 ≤ (q.1 - 1 / 2) ^ 2 + q.2.1 ^ 2) :
    helixTwist h a q = q := by
  have e : helixTwistAngle h a q = 0 := by
    unfold helixTwistAngle
    rw [helixTaper_of_ge, mul_zero]
    rw [Real.le_sqrt' (by norm_num)]
    have e : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
    rw [e]
    exact hq
  simp [helixTwist, e]

/-- Within the distance `3 / 8` from the axis the twist turns by the full angle. -/
theorem helixTwistAngle_of_le (h a : ℝ) {q : ℝ × ℝ × ℝ}
    (hq : (q.1 - 1 / 2) ^ 2 + q.2.1 ^ 2 ≤ 9 / 64) :
    helixTwistAngle h a q = a * (1 - q.2.2 / h) := by
  unfold helixTwistAngle
  rw [helixTaper_of_le, mul_one]
  rw [Real.sqrt_le_iff]
  exact ⟨by norm_num, by linarith⟩

/-- In the bottom face, a twist by a whole number of turns fixes the points within the distance
`3 / 8` from the axis. -/
theorem helixTwist_of_le_of_bottom (h : ℝ) {a : ℝ} (ha : Real.sin a = 0) (hcos : Real.cos a = 1)
    {q : ℝ × ℝ × ℝ} (hq : (q.1 - 1 / 2) ^ 2 + q.2.1 ^ 2 ≤ 9 / 64) (hz : q.2.2 = 0) :
    helixTwist h (-a) q = q := by
  have hang : helixTwistAngle h (-a) q = -a := by
    rw [helixTwistAngle_of_le h (-a) hq, hz]
    simp
  simp [helixTwist, hang, ha, hcos]

/-- The horizontal position relative to the axis is multiplied by a complex number of absolute
value one. -/
theorem planePhase_helixTwist (h a : ℝ) (q : ℝ × ℝ × ℝ) :
    planePhase (1 / 2) (helixTwist h a q) =
      Complex.exp ((helixTwistAngle h a q : ℂ) * Complex.I) * planePhase (1 / 2) q := by
  rw [Complex.exp_mul_I]
  apply Complex.ext
  · simp [planePhase, helixTwist, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  · simp [planePhase, helixTwist, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring

/-- The twist fixes the points of a segment in the top face. -/
theorem helixTwist_segPoint_top {h : ℝ} (hh : h ≠ 0) (a : ℝ) {x y : ℝ × ℝ × ℝ} (hx : x.2.2 = h)
    (hy : y.2.2 = h) (t : ℝ) : helixTwist h a (segPoint x y t) = segPoint x y t :=
  helixTwist_of_top hh a (by show (1 - t) * x.2.2 + t * y.2.2 = h; rw [hx, hy]; ring)

/-- The twist fixes the points of a vertical segment in the front face over the midpoint of the
front edge. -/
theorem helixTwist_segPoint_front (h a z₀ z₁ t : ℝ) :
    helixTwist h a (segPoint (1 / 2, -1, z₀) (1 / 2, -1, z₁) t) =
      segPoint (1 / 2, -1, z₀) (1 / 2, -1, z₁) t := by
  apply helixTwist_of_le
  show 1 / 4 ≤ ((1 - t) * (1 / 2) + t * (1 / 2) - 1 / 2) ^ 2 + ((1 - t) * (-1) + t * (-1)) ^ 2
  ring_nf
  norm_num

variable {h : ℝ} {hh : 0 < h} {a : ℝ} {ha : Real.sin a = 0}

/-- The twist by the angle `b` carries the strands of `TangleB.twoHelix` with the angle `a` to
those with the angle `a + b`. -/
theorem helixTwist_twoHelix_arc (b : ℝ) (i : Fin 2) (t : ℝ) :
    helixTwist h b ((twoHelix h hh a ha).arc i t) =
      (1 / 2 + twoHelixRadius i * Real.cos (a * t + b * t),
        twoHelixRadius i * Real.sin (a * t + b * t), h * (1 - t)) := by
  have hr : twoHelixRadius i ^ 2 = 1 / 16 := by
    rw [← sq_abs, abs_twoHelixRadius]
    norm_num
  have hcs := Real.cos_sq_add_sin_sq (a * t)
  have hh' : h ≠ 0 := hh.ne'
  rw [twoHelix_arc]
  have hang : helixTwistAngle h b (1 / 2 + twoHelixRadius i * Real.cos (a * t),
      twoHelixRadius i * Real.sin (a * t), h * (1 - t)) = b * t := by
    rw [helixTwistAngle_of_le]
    · simp only
      field_simp
      ring
    · simp only
      have : (1 / 2 + twoHelixRadius i * Real.cos (a * t) - 1 / 2) ^ 2 +
          (twoHelixRadius i * Real.sin (a * t)) ^ 2 = 1 / 16 := by
        linear_combination twoHelixRadius i ^ 2 * hcs + hr
      linarith
  simp only [helixTwist, hang, Real.cos_add, Real.sin_add]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only
    ring
  · simp only
    ring

/-- The twist by the angle `a` maps the complement of two vertical strands into the complement
of `TangleB.twoHelix` with the angle `a`. -/
theorem helixTwist_mem_complement {q : ℝ × ℝ × ℝ}
    (hq : q ∈ (twoHelix h hh 0 Real.sin_zero).complement) :
    helixTwist h a q ∈ (twoHelix h hh a ha).complement := by
  refine ⟨?_, ?_⟩
  · rcases le_or_gt (1 / 4) ((q.1 - 1 / 2) ^ 2 + q.2.1 ^ 2) with hρ | hρ
    · rw [helixTwist_of_le h a hρ]
      exact hq.1
    · have hr := helixTwist_radius h a q
      obtain ⟨-, -, hz⟩ := hq.1
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hz⟩
      · show (0 : ℝ) ≤ (helixTwist h a q).1
        nlinarith [sq_nonneg ((helixTwist h a q).2.1), sq_nonneg ((helixTwist h a q).1)]
      · show (helixTwist h a q).1 ≤ (twoHelix h hh a ha).width
        rw [twoHelix_width]
        nlinarith [sq_nonneg ((helixTwist h a q).2.1), sq_nonneg ((helixTwist h a q).1 - 1)]
      · show (-1 : ℝ) ≤ (helixTwist h a q).2.1
        nlinarith [sq_nonneg ((helixTwist h a q).1 - 1 / 2), sq_nonneg ((helixTwist h a q).2.1 + 1)]
      · show (helixTwist h a q).2.1 ≤ 1
        nlinarith [sq_nonneg ((helixTwist h a q).1 - 1 / 2), sq_nonneg ((helixTwist h a q).2.1 - 1)]
  · rintro (hm | hm)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      obtain ⟨t, ht, hqt⟩ := hi
      apply hq.2
      refine Or.inl (mem_iUnion.2 ⟨i, t, ht, ?_⟩)
      have h1 := helixTwist_helixTwist h a (-a) q
      rw [add_neg_cancel, helixTwist_zero] at h1
      rw [← h1, ← hqt, helixTwist_twoHelix_arc, twoHelix_arc]
      have e : a * t + -a * t = 0 := by ring
      rw [e]
      simp
    · obtain ⟨i, -⟩ := mem_iUnion.1 hm
      exact i.elim0

end TangleB
