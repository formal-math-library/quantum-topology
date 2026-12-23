/-
A parallel of a string of two strings twisted around each other.
-/
import Canon.Tangle.Longitude
import Canon.Lemmas.Tangle.StrandExamples

/-!
# A parallel of a twisted string

In `TangleB.twoHelix` each string, moved towards the front by `1/4`, is a parallel of the string:
the translates by at most `1/4` stay in the box and miss both strings, since at equal height the
two strings are at distance `1/2` from each other. So the twisted strings have longitudes, and
every word with exponent sum zero in the meridian of a string represents its zero-framed
longitude at level zero.
-/

open Set unitInterval

noncomputable section

namespace TangleB

variable {h : ℝ} {hh : 0 < h} {a : ℝ} {ha : Real.sin a = 0} {p : Fin 2 → ℝ}

/-- The `j`-th string of `TangleB.twoHelix`, moved towards the front by `1/4`. -/
def twoHelixParallel (h a : ℝ) (j : Fin 2) : C(I, ℝ × ℝ × ℝ) :=
  ⟨fun t : I => (1 / 2 + twoHelixRadius j * Real.cos (a * t),
    twoHelixRadius j * Real.sin (a * t) - 1 / 4, h * (1 - t)), by fun_prop⟩

/-- A string of `TangleB.twoHelix`, moved towards the front by `1/4`, is a parallel of the
string. -/
theorem twoHelix_isParallel (hL : (twoHelix h hh a ha).IsStringLink p) (j : Fin 2) :
    (twoHelix h hh a ha).IsParallel p j (1 / 4) (twoHelixParallel h a j) := by
  have h0 := (hL.2 j).1
  have h1 := (hL.2 j).2
  rw [twoHelix_arc] at h0 h1
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero, Prod.mk.injEq] at h0
  simp only [mul_one, sub_self, mul_zero, Prod.mk.injEq] at h1
  have hr : |twoHelixRadius j| = 1 / 4 := abs_twoHelixRadius j
  have hrle := abs_le.mp hr.le
  refine ⟨by norm_num, by norm_num,
    ⟨fun q : I × I => (1 / 2 + twoHelixRadius j * Real.cos (a * q.2),
      twoHelixRadius j * Real.sin (a * q.2) - q.1 * (1 / 4), h * (1 - q.2)), by fun_prop⟩,
    fun t => ?_, fun t => ?_, fun s => ⟨?_, ?_⟩, fun s t hs => ?_⟩
  · simp [twoHelix_arc]
  · simp [twoHelixParallel]
  · simp only [ContinuousMap.coe_mk, Icc.coe_zero, mul_zero, Real.cos_zero, Real.sin_zero,
      mul_one, sub_zero, zero_sub, Prod.mk.injEq]
    exact ⟨h0.1, trivial, by simp⟩
  · simp only [ContinuousMap.coe_mk, Icc.coe_one, mul_one, sub_self, mul_zero, Prod.mk.injEq]
    refine ⟨h1.1, ?_, trivial⟩
    rw [h1.2.1, zero_sub]
  · have hcs := Real.cos_sq_add_sin_sq (a * (t : ℝ))
    have hc1 := Real.cos_le_one (a * (t : ℝ))
    have hc2 := Real.neg_one_le_cos (a * (t : ℝ))
    have hs1 := Real.sin_le_one (a * (t : ℝ))
    have hs2 := Real.neg_one_le_sin (a * (t : ℝ))
    have hrc : |twoHelixRadius j * Real.cos (a * (t : ℝ))| ≤ 1 / 4 := by
      rw [abs_mul, hr]
      exact mul_le_of_le_one_right (by norm_num) (abs_le.mpr ⟨hc2, hc1⟩)
    have hrs : |twoHelixRadius j * Real.sin (a * (t : ℝ))| ≤ 1 / 4 := by
      rw [abs_mul, hr]
      exact mul_le_of_le_one_right (by norm_num) (abs_le.mpr ⟨hs2, hs1⟩)
    have hrc' := abs_le.mp hrc
    have hrs' := abs_le.mp hrs
    have hs01 := s.2
    have ht01 := t.2
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · show (0 : ℝ) ≤ 1 / 2 + twoHelixRadius j * Real.cos (a * (t : ℝ))
      linarith [hrc'.1]
    · show 1 / 2 + twoHelixRadius j * Real.cos (a * (t : ℝ)) ≤ (twoHelix h hh a ha).width
      rw [twoHelix_width]
      linarith [hrc'.2]
    · show (-1 : ℝ) ≤ twoHelixRadius j * Real.sin (a * (t : ℝ)) - (s : ℝ) * (1 / 4)
      nlinarith [hrs'.1, hs01.1, hs01.2]
    · show twoHelixRadius j * Real.sin (a * (t : ℝ)) - (s : ℝ) * (1 / 4) ≤ 1
      nlinarith [hrs'.2, hs01.1, hs01.2]
    · show (0 : ℝ) ≤ h * (1 - (t : ℝ))
      nlinarith [ht01.1, ht01.2]
    · show h * (1 - (t : ℝ)) ≤ (twoHelix h hh a ha).height
      rw [twoHelix_height]
      nlinarith [ht01.1, ht01.2]
    · rintro (hm | hm)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        obtain ⟨t', -, ht'⟩ := hi
        rw [twoHelix_arc] at ht'
        have e1 : 1 / 2 + twoHelixRadius i * Real.cos (a * t')
            = 1 / 2 + twoHelixRadius j * Real.cos (a * (t : ℝ)) := congrArg Prod.fst ht'
        have e2 : twoHelixRadius i * Real.sin (a * t')
            = twoHelixRadius j * Real.sin (a * (t : ℝ)) - (s : ℝ) * (1 / 4) :=
          congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) ht'
        have e3 : h * (1 - t') = h * (1 - (t : ℝ)) := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) ht'
        have htt : t' = (t : ℝ) := by
          have := mul_left_cancel₀ hh.ne' e3
          linarith
        rw [htt] at e1 e2
        have hs0 : (0 : ℝ) < s := hs
        by_cases hij : i = j
        · rw [hij] at e2
          linarith
        · have hri : twoHelixRadius i = -twoHelixRadius j := by
            unfold twoHelixRadius
            by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
            · exact absurd (hi0.trans hj0.symm) hij
            · rw [if_pos hi0, if_neg hj0]
            · rw [if_neg hi0, if_pos hj0, neg_neg]
            · exact absurd ((Fin.eq_one_of_ne_zero i hi0).trans
                (Fin.eq_one_of_ne_zero j hj0).symm) hij
          rw [hri] at e1 e2
          have hcos : twoHelixRadius j * Real.cos (a * (t : ℝ)) = 0 := by linarith
          have hr0 : twoHelixRadius j ≠ 0 := by
            intro h'
            rw [h', abs_zero] at hr
            norm_num at hr
          have hc0 : Real.cos (a * (t : ℝ)) = 0 := (mul_eq_zero.mp hcos).resolve_left hr0
          have hsin : Real.sin (a * (t : ℝ)) ^ 2 = 1 := by rw [hc0] at hcs; linarith
          have hsq : (twoHelixRadius j * Real.sin (a * (t : ℝ))) ^ 2 = 1 / 16 := by
            rw [mul_pow, hsin, mul_one, ← sq_abs, hr]
            norm_num
          have hval : twoHelixRadius j * Real.sin (a * (t : ℝ)) = (s : ℝ) * (1 / 8) := by
            linarith
          rw [hval] at hsq
          nlinarith [hs01.1, hs01.2]
      · obtain ⟨k, -⟩ := mem_iUnion.1 hm
        exact k.elim0

end TangleB

end
