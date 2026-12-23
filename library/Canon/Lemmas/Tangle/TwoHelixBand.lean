/-
A band between a string of two strings twisted around each other and the string translated
towards the front.
-/
import Canon.Tangle.Complement
import Canon.Lemmas.Tangle.StrandExamples
import Canon.Lemmas.Tangle.ComplementWinding

/-!
# A parallel of a twisted string

When the two strings of `TangleB.twoHelix` make a whole number of turns, each of them can be
moved towards the front, by a translation, through curves that miss both strings. The translated
string is a parallel of the string.
-/

open Set unitInterval

namespace TangleB

variable {h : ℝ} {hh : 0 < h} {a : ℝ} {ha : Real.sin a = 0}

/-- The translates of a string of `TangleB.twoHelix` towards the front by less than `1 / 2` lie
in the complement of the two strings. -/
theorem twoHelix_translate_mem_complement (j : Fin 2) {e : ℝ} (he : 0 < e) (he2 : e < 1 / 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 / 2 + twoHelixRadius j * Real.cos (a * t), twoHelixRadius j * Real.sin (a * t) - e,
      h * (1 - t)) : ℝ × ℝ × ℝ) ∈ (twoHelix h hh a ha).complement := by
  have hc := abs_le.1 (Real.abs_cos_le_one (a * t))
  have hs := abs_le.1 (Real.abs_sin_le_one (a * t))
  have hr : twoHelixRadius j = -(1 / 4) ∨ twoHelixRadius j = 1 / 4 := by
    unfold twoHelixRadius
    split_ifs <;> simp
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · show (0 : ℝ) ≤ 1 / 2 + twoHelixRadius j * Real.cos (a * t)
    rcases hr with hr | hr <;> rw [hr] <;> nlinarith
  · show 1 / 2 + twoHelixRadius j * Real.cos (a * t) ≤ (twoHelix h hh a ha).width
    rw [twoHelix_width]
    rcases hr with hr | hr <;> rw [hr] <;> nlinarith
  · show (-1 : ℝ) ≤ twoHelixRadius j * Real.sin (a * t) - e
    rcases hr with hr | hr <;> rw [hr] <;> nlinarith
  · show twoHelixRadius j * Real.sin (a * t) - e ≤ 1
    rcases hr with hr | hr <;> rw [hr] <;> nlinarith
  · show (0 : ℝ) ≤ h * (1 - t)
    nlinarith [ht.1, ht.2]
  · show h * (1 - t) ≤ (twoHelix h hh a ha).height
    rw [twoHelix_height]
    nlinarith [ht.1, ht.2]
  · rintro (hm | hm)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      obtain ⟨t', -, ht'⟩ := hi
      rw [twoHelix_arc] at ht'
      have h3 : h * (1 - t') = h * (1 - t) := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) ht'
      have htt : t' = t := by
        have := mul_left_cancel₀ hh.ne' h3
        linarith
      rw [htt] at ht'
      have h1 : 1 / 2 + twoHelixRadius i * Real.cos (a * t) =
          1 / 2 + twoHelixRadius j * Real.cos (a * t) := congrArg (fun q : ℝ × ℝ × ℝ => q.1) ht'
      have h2 : twoHelixRadius i * Real.sin (a * t) = twoHelixRadius j * Real.sin (a * t) - e :=
        congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) ht'
      have hsc := Real.sin_sq_add_cos_sq (a * t)
      have hri : twoHelixRadius i = -(1 / 4) ∨ twoHelixRadius i = 1 / 4 := by
        unfold twoHelixRadius
        split_ifs <;> simp
      rcases hri with hri | hri <;> rcases hr with hr | hr <;> rw [hri, hr] at h1 h2
      · linarith
      · have hcos0 : Real.cos (a * t) = 0 := by linarith
        have hsin : Real.sin (a * t) = 2 * e := by linarith
        rw [hcos0, hsin] at hsc
        nlinarith
      · have hcos0 : Real.cos (a * t) = 0 := by linarith
        have hsin : Real.sin (a * t) = -(2 * e) := by linarith
        rw [hcos0, hsin] at hsc
        nlinarith
      · linarith
    · obtain ⟨i, -⟩ := mem_iUnion.1 hm
      exact i.elim0

/-- The band between a string of `TangleB.twoHelix` that makes a whole number of turns and its
translate towards the front by `d < 1 / 2`: a continuous family of curves that starts with the
string, ends with the translate and misses both strings at all positive times, the ends sliding
along the segments in front of the end points of the string. -/
theorem exists_band_twoHelix (h : ℝ) (hh : 0 < h) {a : ℝ} (ha : Real.sin a = 0)
    (hcos : Real.cos a = 1) (j : Fin 2) {d : ℝ} (hd : 0 < d) (hd2 : d < 1 / 2) :
    ∃ K : C(I × I, ℝ × ℝ × ℝ),
      (∀ t : I, K (0, t) = (twoHelix h hh a ha).arc j t) ∧
      (∀ t : I, K (1, t) = (1 / 2 + twoHelixRadius j * Real.cos (a * t),
        twoHelixRadius j * Real.sin (a * t) - d, h * (1 - t))) ∧
      (∀ s : I, K (s, 0) = (1 / 2 + twoHelixRadius j, -(s * d), h) ∧
        K (s, 1) = (1 / 2 + twoHelixRadius j, -(s * d), 0)) ∧
      ∀ s t : I, 0 < s → K (s, t) ∈ (twoHelix h hh a ha).complement := by
  refine ⟨⟨fun q : I × I => (1 / 2 + twoHelixRadius j * Real.cos (a * q.2),
    twoHelixRadius j * Real.sin (a * q.2) - q.1 * d, h * (1 - q.2)), by fun_prop⟩,
    fun t => ?_, fun t => ?_, fun s => ⟨?_, ?_⟩, fun s t hs => ?_⟩
  · simp [twoHelix_arc]
  · simp
  · simp
  · simp [hcos, ha]
  · exact twoHelix_translate_mem_complement j (mul_pos hs hd)
      (lt_of_le_of_lt (mul_le_of_le_one_left hd.le s.2.2) hd2) t.2

end TangleB
