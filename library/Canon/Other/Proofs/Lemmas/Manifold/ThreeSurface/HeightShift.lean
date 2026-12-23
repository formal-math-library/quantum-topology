import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CompressionProfile

/-!
# Functions that straighten a compression of a level disc

`flatProfile` is a smooth substitute for the squared radius on a disc given as the nonnegative
side of a function: it is `1 - u` near zero, less than one for positive arguments and zero from
one on. `heightShift a b` is the piecewise linear change of the height in `(-1, 1)` that takes the
heights `±a` to `±b`. Together they carry the profile of a compression from the one function to
the other.

## Main results

* `profile_compare`: the shift between the two compression heights keeps the sign of the profile.
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Canon

/-- A smooth function, `1 - u` near zero and to the left, zero from one on. -/
def flatProfile (u : ℝ) : ℝ := (1 - u) * (1 - Real.smoothTransition (2 * u - 1))

namespace flatProfile

/-- The profile is smooth. -/
theorem contDiff : ContDiff ℝ ∞ flatProfile :=
  (contDiff_const.sub contDiff_id).mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- The profile is `1 - u` up to one half. -/
theorem eq_of_le_half {u : ℝ} (h : u ≤ 1 / 2) : flatProfile u = 1 - u := by
  rw [flatProfile, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one]

/-- The profile vanishes from one on. -/
theorem eq_zero {u : ℝ} (h : 1 ≤ u) : flatProfile u = 0 := by
  rw [flatProfile, Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero]

/-- The profile is non-negative. -/
theorem nonneg (u : ℝ) : 0 ≤ flatProfile u := by
  rcases le_or_gt u 1 with h | h
  · exact mul_nonneg (by linarith) (sub_nonneg.2 (Real.smoothTransition.le_one _))
  · exact (eq_zero h.le).ge

/-- The profile is below one at positive arguments. -/
theorem lt_one {u : ℝ} (h : 0 < u) : flatProfile u < 1 := by
  rcases le_or_gt u 1 with h1 | h1
  · have := mul_le_mul_of_nonneg_left
      (show 1 - Real.smoothTransition (2 * u - 1) ≤ 1 by
        linarith [Real.smoothTransition.nonneg (2 * u - 1)]) (show (0 : ℝ) ≤ 1 - u by linarith)
    unfold flatProfile
    linarith
  · rw [eq_zero h1.le]
    norm_num

/-- The profile is one at zero. -/
theorem apply_zero : flatProfile 0 = 1 := by
  simpa using eq_of_le_half (u := 0) (by norm_num)

/-- The profile is above one at negative arguments. -/
theorem one_lt {u : ℝ} (h : u < 0) : 1 < flatProfile u := by
  rw [eq_of_le_half (by linarith)]
  linarith

/-- The profile is one only at zero. -/
theorem eq_one_iff {u : ℝ} : flatProfile u = 1 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ apply_zero⟩
  rcases lt_trichotomy u 0 with h' | h' | h'
  · exact absurd h (one_lt h').ne'
  · exact h'
  · exact absurd h (lt_one h').ne

/-- The profile has slope minus one at zero. -/
theorem hasDerivAt_zero : HasDerivAt flatProfile (-1) 0 := by
  refine ((hasDerivAt_id (0 : ℝ)).const_sub 1).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with u hu
  exact eq_of_le_half (le_of_lt hu)

end flatProfile

/-- The change of height, linear on `[-a, a]` and outside it, that takes `±a` to `±b` and fixes
`±1`. -/
def heightShift (a b t : ℝ) : ℝ :=
  b / a * max (-a) (min a t) + (1 - b) / (1 - a) * (t - max (-a) (min a t))

namespace heightShift

variable {a b : ℝ}

/-- The shift is linear between the marked heights. -/
theorem eq_of_abs_le (t : ℝ) (ha : |t| ≤ a) : heightShift a b t = b / a * t := by
  obtain ⟨h1, h2⟩ := abs_le.1 ha
  simp [heightShift, min_eq_right h2, max_eq_right h1]

/-- The shift above the marked height. -/
theorem eq_of_le {t : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (h : a ≤ t) :
    heightShift a b t = b + (1 - b) / (1 - a) * (t - a) := by
  simp [heightShift, min_eq_left h, max_eq_right (show -a ≤ a by linarith [ha.1]),
    div_mul_cancel₀ b ha.1.ne']

/-- The shift below minus the marked height. -/
theorem eq_of_le_neg {t : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (h : t ≤ -a) :
    heightShift a b t = -b + (1 - b) / (1 - a) * (t + a) := by
  simp [heightShift, min_eq_right (show t ≤ a by linarith [ha.1]), max_eq_left h,
    div_mul_cancel₀ b ha.1.ne']

/-- Shifting a height to itself changes nothing. -/
theorem self (ha : a ∈ Ioo (0 : ℝ) 1) (t : ℝ) : heightShift a a t = t := by
  rw [heightShift, div_self ha.1.ne', div_self (show (1 - a) ≠ 0 by linarith [ha.2])]
  ring

/-- The three ranges of the height are carried to the three ranges. -/
theorem spec (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) {t : ℝ} (ht : |t| < 1) :
    |heightShift a b t| < 1 ∧ (|t| < a ↔ |heightShift a b t| < b) ∧
      (|t| = a ↔ |heightShift a b t| = b) ∧ heightShift b a (heightShift a b t) = t := by
  have ha' : 0 < 1 - a := by linarith [ha.2]
  have hb' : 0 < 1 - b := by linarith [hb.2]
  obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
  rcases le_or_gt |t| a with h | h
  · have hs : |heightShift a b t| = b / a * |t| := by
      rw [eq_of_abs_le t h, abs_mul, abs_of_pos (div_pos hb.1 ha.1)]
    have hle : |heightShift a b t| ≤ b := by
      rw [hs, div_mul_eq_mul_div, div_le_iff₀ ha.1]
      exact mul_le_mul_of_nonneg_left h hb.1.le
    refine ⟨hle.trans_lt hb.2, ?_, ?_, ?_⟩
    · rw [hs, div_mul_eq_mul_div, div_lt_iff₀ ha.1, mul_lt_mul_iff_of_pos_left hb.1]
    · rw [hs, div_mul_eq_mul_div, div_eq_iff ha.1.ne', mul_right_inj' hb.1.ne']
    · rw [eq_of_abs_le _ hle, eq_of_abs_le t h, ← mul_assoc, div_mul_div_cancel₀ hb.1.ne',
        div_self ha.1.ne', one_mul]
  rcases lt_abs.1 h with h' | h'
  · rw [eq_of_le ha h'.le]
    have hpos : 0 < (1 - b) / (1 - a) * (t - a) := mul_pos (div_pos hb' ha') (by linarith)
    have hlt : (1 - b) / (1 - a) * (t - a) < 1 - b := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ ha', mul_lt_mul_iff_of_pos_left hb']
      linarith
    rw [abs_of_pos (by linarith [hb.1]), eq_of_le hb (by linarith)]
    refine ⟨by linarith, iff_of_false (by linarith) (by linarith),
      iff_of_false h.ne' (by linarith), ?_⟩
    field_simp
    ring
  · rw [eq_of_le_neg ha (by linarith)]
    have hneg : (1 - b) / (1 - a) * (t + a) < 0 :=
      mul_neg_of_pos_of_neg (div_pos hb' ha') (by linarith)
    have hgt : -(1 - b) < (1 - b) / (1 - a) * (t + a) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ ha', neg_mul, ← mul_neg,
        mul_lt_mul_iff_of_pos_left hb']
      linarith
    rw [abs_of_neg (by linarith [hb.1]), eq_of_le_neg hb (by linarith)]
    refine ⟨by linarith, iff_of_false (by linarith) (by linarith),
      iff_of_false h.ne' (by linarith), ?_⟩
    field_simp
    ring

/-- The shift is continuous in all three arguments. -/
theorem continuousOn {X : Type*} [TopologicalSpace X] {f g h : X → ℝ} {A : Set X}
    (hf : ContinuousOn f A) (hg : ContinuousOn g A) (hh : ContinuousOn h A)
    (hA : ∀ x ∈ A, f x ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun x => heightShift (f x) (g x) (h x)) A := by
  have hm : ContinuousOn (fun x => max (-f x) (min (f x) (h x))) A := hf.neg.sup (hf.inf hh)
  exact ((hg.div hf fun x hx => (hA x hx).1.ne').mul hm).add
    (((continuousOn_const.sub hg).div (continuousOn_const.sub hf) fun x hx =>
      (sub_pos.2 (hA x hx).2).ne').mul (hh.sub hm))

end heightShift

namespace compressionProfile

/-- Where a value in `[0, 1)` is passed is at its compression height. -/
theorem lt_iff {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (t : ℝ) :
    (compressionProfile t < r ↔ |t| < compressionHeight r) ∧
      (r = compressionProfile t ↔ |t| = compressionHeight r) := by
  obtain ⟨hh, hval⟩ := compressionHeight.spec (Ico_subset_Icc_self hr)
  rw [← apply_abs t]
  rcases le_or_gt |t| (3 / 4) with h | h
  · refine ⟨?_, ?_⟩
    · conv_lhs => rw [← hval]
      exact strictMonoOn.lt_iff_lt ⟨abs_nonneg t, h⟩ hh
    · conv_lhs => rw [← hval]
      rw [strictMonoOn.injOn.eq_iff hh ⟨abs_nonneg t, h⟩]
      exact eq_comm
  · rw [eq_one (t := |t|) (by rw [abs_abs]; exact h.le)]
    exact ⟨iff_of_false hr.2.le.not_gt (by linarith [hh.2]),
      iff_of_false hr.2.ne (by linarith [hh.2])⟩

end compressionProfile

/-- The shift from the compression height of `r` to that of `q` keeps the sign of the difference
of the value and the profile, when both values are on the same side of one. -/
theorem profile_compare {r q : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) (hlt : r < 1 ↔ q < 1)
    (heq : r = 1 ↔ q = 1) {t : ℝ} (ht : |t| < 1) :
    (r = compressionProfile t ↔ q = compressionProfile
      (heightShift (compressionHeight (min r 1)) (compressionHeight (min q 1)) t)) ∧
    (compressionProfile t < r ↔ compressionProfile
      (heightShift (compressionHeight (min r 1)) (compressionHeight (min q 1)) t) < q) := by
  rcases lt_trichotomy r 1 with h | h | h
  · have hq1 := hlt.1 h
    rw [min_eq_left h.le, min_eq_left hq1.le]
    have hI : ∀ {s : ℝ}, 0 ≤ s → s < 1 → compressionHeight s ∈ Ioo (0 : ℝ) 1 := fun {s} h0 h1 =>
      ⟨compressionHeight.pos ⟨h0, h1.le⟩,
        (compressionHeight.lt_of_lt_one ⟨h0, h1.le⟩ h1).trans (by norm_num)⟩
    obtain ⟨-, h2, h3, -⟩ := heightShift.spec (hI hr h) (hI hq hq1) ht
    rw [(compressionProfile.lt_iff ⟨hr, h⟩ t).1, (compressionProfile.lt_iff ⟨hr, h⟩ t).2,
      (compressionProfile.lt_iff ⟨hq, hq1⟩ _).1, (compressionProfile.lt_iff ⟨hq, hq1⟩ _).2]
    exact ⟨h3, h2⟩
  · rw [h, heq.1 h, min_self, compressionHeight.apply_one,
      heightShift.self ⟨by norm_num, by norm_num⟩]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have hq1 : 1 < q := lt_of_le_of_ne (le_of_not_gt fun h' => h.not_gt (hlt.2 h'))
      fun h' => h.ne' (heq.2 h'.symm)
    have h1 := compressionProfile.le_one t
    have h2 := compressionProfile.le_one
      (heightShift (compressionHeight (min r 1)) (compressionHeight (min q 1)) t)
    exact ⟨iff_of_false (by linarith) (by linarith), iff_of_true (by linarith) (by linarith)⟩

end Canon

end
