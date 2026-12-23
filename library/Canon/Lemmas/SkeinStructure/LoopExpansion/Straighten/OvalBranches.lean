/-
The two branches of the oval.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Straighten.Oval

/-!
# The two branches of the oval

Between its lowest and its highest point the oval rises on one branch and falls on the other one,
and the rising branch lies to the left of the falling one at every height.

## Main results

* `SkeinStructure.LoopExpansion.strictMonoOn_oval`, `strictAntiOn_oval`.
* `SkeinStructure.LoopExpansion.oval_fst_lt_of_height_eq`,
  `eq_of_height_eq_of_neg_lt_fst`.
-/

open Set

noncomputable section

namespace SkeinStructure.LoopExpansion

variable {ε : ℝ}

/-- The velocity of the height of the oval. -/
theorem hasDerivAt_oval_height (hε : 0 < ε) (τ : ℝ) :
    HasDerivAt (fun u => (oval ε u).2.2) (deriv (oval ε) τ).2.2 τ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt τ
      ((contDiff_oval hε).differentiable (by simp) τ).hasDerivAt

/-- The height rises between the lowest and the highest parameter. -/
theorem strictMonoOn_oval (hε : 0 < ε) :
    StrictMonoOn (fun u => (oval ε u).2.2) (Icc (-ovalTop ε) (ovalTop ε)) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (contDiff_oval hε).continuous.snd.snd.continuousOn
    (fun τ _ => (hasDerivAt_oval_height hε τ).hasDerivWithinAt)
    fun τ hτ =>
        (deriv_oval_snd_snd hε τ).1.2 (lt_cos_of_mem_Ioo hε (by simpa [interior_Icc] using hτ))

/-- The height falls between the highest and the lowest parameter. -/
theorem strictAntiOn_oval (hε : 0 < ε) :
    StrictAntiOn (fun u => (oval ε u).2.2) (Icc (ovalTop ε) (1 - ovalTop ε)) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (contDiff_oval hε).continuous.snd.snd.continuousOn
    (fun τ _ => (hasDerivAt_oval_height hε τ).hasDerivWithinAt)
    fun τ hτ =>
        (deriv_oval_snd_snd hε τ).2.1.2 (cos_lt_of_mem_Ioo hε (by simpa [interior_Icc] using hτ))

/-- A larger cosine is further left on the oval. -/
theorem oval_fst_lt (hε : 0 < ε) {τ σ : ℝ}
    (h : Real.cos (2 * Real.pi * σ) < Real.cos (2 * Real.pi * τ)) :
    (oval ε τ).1 < (oval ε σ).1 := by
  show -ε / ovalDen ε τ < -ε / ovalDen ε σ
  rw [neg_div, neg_div, neg_lt_neg_iff]
  refine div_lt_div_of_pos_left hε (ovalDen_pos hε τ) ?_
  unfold ovalDen
  linarith

/-- The parameters between two lowest points represent all parameters. -/
theorem exists_sub_int_mem_Ico (ε τ : ℝ) :
    ∃ n : ℤ, τ - n ∈ Ico (-ovalTop ε) (1 - ovalTop ε) :=
  ⟨⌊τ + ovalTop ε⌋, by
    have h1 := Int.floor_le (τ + ovalTop ε)
    have h2 := Int.lt_floor_add_one (τ + ovalTop ε)
    constructor <;> linarith⟩

/-- The extremal parameters. -/
theorem deriv_oval_top (hε : 0 < ε) :
    (deriv (oval ε) (ovalTop ε)).2.2 = 0 ∧ (deriv (oval ε) (-ovalTop ε)).2.2 = 0 := by
  refine ⟨(deriv_oval_snd_snd hε _).2.2.2 (cos_ovalTop hε), (deriv_oval_snd_snd hε _).2.2.2 ?_⟩
  rw [mul_neg, Real.cos_neg, cos_ovalTop hε]

/-- The lowest point lies as far below as the highest lies above, both beyond `1 / (4 ε)`. -/
theorem height_oval_top (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 / (4 * ε) < (oval ε (ovalTop ε)).2.2 ∧
      (oval ε (-ovalTop ε)).2.2 = -(oval ε (ovalTop ε)).2.2 := by
  have he : (oval ε (-ovalTop ε)).2.2 = -(oval ε (ovalTop ε)).2.2 := by
    show Real.sin (2 * Real.pi * -ovalTop ε) / ovalDen ε _ = -(Real.sin _ / ovalDen ε _)
    rw [mul_neg, Real.sin_neg, neg_div]
    unfold ovalDen
    rw [mul_neg, Real.cos_neg]
  refine ⟨?_, he⟩
  have h := (extremal_bounds hε hε1 (cos_ovalTop hε)).2.1
  have hmono := strictMonoOn_oval hε (left_mem_Icc.2 (by linarith [(ovalTop_mem_Ioo hε).1]))
    (right_mem_Icc.2 (by linarith [(ovalTop_mem_Ioo hε).1])) (by linarith [(ovalTop_mem_Ioo hε).1])
  have h0 : 0 < 1 / (4 * ε) := by positivity
  simp only [he] at hmono
  nlinarith

/-- A point of the rising branch is left of every other point of the same height, and of all
points right of `-1 / (4 ε)`. -/
theorem oval_fst_lt_of_height_eq (hε : 0 < ε) {τ σ : ℝ}
    (hτ : τ ∈ Ioo (-ovalTop ε) (ovalTop ε)) (hz : (oval ε σ).2.2 = (oval ε τ).2.2)
    (hne : oval ε σ ≠ oval ε τ) : (oval ε τ).1 < (oval ε σ).1 := by
  obtain ⟨n, hn⟩ := exists_sub_int_mem_Ico ε σ
  have hσ : oval ε (σ - n) = oval ε σ := by
    simpa using (periodic_oval (ε := ε)).sub_int_mul_eq n (x := σ)
  rw [← hσ] at hz hne ⊢
  refine oval_fst_lt hε ?_
  rcases le_or_gt (σ - n) (ovalTop ε) with h | h
  · exact absurd (congrArg (oval ε)
      ((strictMonoOn_oval hε).injOn ⟨hn.1, h⟩ (Ioo_subset_Icc_self hτ) hz)) hne
  · exact (cos_lt_of_mem_Ioo hε ⟨h, hn.2⟩).trans (lt_cos_of_mem_Ioo hε hτ)

/-- The rising branch lies left of `-1 / (4 ε)`. -/
theorem oval_fst_lt_of_mem_Ioo (hε : 0 < ε) (hε1 : ε ≤ 1) {τ : ℝ}
    (hτ : τ ∈ Ioo (-ovalTop ε) (ovalTop ε)) : (oval ε τ).1 < -(1 / (4 * ε)) :=
  (oval_fst_lt hε ((cos_ovalTop hε).trans_lt (lt_cos_of_mem_Ioo hε hτ))).trans_le
    (extremal_bounds hε hε1 (cos_ovalTop hε)).1

/-- Two points right of `-1 / (4 ε)` with the same height are equal. -/
theorem eq_of_height_eq_of_neg_lt_fst (hε : 0 < ε) (hε1 : ε ≤ 1) {τ σ : ℝ}
    (hz : (oval ε τ).2.2 = (oval ε σ).2.2) (hτ : -(1 / (4 * ε)) < (oval ε τ).1)
    (hσ : -(1 / (4 * ε)) < (oval ε σ).1) : ∃ n : ℤ, τ - σ = n := by
  have key : ∀ {u : ℝ}, -(1 / (4 * ε)) < (oval ε u).1 →
      ∃ n : ℤ, u - n ∈ Icc (ovalTop ε) (1 - ovalTop ε) ∧ oval ε (u - n) = oval ε u := by
    intro u hu
    obtain ⟨n, hn⟩ := exists_sub_int_mem_Ico ε u
    have he : oval ε (u - n) = oval ε u := by
      simpa using (periodic_oval (ε := ε)).sub_int_mul_eq n (x := u)
    refine ⟨n, ⟨?_, hn.2.le⟩, he⟩
    by_contra hlt
    rw [← he] at hu
    rcases hn.1.eq_or_lt with h | h
    · rw [← h] at hu
      exact hu.not_ge (extremal_bounds hε hε1 (by rw [mul_neg, Real.cos_neg, cos_ovalTop hε])).1
    · exact hu.not_ge (oval_fst_lt_of_mem_Ioo hε hε1 ⟨h, not_le.1 hlt⟩).le
  obtain ⟨p, hp, hp'⟩ := key hτ
  obtain ⟨q, hq, hq'⟩ := key hσ
  have := (strictAntiOn_oval hε).injOn hp hq (by simp only [hp', hq', hz])
  exact ⟨p - q, by push_cast; linarith⟩

end SkeinStructure.LoopExpansion
