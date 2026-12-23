/-
Pushing the real axis of the plane onto a tent.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.PushLens
import Canon.Lemmas.MarkedSurface.ResolutionCharts

/-!
# Pushing the real axis onto a tent

The *tent* over the interval `[-1, 1]` of the real axis is the graph of `x ↦ max 0 (1 - |x|)`:
the real axis outside the interval and the two segments from `-1` to `i` and from `i` to `1`.
Two homeomorphisms of the plane, which move points along the vertical lines and fix the points
outside the closed disc of radius `4`, push the real axis onto the tent (`MarkedSurface.tentUp`)
and onto its mirror image below the axis (`MarkedSurface.tentDown`).

The two smoothings of the cross consist of a tent, or a mirrored tent, on either side of the
imaginary axis, and of the imaginary axis outside the square.

## Main definitions and statements

* `MarkedSurface.tentUp`, `MarkedSurface.tentDown`: the two pushes.
* `MarkedSurface.mem_smoothing_one_iff_tent`, `MarkedSurface.mem_smoothing_neg_one_iff_tent`: the
  smoothings of the cross in terms of tents.
-/

open Set Metric

noncomputable section

namespace MarkedSurface

/-- The push of the real line is strictly increasing. -/
theorem strictMono_pushReal (c : ℝ) : StrictMono (pushReal c) := by
  intro s t hst
  unfold pushReal
  have h1 : max 0 (c - |s|) - max 0 (c - |t|) ≤ |t - s| := by
    have h2 : |t| - |s| ≤ |t - s| := abs_sub_abs_le_abs_sub t s
    rcases le_total 0 (c - |s|) with h | h
    · rw [max_eq_right h]
      linarith [le_max_right 0 (c - |t|)]
    · rw [max_eq_left h]
      linarith [le_max_left 0 (c - |t|), abs_nonneg (t - s)]
  rw [abs_of_pos (sub_pos.2 hst)] at h1
  linarith

theorem pushReal_nonpos_iff {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : pushReal c t ≤ 0 ↔ t ≤ -c / 3 := by
  have h0 : pushReal c (-c / 3) = 0 := by
    unfold pushReal
    rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring
  rw [← h0]
  exact (strictMono_pushReal c).le_iff_le

theorem pushReal_eq_zero_iff {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : pushReal c t = 0 ↔ t = -c / 3 := by
  have h0 : pushReal c (-c / 3) = 0 := by
    unfold pushReal
    rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring
  rw [← h0]
  exact (strictMono_pushReal c).injective.eq_iff

theorem pullReal_nonpos_iff {c : ℝ} (hc : 0 ≤ c) (u : ℝ) : pullReal c u ≤ 0 ↔ u ≤ c / 2 := by
  rw [← (strictMono_pushReal c).le_iff_le, pushReal_pullReal hc, pushReal_zero hc]

theorem pullReal_eq_zero_iff {c : ℝ} (hc : 0 ≤ c) (u : ℝ) : pullReal c u = 0 ↔ u = c / 2 := by
  rw [← (strictMono_pushReal c).injective.eq_iff, pushReal_pullReal hc, pushReal_zero hc]

/-- A point outside the closed disc of radius `4` lies outside a lens of width at most
`3 * max 0 (1 - |x|)`. -/
theorem notMem_openLens_of_notMem_closedBall {w : ℝ → ℝ}
    (hw : ∀ s, w s ≤ 3 * max 0 (1 - |s|)) {z : ℂ} (hz : z ∉ closedBall (0 : ℂ) 4) :
    z ∉ openLens w := by
  intro h
  have h1 : |z.im| < 3 * max 0 (1 - |z.re|) := lt_of_lt_of_le h (hw z.re)
  apply hz
  rw [mem_closedBall_zero_iff]
  have h2 : 0 ≤ |z.re| := abs_nonneg _
  have h3 : 0 ≤ |z.im| := abs_nonneg _
  have h4 : |z.re| < 1 ∧ |z.im| < 3 := by
    rcases le_total 0 (1 - |z.re|) with h5 | h5
    · rw [max_eq_right h5] at h1
      constructor <;> nlinarith
    · rw [max_eq_left h5] at h1
      linarith
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 4 := by linarith [h4.1, h4.2]

/-- The push of the plane that moves the real axis upwards onto the tent over `[-1, 1]`. -/
def tentUp : ℂ ≃ₜ ℂ :=
  lensPush (fun s => 2 * max 0 (1 - |s|)) (by fun_prop) fun s =>
    mul_nonneg zero_le_two (le_max_left _ _)

/-- The push of the plane that moves the real axis downwards onto the mirror image of the tent
over `[-1, 1]`. -/
def tentDown : ℂ ≃ₜ ℂ :=
  (lensPush (fun s => 3 * max 0 (1 - |s|)) (by fun_prop) fun s =>
    mul_nonneg zero_le_three (le_max_left _ _)).symm

@[simp]
theorem tentUp_symm_re (z : ℂ) : (tentUp.symm z).re = z.re := by
  simp [tentUp, lensPush]

theorem tentUp_symm_im (z : ℂ) :
    (tentUp.symm z).im = pullReal (2 * max 0 (1 - |z.re|)) z.im := by
  simp [tentUp, lensPush]

theorem tentUp_symm_im_nonpos_iff (z : ℂ) :
    (tentUp.symm z).im ≤ 0 ↔ z.im ≤ max 0 (1 - |z.re|) := by
  rw [tentUp_symm_im, pullReal_nonpos_iff (mul_nonneg zero_le_two (le_max_left _ _))]
  constructor <;> intro h <;> linarith

theorem tentUp_symm_im_eq_zero_iff (z : ℂ) :
    (tentUp.symm z).im = 0 ↔ z.im = max 0 (1 - |z.re|) := by
  rw [tentUp_symm_im, pullReal_eq_zero_iff (mul_nonneg zero_le_two (le_max_left _ _))]
  constructor <;> intro h <;> linarith

theorem tentUp_of_notMem {z : ℂ} (hz : z ∉ closedBall (0 : ℂ) 4) : tentUp z = z :=
  lensPush_of_notMem (notMem_openLens_of_notMem_closedBall
    (fun s => by linarith [le_max_left 0 (1 - |s|)]) hz)

theorem tentUp_zero : tentUp 0 = Complex.I := by
  apply Complex.ext
  · simp [tentUp]
  · have h := lensPush_ofReal_im (w := fun s => 2 * max 0 (1 - |s|)) (hw := by fun_prop)
      (hw₀ := fun s => mul_nonneg zero_le_two (le_max_left _ _)) (s := 0)
    simp only [abs_zero, sub_zero, Complex.ofReal_zero] at h
    rw [tentUp, h, max_eq_right zero_le_one]
    simp

@[simp]
theorem tentDown_symm_re (z : ℂ) : (tentDown.symm z).re = z.re := by
  simp [tentDown]

theorem tentDown_symm_im (z : ℂ) :
    (tentDown.symm z).im = pushReal (3 * max 0 (1 - |z.re|)) z.im := by
  simp [tentDown, lensPush_im]

theorem tentDown_symm_im_nonpos_iff (z : ℂ) :
    (tentDown.symm z).im ≤ 0 ↔ z.im ≤ -max 0 (1 - |z.re|) := by
  rw [tentDown_symm_im, pushReal_nonpos_iff (mul_nonneg zero_le_three (le_max_left _ _))]
  constructor <;> intro h <;> linarith

theorem tentDown_symm_im_eq_zero_iff (z : ℂ) :
    (tentDown.symm z).im = 0 ↔ z.im = -max 0 (1 - |z.re|) := by
  rw [tentDown_symm_im, pushReal_eq_zero_iff (mul_nonneg zero_le_three (le_max_left _ _))]
  constructor <;> intro h <;> linarith

theorem tentDown_of_notMem {z : ℂ} (hz : z ∉ closedBall (0 : ℂ) 4) : tentDown z = z := by
  rw [tentDown, Homeomorph.symm_apply_eq]
  exact (lensPush_of_notMem (notMem_openLens_of_notMem_closedBall (fun s => le_rfl) hz)).symm

/-! ### The smoothings of the cross -/

/-- The smoothing of the cross with sign `1` consists of the imaginary axis outside the square,
of the tent over the nonnegative real half axis and of the mirrored tent over the nonpositive
one. -/
theorem mem_smoothing_one_iff_tent {z : ℂ} :
    z ∈ smoothing 1 ↔
      (z.re = 0 ∧ 1 ≤ z.im) ∨ (0 ≤ z.re ∧ z.im = max 0 (1 - |z.re|)) ∨
        (z.re = 0 ∧ z.im ≤ -1) ∨ (z.re ≤ 0 ∧ z.im = -max 0 (1 - |z.re|)) := by
  rw [mem_smoothing_one_iff]
  constructor
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩))
    · refine Or.inr (Or.inl ⟨by linarith, ?_⟩)
      rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), h1]
    · refine Or.inr (Or.inl ⟨h2, ?_⟩)
      rw [abs_of_nonneg h2, max_eq_right (by linarith)]
      linarith
    · exact Or.inl ⟨h1, h2⟩
    · refine Or.inr (Or.inr (Or.inr ⟨by linarith, ?_⟩))
      rw [abs_of_nonpos (by linarith), max_eq_left (by linarith), h1, neg_zero]
    · refine Or.inr (Or.inr (Or.inr ⟨h2, ?_⟩))
      rw [abs_of_nonpos h2, max_eq_right (by linarith)]
      linarith
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (Or.inr (Or.inr ⟨h1, h2⟩))
    · rw [abs_of_nonneg h1] at h2
      rcases le_total 0 (1 - z.re) with h3 | h3
      · rw [max_eq_right h3] at h2
        exact Or.inl (Or.inr (Or.inl ⟨by linarith, h1, by linarith⟩))
      · rw [max_eq_left h3] at h2
        exact Or.inl (Or.inl ⟨h2, by linarith⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
    · rw [abs_of_nonpos h1] at h2
      rcases le_total 0 (1 - -z.re) with h3 | h3
      · rw [max_eq_right h3] at h2
        exact Or.inr (Or.inr (Or.inl ⟨by linarith, h1, by linarith⟩))
      · rw [max_eq_left h3, neg_zero] at h2
        exact Or.inr (Or.inl ⟨h2, by linarith⟩)

/-- The smoothing of the cross with sign `-1` consists of the imaginary axis outside the square,
of the tent over the nonpositive real half axis and of the mirrored tent over the nonnegative
one. -/
theorem mem_smoothing_neg_one_iff_tent {z : ℂ} :
    z ∈ smoothing (-1) ↔
      (z.re ≤ 0 ∧ z.im = max 0 (1 - |z.re|)) ∨ (z.re = 0 ∧ 1 ≤ z.im) ∨
        (z.re = 0 ∧ z.im ≤ -1) ∨ (0 ≤ z.re ∧ z.im = -max 0 (1 - |z.re|)) := by
  rw [← conj_mem_smoothing_iff, mem_smoothing_one_iff_tent, Complex.conj_re, Complex.conj_im]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, by linarith⟩))
    · exact Or.inr (Or.inl ⟨h1, by linarith⟩)
    · exact Or.inl ⟨h1, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h1, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h1, by linarith⟩))
    · exact Or.inl ⟨h1, by linarith⟩
    · exact Or.inr (Or.inl ⟨h1, by linarith⟩)

end MarkedSurface
