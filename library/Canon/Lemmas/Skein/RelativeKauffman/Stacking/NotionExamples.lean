/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.StackMaps
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Layers
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.NormalForm

/-!
# Framed points that can be stacked: the standard example

For every `n` there are `2 n` framed points of the cylinder that can be stacked: `n` intervals on
the upper line `x = 0`, `y = 1` of the lateral surface and their mirror images on the lower line
`x = 0`, `y = -1`.  Seen along the first coordinate axis these are `n` points in a row on the top
side of a square and `n` points on its bottom side.  The stack of two copies of the straight link
of framed points that can be stacked is this straight link again.

## Main definitions and results

* `linePt e c w`: the interval of the line `x = 0`, `y = e` about the height `c`, of half-length
  `w`, run through upwards for `e = 1` and downwards for `e = -1`.
* `isStackPts_linePt`: intervals of the two lines that are pairwise disjoint, strictly between
  the lids and symmetric under the mirror are framed points that can be stacked.
* `stdStackPts n`, `isStackPts_stdStackPts`, `exists_isStackPts`: the standard example.
* `stackSet_straightSet`: the stack of two straight links of the framed points is the straight
  link of the framed points.
-/

open scoped Manifold ContDiff Topology

open Set Function

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-- The interval of the line `x = 0`, `y = e` about the height `c`, of half-length `|e w|`, run
through at constant speed: upwards for `e w > 0`. -/
def linePt (e c w t : ℝ) : E3 := !₂[0, e, c + e * w * t]

/-- The first coordinate of a point of the interval is `0`. -/
@[simp]
theorem linePt_apply_zero (e c w t : ℝ) : linePt e c w t 0 = 0 := by
  simp [linePt]

/-- The second coordinate of a point of the interval is `e`. -/
@[simp]
theorem linePt_apply_one (e c w t : ℝ) : linePt e c w t 1 = e := by
  simp [linePt]

/-- The height of the point at the time `t` is `c + e w t`. -/
@[simp]
theorem linePt_apply_two (e c w t : ℝ) : linePt e c w t 2 = c + e * w * t := by
  simp [linePt]

/-- The interval is smooth. -/
theorem contDiff_linePt (e c w : ℝ) : ContDiff ℝ ∞ (linePt e c w) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ))
  · simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => e)
  · simpa using (contDiff_const.add (contDiff_const.mul contDiff_id) :
      ContDiff ℝ ∞ fun t : ℝ => c + e * w * t)

/-- The height along the interval has the derivative `e w`. -/
theorem hasDerivAt_linePt_two (e c w t : ℝ) :
    HasDerivAt (fun t => linePt e c w t 2) (e * w) t := by
  simp only [linePt_apply_two]
  simpa using ((hasDerivAt_id t).const_mul (e * w)).const_add c

/-- The mirror image of the interval, run through backwards. -/
theorem chordPoint_two_linePt (e c w t : ℝ) :
    chordPoint 2 (linePt e c w (-t)) = linePt (-e) c w t :=
  ext3 (by simp) (by simp only [chordPoint_apply_one, linePt_apply_one]; ring)
    (by simp only [chordPoint_apply_two, linePt_apply_two]; ring)

/-- **Intervals of the two lines as framed points that can be stacked.**  Intervals of half-length
`w` on the lines `x = 0`, `y = ±1` of the lateral surface of the cylinder, about heights `c i`
with `w < c i < 1 - w`, those on one line more than `2 w` apart, the intervals of the upper line
running upwards and those of the lower line downwards, such that every interval has its mirror
image among them, are framed points that can be stacked. -/
theorem isStackPts_linePt {k : ℕ} {e c : Fin k → ℝ} {w : ℝ} (hw : 0 < w)
    (he : ∀ i, e i = 1 ∨ e i = -1) (hc : ∀ i, w < c i ∧ c i + w < 1)
    (hsep : ∀ i j, e i = e j → i ≠ j → 2 * w < |c i - c j|)
    (hmir : ∀ i, ∃ i', e i' = -e i ∧ c i' = c i) :
    IsStackPts fun i => linePt (e i) (c i) w := by
  have hsq : ∀ i, e i ^ 2 = 1 := fun i => by
    rcases he i with h | h <;> rw [h] <;> norm_num
  have habs : ∀ i, |e i| = 1 := fun i => by
    rcases he i with h | h <;> rw [h] <;> norm_num
  have hne : ∀ i, e i * w ≠ 0 := fun i => by
    rcases he i with h | h <;> rw [h] <;> simp [hw.ne']
  -- the heights stay strictly between the lids
  have hbd : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, |e i * w * t| ≤ w := fun i t ht => by
    rw [abs_mul, abs_mul, habs, one_mul, abs_of_pos hw]
    have : |t| ≤ 1 := abs_le.2 ht
    nlinarith
  have hlid : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      0 < linePt (e i) (c i) w t 2 ∧ linePt (e i) (c i) w t 2 < 1 := fun i t ht => by
    have h1 := abs_le.1 (hbd i t ht)
    rw [linePt_apply_two]
    exact ⟨by linarith [(hc i).1, h1.1], by linarith [(hc i).2, h1.2]⟩
  have hside : ∀ i t, linePt (e i) (c i) w t 0 ^ 2 + linePt (e i) (c i) w t 1 ^ 2 = 1 :=
    fun i t => by
      rw [linePt_apply_zero, linePt_apply_one, hsq]
      norm_num
  have hcyl : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, linePt (e i) (c i) w t ∈ cyl := fun i t ht =>
    ⟨(hside i t).le, (hlid i t ht).1.le, (hlid i t ht).2.le⟩
  refine ⟨⟨fun i => (contMDiff_iff_contDiff.2 (contDiff_linePt _ _ _)).contMDiffOn, ?_, ?_, ?_⟩,
    fun i t _ => linePt_apply_zero _ _ _ _, fun i t _ => hside i t, hlid, fun i => ?_⟩
  · -- the velocity does not vanish
    intro i t ht
    have hd : DifferentiableAt ℝ (linePt (e i) (c i) w) t :=
      (contDiff_linePt _ _ _).differentiable (by simp) t
    rw [mfderivWithin_eq_fderivWithin, hd.fderivWithin (uniqueDiffOn_Icc (by norm_num) t ht)]
    intro h
    have h' : fderiv ℝ (linePt (e i) (c i) w) t = (0 : ℝ →L[ℝ] E3) := h
    have h0 : HasFDerivAt (linePt (e i) (c i) w) (0 : ℝ →L[ℝ] E3) t := by
      rw [← h']
      exact hd.hasFDerivAt
    have hP : Differentiable ℝ (fun x : E3 => x 2) := by fun_prop
    have h1 := ((hP _).hasFDerivAt.comp t h0).hasDerivAt
    rw [ContinuousLinearMap.comp_zero, zero_apply] at h1
    exact hne i ((hasDerivAt_linePt_two (e i) (c i) w t).unique h1)
  · -- the intervals are pairwise disjoint and injective
    intro i j t ht t' ht' h
    have h1 := congrArg (fun p : E3 => p 1) h
    have h2 := congrArg (fun p : E3 => p 2) h
    simp only [linePt_apply_one, linePt_apply_two] at h1 h2
    have hij : i = j := by
      by_contra hij
      have h3 := hsep i j h1 hij
      have h4 := hbd i t ht
      have h5 := hbd j t' ht'
      have h6 : c i - c j = e j * w * t' - e i * w * t := by linarith
      rw [h6] at h3
      have h7 := abs_sub (e j * w * t') (e i * w * t)
      linarith
    subst hij
    refine ⟨rfl, ?_⟩
    have h3 : e i * w * t = e i * w * t' := by linarith
    exact mul_left_cancel₀ (hne i) h3
  · -- on the boundary
    intro i t ht
    exact NormalForm.mem_regionBoundary_cyl (hcyl i t ht) (hside i t)
  · -- the mirror image
    obtain ⟨i', hi'e, hi'c⟩ := hmir i
    refine ⟨i', fun t _ => ?_⟩
    show linePt (e i') (c i') w t = chordPoint 2 (linePt (e i) (c i) w (-t))
    rw [chordPoint_two_linePt, hi'e, hi'c]

/-- The standard framed points that can be stacked: `n` intervals on the upper line `x = 0`,
`y = 1` of the lateral surface of the cylinder, at the heights `(2 j + 1) / (2 n + 2)` with
`j < n`, run through upwards, and their mirror images on the lower line, run through
downwards; the intervals have the half-length `1 / (4 n + 4)`.  The first `n` indices are the
intervals of the upper line. -/
def stdStackPts (n : ℕ) (i : Fin (2 * n)) : ℝ → E3 :=
  linePt (if (i : ℕ) < n then 1 else -1) ((2 * ((i : ℕ) % n : ℕ) + 1) / (2 * (n + 1)))
    (1 / (4 * (n + 1)))

/-- **The standard framed points can be stacked.** -/
theorem isStackPts_stdStackPts (n : ℕ) : IsStackPts (stdStackPts n) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine isStackPts_linePt (e := fun i : Fin (2 * n) => if (i : ℕ) < n then 1 else -1)
    (c := fun i : Fin (2 * n) => (2 * ((i : ℕ) % n : ℕ) + 1) / (2 * (n + 1)))
    (w := 1 / (4 * (n + 1))) (by positivity) (fun i => ?_) (fun i => ?_) (fun i j hij hne => ?_)
    fun i => ?_
  · by_cases h : (i : ℕ) < n <;> simp [h]
  · have hi := i.2
    have hin : ((i : ℕ) % n : ℕ) + 1 ≤ n := Nat.succ_le_of_lt (Nat.mod_lt _ (by omega))
    have hin' : (((i : ℕ) % n : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hin
    have h0 : (0 : ℝ) ≤ (((i : ℕ) % n : ℕ) : ℝ) := Nat.cast_nonneg _
    constructor
    · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · rw [div_add_div _ _ (by positivity) (by positivity), div_lt_one (by positivity)]
      nlinarith
  · -- two intervals of one line
    have hmod : (i : ℕ) % n ≠ (j : ℕ) % n := by
      intro h
      apply hne
      have hi := i.2
      have hj := j.2
      by_cases h1 : (i : ℕ) < n <;> by_cases h2 : (j : ℕ) < n
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
        exact Fin.ext h
      · simp [h1, h2] at hij
        norm_num at hij
      · simp [h1, h2] at hij
        norm_num at hij
      · have e1 : (i : ℕ) % n = (i : ℕ) - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have e2 : (j : ℕ) % n = (j : ℕ) - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [e1, e2] at h
        exact Fin.ext (by omega)
    have hdiff : (1 : ℝ) ≤ |(((i : ℕ) % n : ℕ) : ℝ) - (((j : ℕ) % n : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne hmod with h | h
      · have : (((i : ℕ) % n : ℕ) : ℝ) + 1 ≤ (((j : ℕ) % n : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have : (((j : ℕ) % n : ℕ) : ℝ) + 1 ≤ (((i : ℕ) % n : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt h
        rw [abs_of_nonneg (by linarith)]
        linarith
    have e3 : (2 * (((i : ℕ) % n : ℕ) : ℝ) + 1) / (2 * ((n : ℝ) + 1)) -
        (2 * (((j : ℕ) % n : ℕ) : ℝ) + 1) / (2 * ((n : ℝ) + 1)) =
        ((((i : ℕ) % n : ℕ) : ℝ) - (((j : ℕ) % n : ℕ) : ℝ)) / ((n : ℝ) + 1) := by
      field_simp
      ring
    show 2 * (1 / (4 * ((n : ℝ) + 1))) <
      |(2 * (((i : ℕ) % n : ℕ) : ℝ) + 1) / (2 * ((n : ℝ) + 1)) -
        (2 * (((j : ℕ) % n : ℕ) : ℝ) + 1) / (2 * ((n : ℝ) + 1))|
    rw [e3, abs_div, abs_of_pos hn, lt_div_iff₀ hn]
    have : 2 * (1 / (4 * ((n : ℝ) + 1))) * ((n : ℝ) + 1) = 1 / 2 := by
      field_simp
      norm_num
    rw [this]
    linarith
  · -- the mirror image
    have hi := i.2
    by_cases h : (i : ℕ) < n
    · refine ⟨⟨(i : ℕ) + n, by omega⟩, ?_, ?_⟩
      · simp [h]
      · have : ((i : ℕ) + n) % n = (i : ℕ) % n := Nat.add_mod_right _ _
        simp only [this]
    · refine ⟨⟨(i : ℕ) - n, by omega⟩, ?_, ?_⟩
      · have h' : (i : ℕ) - n < n := by omega
        simp [h, h']
      · have : ((i : ℕ) - n) % n = (i : ℕ) % n := by
          rw [Nat.mod_eq_sub_mod (by omega : n ≤ (i : ℕ))]
        simp only [this]

/-- **For every `n` there are `2 n` framed points of the cylinder that can be stacked.** -/
theorem exists_isStackPts (n : ℕ) : ∃ ξ : Fin (2 * n) → ℝ → E3, IsStackPts ξ :=
  ⟨stdStackPts n, isStackPts_stdStackPts n⟩

/-- **The stack of two units is the unit**: for framed points that can be stacked, the stack of
two copies of their straight link is their straight link. -/
theorem stackSet_straightSet {k : ℕ} {ξ : Fin k → ℝ → E3} (hξ : IsStackPts ξ) :
    stackSet (straightSet ξ) (straightSet ξ) = straightSet ξ := by
  rw [straightSet_eq_lineSet hξ, stackSet, stackUp_image_lineSet, stackDown_image_lineSet,
    ← lineSet_union]
  congr 1
  ext v
  simp only [mem_union, mem_image, mem_Icc]
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · intro hv
    rcases le_total 0 v with h | h
    · exact Or.inl ⟨2 * v - 1, ⟨by linarith, by linarith [hv.2]⟩, by ring⟩
    · exact Or.inr ⟨2 * v + 1, ⟨by linarith [hv.1], by linarith⟩, by ring⟩

end RelKauffmanCylinder

end Skein
