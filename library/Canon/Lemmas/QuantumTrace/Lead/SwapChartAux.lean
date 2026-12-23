/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BallCompress
import Canon.Lemmas.Skein.TangleEnds

/-!
# Two facts of real analysis for the swap chart

The swap chart of two ends of a family of arcs on one side of a triangle is a thin chart along
the side.  Its construction uses a parametrisation of the side through the two ends, and the
fact that arcs which meet the side only at their ends come near the side only near such an end.

## Main statements

* `Skein.exists_contDiff_swapSide`: a smooth function with negative derivative which takes two
  given values of the open unit interval, in decreasing order, at `-1` and `1`, and all of whose
  values lie in a compact part of the open unit interval.
* `Skein.exists_pos_forall_lt_imp_near_end`: finitely many continuous functions on `[0, 1]`
  which are positive inside the interval are small only near an end at which they vanish.
-/

open scoped ContDiff
open Set

namespace Skein

/-- **The parametrisation of the side.**  For `0 < pb < pa < 1` there is a smooth function `φ`
on the line with negative derivative everywhere, with `φ (-1) = pa` and `φ 1 = pb`, all of whose
values lie in an interval `[lo, hi]` with `0 < lo` and `hi < 1`. -/
theorem exists_contDiff_swapSide {pa pb : ℝ} (hb : 0 < pb) (hab : pb < pa) (ha : pa < 1) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, deriv φ t < 0) ∧ φ (-1) = pa ∧ φ 1 = pb ∧
      ∃ lo hi : ℝ, 0 < lo ∧ hi < 1 ∧ ∀ t, lo ≤ φ t ∧ φ t ≤ hi := by
  have hd : 0 < pa - pb := sub_pos.2 hab
  set μ : ℝ := min pb (1 - pa) with hμ
  have hμ0 : 0 < μ := lt_min hb (sub_pos.2 ha)
  have hμb : μ ≤ pb := min_le_left _ _
  have hμa : μ ≤ 1 - pa := min_le_right _ _
  set ε : ℝ := 3 * μ / (pa - pb) with hε
  have hε0 : 0 < ε := div_pos (mul_pos three_pos hμ0) hd
  have hεd : (pa - pb) * ε = 3 * μ := by
    rw [hε]
    field_simp
  refine ⟨fun t => (pa + pb) / 2 - (pa - pb) / 2 * (compressLine ε (3 * t) / 3), ?_, fun t => ?_,
    ?_, ?_, pb - μ / 2, pa + μ / 2, by linarith, by linarith, fun t => ?_⟩
  · exact contDiff_const.sub (contDiff_const.mul
      (((contDiff_compressLine ε).comp (contDiff_const.mul contDiff_id)).div_const 3))
  · have h1 : HasDerivAt (fun t : ℝ => 3 * t) 3 t := by
      simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => compressLine ε (3 * t))
        (deriv (compressLine ε) (3 * t) * 3) t :=
      ((contDiff_compressLine ε).differentiable (by simp) (3 * t)).hasDerivAt.comp t h1
    have h3 := ((h2.div_const 3).const_mul ((pa - pb) / 2)).const_sub ((pa + pb) / 2)
    rw [h3.deriv]
    have h4 := deriv_compressLine_pos hε0 (3 * t)
    have h5 : 0 < (pa - pb) / 2 * (deriv (compressLine ε) (3 * t) * 3 / 3) := by positivity
    linarith
  · have h : compressLine ε (3 * -1) = 3 * -1 := compressLine_of_abs_le hε0 (by norm_num)
    simp only [h]
    ring
  · have h : compressLine ε (3 * 1) = 3 * 1 := compressLine_of_abs_le hε0 (by norm_num)
    simp only [h]
    ring
  · obtain ⟨h1, h2⟩ := abs_lt.1 (abs_compressLine_lt hε0 (3 * t))
    have hd2 : 0 < (pa - pb) / 2 := by positivity
    have e1 : (pa - pb) / 2 * (compressLine ε (3 * t) / 3) < (pa - pb) / 2 + μ / 2 := by
      have := mul_lt_mul_of_pos_left h2 hd2
      nlinarith
    have e2 : -((pa - pb) / 2 + μ / 2) < (pa - pb) / 2 * (compressLine ε (3 * t) / 3) := by
      have := mul_lt_mul_of_pos_left h1 hd2
      nlinarith
    constructor <;> linarith

/-- **Arcs come near the side only near their ends.**  Let `d j`, for finitely many `j`, be
continuous functions on `[0, 1]` which are nonnegative there and positive inside the interval.
Then for every `δ > 0` there is a bound `μ > 0` such that `d j t < μ` with `t` in `[0, 1]` forces
`t` to lie within `δ` of an end of the interval at which `d j` vanishes. -/
theorem exists_pos_forall_lt_imp_near_end {m : ℕ} {d : Fin m → ℝ → ℝ}
    (hd : ∀ j, ContinuousOn (d j) (Icc 0 1)) (hpos : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, 0 < d j t)
    (hnn : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ d j t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, d j t < μ →
      ∃ e : Bool, d j (endParam e) = 0 ∧ |t - endParam e| < δ := by
  classical
  -- the part of the interval away from the ends at which `d j` vanishes
  set K : Fin m → Set ℝ := fun j =>
    Icc (0 : ℝ) 1 ∩ ⋂ e : Bool, {t | d j (endParam e) = 0 → δ ≤ |t - endParam e|} with hK
  have hKc : ∀ j, IsCompact (K j) := by
    intro j
    refine isCompact_Icc.inter_right (isClosed_iInter fun e => ?_)
    by_cases he : d j (endParam e) = 0
    · have : {t : ℝ | d j (endParam e) = 0 → δ ≤ |t - endParam e|} =
          {t | δ ≤ |t - endParam e|} := by
        ext t
        simp [he]
      rw [this]
      exact isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
    · have : {t : ℝ | d j (endParam e) = 0 → δ ≤ |t - endParam e|} = univ := by
        ext t
        simp [he]
      rw [this]
      exact isClosed_univ
  have hKpos : ∀ j, ∀ t ∈ K j, 0 < d j t := by
    rintro j t ⟨ht, hte⟩
    rcases ht.1.eq_or_lt with h0 | h0
    · refine lt_of_le_of_ne (hnn j t ht) fun h => ?_
      have := mem_iInter.1 hte false (by simpa [endParam, ← h0] using h.symm)
      simp [endParam, ← h0] at this
      linarith
    rcases ht.2.eq_or_lt with h1 | h1
    · refine lt_of_le_of_ne (hnn j t ht) fun h => ?_
      have := mem_iInter.1 hte true (by simpa [endParam, h1] using h.symm)
      simp [endParam, h1] at this
      linarith
    exact hpos j t ⟨h0, h1⟩
  -- a positive lower bound of `d j` on it
  have hμ : ∀ j, ∃ μ : ℝ, 0 < μ ∧ ∀ t ∈ K j, μ ≤ d j t := by
    intro j
    rcases (K j).eq_empty_or_nonempty with hne | hne
    · exact ⟨1, one_pos, fun t ht => by simp [hne] at ht⟩
    · obtain ⟨x, hx, hmin⟩ := (hKc j).exists_isMinOn hne ((hd j).mono inter_subset_left)
      exact ⟨d j x, hKpos j x hx, fun t ht => hmin ht⟩
  choose μ hμ0 hμle using hμ
  have hne : (insert 1 (Finset.univ.image μ)).Nonempty := Finset.insert_nonempty _ _
  refine ⟨(insert 1 (Finset.univ.image μ)).min' hne, ?_, fun j t ht hlt => ?_⟩
  · rcases Finset.mem_insert.1 (Finset.min'_mem _ hne) with h | h
    · rw [h]
      exact one_pos
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
      rw [← hj]
      exact hμ0 j
  · have hle : (insert 1 (Finset.univ.image μ)).min' hne ≤ μ j :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem μ (Finset.mem_univ j)))
    have hnot : t ∉ K j := fun h => not_le.2 (hlt.trans_le hle) (hμle j t h)
    by_contra hcon
    push Not at hcon
    exact hnot ⟨ht, mem_iInter.2 fun e he => hcon e he⟩

end Skein
