/-
A path in the unit square from between the ends of a path with both ends on one side.
-/
import Canon.Lemmas.Skein.Punctured.Planar

/-!
# Paths in the unit square with end points on one side

A path in the closed unit square both of whose end points lie on one side of the square cuts off
the segment between them: a second path in the square which starts on this segment, strictly
between the end points, and ends on the boundary of the square off the segment, meets the first
path.  This is the case of linked end points in which one of the paths has both end points on
one side.

## Main results

* `Skein.Punctured.exists_perimPoint_eq`: every point of the boundary of the unit square is a
  value of `Skein.Punctured.perimPoint` on `[0, 4)`.
* `Skein.Punctured.exists_perimPoint_side`: two points on one side of the unit square lie on an
  affine piece `u ↦ A + u • D`, `0 ≤ u ≤ 1`, of `Skein.Punctured.perimPoint`.
* `Skein.Punctured.exists_eq_of_mem_openSegment`: the two paths have a common point.
-/

open Set

noncomputable section

namespace Skein.Punctured

/-- A point of the closed unit square has coordinates between `0` and `1`. -/
theorem mem_Icc_zero_one_prod_iff {p : ℝ × ℝ} :
    p ∈ Icc (0 : ℝ × ℝ) 1 ↔ (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  rw [mem_Icc, Prod.le_def, Prod.le_def]
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one]
  tauto

/-- Every point of the boundary of the unit square is the value of `perimPoint` at a parameter
in `[0, 4)`. -/
theorem exists_perimPoint_eq {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1)
    (hb : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) : ∃ s ∈ Ico (0 : ℝ) 4, perimPoint s = p := by
  obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := mem_Icc_zero_one_prod_iff.1 hp
  have hbot : p.2 = 0 → ∃ s ∈ Ico (0 : ℝ) 4, perimPoint s = p := fun h =>
    ⟨p.1, ⟨hx0, by linarith⟩, (perimPoint_bottom ⟨hx0, hx1⟩).trans (Prod.ext rfl h.symm)⟩
  rcases hb with h | h | h | h
  · by_cases hy : p.2 = 0
    · exact hbot hy
    · have hy' : 0 < p.2 := lt_of_le_of_ne hy0 (Ne.symm hy)
      exact ⟨4 - p.2, ⟨by linarith, by linarith⟩,
        (perimPoint_left ⟨hy0, hy1⟩).trans (Prod.ext h.symm rfl)⟩
  · exact ⟨1 + p.2, ⟨by linarith, by linarith⟩,
      (perimPoint_right ⟨hy0, hy1⟩).trans (Prod.ext h.symm rfl)⟩
  · exact hbot h
  · exact ⟨3 - p.1, ⟨by linarith, by linarith⟩,
      (perimPoint_top ⟨hx0, hx1⟩).trans (Prod.ext rfl h.symm)⟩

/-- Two points on one side of the unit square lie on an affine piece of the parametrisation
`perimPoint` of the boundary: for some `j` in `[0, 3]` and vectors `A`, `D`, the point
`perimPoint (j + u)` is `A + u • D` for `0 ≤ u ≤ 1`, and both points are of this form. -/
theorem exists_perimPoint_side {p q : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ × ℝ) 1)
    (hside : (p.1 = q.1 ∧ (p.1 = 0 ∨ p.1 = 1)) ∨ (p.2 = q.2 ∧ (p.2 = 0 ∨ p.2 = 1))) :
    ∃ (j : ℝ) (A D : ℝ × ℝ) (u₀ u₁ : ℝ), 0 ≤ j ∧ j ≤ 3 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, perimPoint (j + u) = A + u • D) ∧ u₀ ∈ Icc (0 : ℝ) 1 ∧
      u₁ ∈ Icc (0 : ℝ) 1 ∧ p = A + u₀ • D ∧ q = A + u₁ • D := by
  obtain ⟨⟨hpx0, hpx1⟩, hpy0, hpy1⟩ := mem_Icc_zero_one_prod_iff.1 hp
  obtain ⟨⟨hqx0, hqx1⟩, hqy0, hqy1⟩ := mem_Icc_zero_one_prod_iff.1 hq
  rcases hside with ⟨hpq, h | h⟩ | ⟨hpq, h | h⟩
  · -- the left side
    refine ⟨3, (0, 1), (0, -1), 1 - p.2, 1 - q.2, by norm_num, le_refl _, fun u hu => ?_,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · have h1 : (3 : ℝ) + u = 4 - (1 - u) := by ring
      rw [h1, perimPoint_left ⟨by linarith [hu.2], by linarith [hu.1]⟩]
      ext <;> simp
      ring
    · ext <;> simp [h]
    · ext <;> simp [← hpq, h]
  · -- the right side
    refine ⟨1, (1, 0), (0, 1), p.2, q.2, by norm_num, by norm_num, fun u hu => ?_,
      ⟨hpy0, hpy1⟩, ⟨hqy0, hqy1⟩, ?_, ?_⟩
    · rw [perimPoint_right hu]
      ext <;> simp
    · ext <;> simp [h]
    · ext <;> simp [← hpq, h]
  · -- the bottom side
    refine ⟨0, (0, 0), (1, 0), p.1, q.1, le_refl _, by norm_num, fun u hu => ?_,
      ⟨hpx0, hpx1⟩, ⟨hqx0, hqx1⟩, ?_, ?_⟩
    · rw [zero_add, perimPoint_bottom hu]
      ext <;> simp
    · ext <;> simp [h]
    · ext <;> simp [← hpq, h]
  · -- the top side
    refine ⟨2, (1, 1), (-1, 0), 1 - p.1, 1 - q.1, by norm_num, by norm_num, fun u hu => ?_,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · have h1 : (2 : ℝ) + u = 3 - (1 - u) := by ring
      rw [h1, perimPoint_top ⟨by linarith [hu.2], by linarith [hu.1]⟩]
      ext <;> simp
      ring
    · ext <;> simp [h]
    · ext <;> simp [← hpq, h]

/-- The case of `exists_eq_of_mem_openSegment` in which the end points of the first path are
met in this order when the side is run through counterclockwise: they are `A + u₀ • D` and
`A + u₁ • D` with `u₀ < u₁` on an affine piece `u ↦ A + u • D` of `perimPoint`. -/
theorem exists_eq_of_mem_openSegment_of_lt {P Q : ℝ → ℝ × ℝ} (hP : ContinuousOn P (Icc 0 1))
    (hQ : ContinuousOn Q (Icc 0 1)) (hPs : ∀ t ∈ Icc (0 : ℝ) 1, P t ∈ Icc (0 : ℝ × ℝ) 1)
    (hQs : ∀ t ∈ Icc (0 : ℝ) 1, Q t ∈ Icc (0 : ℝ × ℝ) 1) {j : ℝ} {A D : ℝ × ℝ} {u₀ u₁ : ℝ}
    (hj0 : 0 ≤ j) (hj3 : j ≤ 3) (hA : ∀ u ∈ Icc (0 : ℝ) 1, perimPoint (j + u) = A + u • D)
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hu₁ : u₁ ∈ Icc (0 : ℝ) 1) (hlt : u₀ < u₁)
    (hP0 : P 0 = A + u₀ • D) (hP1 : P 1 = A + u₁ • D)
    (hQ0 : Q 0 ∈ openSegment ℝ (P 0) (P 1))
    (hQ1 : (Q 1).1 = 0 ∨ (Q 1).1 = 1 ∨ (Q 1).2 = 0 ∨ (Q 1).2 = 1)
    (hQ1' : Q 1 ∉ segment ℝ (P 0) (P 1)) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1, P t = Q t' := by
  -- the start of `Q` on the side
  obtain ⟨α, β, hα, hβ, hαβ, hq⟩ := hQ0
  have hub0 : u₀ < α * u₀ + β * u₁ := by
    have h := mul_pos hβ (sub_pos.2 hlt)
    rw [show α = 1 - β by linarith]
    linarith
  have hub1 : α * u₀ + β * u₁ < u₁ := by
    have h := mul_pos hα (sub_pos.2 hlt)
    rw [show β = 1 - α by linarith]
    linarith
  have hQ0' : Q 0 = A + (α * u₀ + β * u₁) • D := by
    rw [← hq, hP0, hP1]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linear_combination A.1 * hαβ
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linear_combination A.2 * hαβ
  -- the end of `Q` on the boundary
  obtain ⟨s, hs, hsQ⟩ := exists_perimPoint_eq (hQs 1 (right_mem_Icc.2 zero_le_one)) hQ1
  obtain ⟨t, hta, hta4, htQ⟩ : ∃ t, j + u₀ ≤ t ∧ t < j + u₀ + 4 ∧ perimPoint t = Q 1 := by
    by_cases h : j + u₀ ≤ s
    · exact ⟨s, h, by linarith [hs.2, hu₀.1], hsQ⟩
    · exact ⟨s + 4, by linarith [hs.1, hu₀.2], by linarith [not_le.1 h],
        (perimPoint_add_four s).trans hsQ⟩
  have ht : j + u₁ < t := by
    by_contra hle
    have hle' : t ≤ j + u₁ := not_lt.1 hle
    apply hQ1'
    have hu : t - j ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu₀.1], by linarith [hu₁.2]⟩
    have ht' : perimPoint t = A + (t - j) • D := by
      have := hA (t - j) hu
      rwa [add_sub_cancel] at this
    have hne : u₁ - u₀ ≠ 0 := (sub_pos.2 hlt).ne'
    have hθ : (t - j - u₀) / (u₁ - u₀) * (u₁ - u₀) = t - j - u₀ := div_mul_cancel₀ _ hne
    refine ⟨1 - (t - j - u₀) / (u₁ - u₀), (t - j - u₀) / (u₁ - u₀), ?_, ?_, by ring, ?_⟩
    · rw [sub_nonneg, div_le_one (sub_pos.2 hlt)]
      linarith
    · exact div_nonneg (by linarith) (sub_pos.2 hlt).le
    · rw [← htQ, ht', hP0, hP1]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linear_combination D.1 * hθ
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linear_combination D.2 * hθ
  exact exists_eq_of_linked hP hQ hPs hQs (hP0.trans (hA u₀ hu₀).symm)
    (hP1.trans (hA u₁ hu₁).symm)
    (hQ0'.trans (hA _ ⟨by linarith [hu₀.1], by linarith [hu₁.2]⟩).symm) htQ.symm
    (by linarith) (by linarith) ht hta4

/-- **A path from between the ends of a path on one side.**  Let `P` and `Q` be paths in the
closed unit square.  If the end points of `P` lie on one side of the square, `Q` starts strictly
between them on this side and ends at a point of the boundary of the square which does not lie
on the segment between the end points of `P`, then the two paths have a common point. -/
theorem exists_eq_of_mem_openSegment {P Q : ℝ → ℝ × ℝ} (hP : ContinuousOn P (Icc 0 1))
    (hQ : ContinuousOn Q (Icc 0 1)) (hPs : ∀ t ∈ Icc (0 : ℝ) 1, P t ∈ Icc (0 : ℝ × ℝ) 1)
    (hQs : ∀ t ∈ Icc (0 : ℝ) 1, Q t ∈ Icc (0 : ℝ × ℝ) 1)
    (hside : ((P 0).1 = (P 1).1 ∧ ((P 0).1 = 0 ∨ (P 0).1 = 1)) ∨
      ((P 0).2 = (P 1).2 ∧ ((P 0).2 = 0 ∨ (P 0).2 = 1)))
    (hQ0 : Q 0 ∈ openSegment ℝ (P 0) (P 1))
    (hQ1 : (Q 1).1 = 0 ∨ (Q 1).1 = 1 ∨ (Q 1).2 = 0 ∨ (Q 1).2 = 1)
    (hQ1' : Q 1 ∉ segment ℝ (P 0) (P 1)) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1, P t = Q t' := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨j, A, D, u₀, u₁, hj0, hj3, hA, hu₀, hu₁, hP0, hP1⟩ :=
    exists_perimPoint_side (hPs 0 h0) (hPs 1 h1) hside
  rcases lt_trichotomy u₀ u₁ with hlt | heq | hgt
  · exact exists_eq_of_mem_openSegment_of_lt hP hQ hPs hQs hj0 hj3 hA hu₀ hu₁ hlt hP0 hP1 hQ0
      hQ1 hQ1'
  · -- the end points of `P` coincide, and `Q` starts there
    have hPP : P 0 = P 1 := by rw [hP0, hP1, heq]
    rw [← hPP, openSegment_same] at hQ0
    exact ⟨0, h0, 0, h0, (mem_singleton_iff.1 hQ0).symm⟩
  · -- the path `P` is run through backwards
    have hsub : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hP' : ContinuousOn (fun t => P (1 - t)) (Icc 0 1) :=
      hP.comp (continuous_const.sub continuous_id).continuousOn hsub
    have hP0' : (fun t => P (1 - t)) 0 = A + u₁ • D := by
      show P (1 - 0) = A + u₁ • D
      rw [sub_zero, hP1]
    have hP1' : (fun t => P (1 - t)) 1 = A + u₀ • D := by
      show P (1 - 1) = A + u₀ • D
      rw [sub_self, hP0]
    have hQ0' : Q 0 ∈ openSegment ℝ ((fun t => P (1 - t)) 0) ((fun t => P (1 - t)) 1) := by
      show Q 0 ∈ openSegment ℝ (P (1 - 0)) (P (1 - 1))
      rw [sub_zero, sub_self, openSegment_symm]
      exact hQ0
    have hQ1'' : Q 1 ∉ segment ℝ ((fun t => P (1 - t)) 0) ((fun t => P (1 - t)) 1) := by
      show Q 1 ∉ segment ℝ (P (1 - 0)) (P (1 - 1))
      rw [sub_zero, sub_self, segment_symm]
      exact hQ1'
    obtain ⟨t, ht, t', ht', h⟩ := exists_eq_of_mem_openSegment_of_lt hP' hQ
      (fun t ht => hPs (1 - t) (hsub t ht)) hQs hj0 hj3 hA hu₁ hu₀ hgt hP0' hP1' hQ0' hQ1 hQ1''
    exact ⟨1 - t, hsub t ht, t', ht', h⟩

end Skein.Punctured
