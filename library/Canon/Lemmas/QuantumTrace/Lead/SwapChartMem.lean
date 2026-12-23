/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.SwapChartRuled
import Canon.Lemmas.Skein.Wall.StrandParam

/-!
# Which points of a family of arcs lie in a thin ruled chart

A swap chart of two ends `a`, `b` of a family of arcs (`Skein.IsSwapChart`) must meet the arcs
only along the two lines of `a` and `b` and near other ends on the same side.  This file proves
the planar core of this property for the ruled map (`Skein.ruledMap`) between the arcs of `a`
and `b`, read from their ends in plane coordinates whose second coordinate is the depth below
the side: under the estimates `Skein.IsRuledBound` the image of the standard half-disc has
depth less than `4 * c`, so that the arcs reach it only near their ends of depth zero, and the
arcs of `a` and `b`, which leave the side at a definite rate, reach it only along their lines.

## Main statements

* `Skein.IsRuledBound.mem_imp`: the points of the arcs in the image of the standard half-disc
  under the ruled map.
-/

open Set

noncomputable section

namespace Skein

open KRel (fromEnd)

/-- **The arcs enter a thin ruled chart only along its two lines or near an end on the side.**
Let `q j` be arcs in plane coordinates, let the ruled map between the arcs of the ends `a` and
`b`, read from these ends with the speeds `c / a'` and `c / b'`, satisfy the estimates
`Skein.IsRuledBound`, let the depths of these two arcs at the distance `s ≤ s₀` from their ends
be at least `19 / 20 * (a' * s)` and `19 / 20 * (b' * s)`, and let an arc be at a depth less
than `μ ≥ 4 * c` only within `δ ≤ min s₀ (1 / 3)` of an end of depth zero.  If the point `q j t`
is the image under the ruled map of a point `x` of the standard half-disc, then it lies on the
line of `a`, or on the line of `b`, or within `1 / 3` of an end of depth zero other than `a` and
`b`. -/
theorem IsRuledBound.mem_imp {n : ℕ} {q : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    {a b : Fin n × Bool} {φ : ℝ → ℝ} {a' b' c Λ m s₀ δ μ : ℝ}
    (h : IsRuledBound φ (fun s => q a.1 (fromEnd a.2 s) 0) (fun s => q a.1 (fromEnd a.2 s) 1)
      (fun s => q b.1 (fromEnd b.2 s) 0) (fun s => q b.1 (fromEnd b.2 s) 1)
      (c / a') (c / b') c Λ m)
    (ha : 0 < a') (hb : 0 < b')
    (hφa : φ (-1) = q a.1 (endParam a.2) 0) (hφb : φ 1 = q b.1 (endParam b.2) 0)
    (hsa : ∀ s ∈ Icc 0 s₀, 19 / 20 * (a' * s) ≤ q a.1 (fromEnd a.2 s) 1)
    (hsb : ∀ s ∈ Icc 0 s₀, 19 / 20 * (b' * s) ≤ q b.1 (fromEnd b.2 s) 1)
    (hδ : δ ≤ s₀) (hδ' : δ ≤ 1 / 3) (hc : 4 * c ≤ μ)
    (hμ : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, q j t 1 < μ →
      ∃ e : Bool, q j (endParam e) 1 = 0 ∧ |t - endParam e| < δ)
    {j : Fin n} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 ≤ x 0) (hx : ∀ k, |x k| ≤ 3)
    (hq : q j t = ruledMap φ (fun s => q a.1 (fromEnd a.2 s) 0)
      (fun s => q a.1 (fromEnd a.2 s) 1) (fun s => q b.1 (fromEnd b.2 s) 0)
      (fun s => q b.1 (fromEnd b.2 s) 1) (c / a') (c / b') x) :
    (j = a.1 ∧ ∃ y ∈ Icc (0 : ℝ) 3, t = fromEnd a.2 (c / a' * y)) ∨
    (j = b.1 ∧ ∃ y ∈ Icc (0 : ℝ) 3, t = fromEnd b.2 (c / b' * y)) ∨
    ∃ e : Bool, (j, e) ≠ a ∧ (j, e) ≠ b ∧ |t - endParam e| ≤ 1 / 3 ∧
      q j (endParam e) 1 = 0 := by
  have hcpos := h.c_pos
  have hx3 : x 0 ≤ 3 := (abs_le.1 (hx 0)).2
  have hxQ : x ∈ swapSquare := ⟨hx0, by linarith, (hx 1).trans (by norm_num)⟩
  -- the image of the standard half-disc has depth less than `4 * c`
  have hdep : q j t 1 ≤ 18 / 5 * c := by
    have h1 := (abs_le.1 (h.abs_apply_one_sub_le hxQ)).2
    rw [← hq] at h1
    have h2 : (1 + |x 1|) * (c / 20 * x 0) ≤ 4 * (c / 20 * 3) := by
      have := hx 1
      have hc3 : c / 20 * x 0 ≤ c / 20 * 3 := by nlinarith
      have hnn : 0 ≤ c / 20 * x 0 := by positivity
      nlinarith
    nlinarith
  obtain ⟨e, he0, het⟩ := hμ j t ht (by linarith)
  -- near the end `a` or `b` the point lies on the line of the chart
  have hcase : ∀ (p : Fin n × Bool) (p' y₁ : ℝ), (j, e) = p → 0 < p' → |y₁| ≤ 4 →
      (∀ s ∈ Icc 0 s₀, 19 / 20 * (p' * s) ≤ q p.1 (fromEnd p.2 s) 1) →
      (∀ y ∈ Icc (0 : ℝ) 4, ruledMap φ (fun s => q a.1 (fromEnd a.2 s) 0)
        (fun s => q a.1 (fromEnd a.2 s) 1) (fun s => q b.1 (fromEnd b.2 s) 0)
        (fun s => q b.1 (fromEnd b.2 s) 1) (c / a') (c / b') !₂[y, y₁] =
          q p.1 (fromEnd p.2 (c / p' * y))) →
      ∃ y ∈ Icc (0 : ℝ) 3, t = fromEnd p.2 (c / p' * y) := by
    intro p p' y₁ hp hp' hy₁ hs hline
    subst hp
    have hcp : 0 < c / p' := div_pos hcpos hp'
    have hτt : t = fromEnd e (fromEnd e t) := (KRel.fromEnd_fromEnd e t).symm
    have hτ0 : 0 ≤ fromEnd e t := (KRel.fromEnd_mem_Icc e ht).1
    have hτδ : fromEnd e t < δ := by
      have h := abs_lt.1 het
      cases e
      · simp only [endParam, cond_false, sub_zero] at h
        simp only [KRel.fromEnd_false]
        exact h.2
      · simp only [endParam, cond_true] at h
        simp only [KRel.fromEnd_true]
        linarith [h.1]
    -- the depth of the arc at this distance from the end
    have h1 : 19 / 20 * (p' * fromEnd e t) ≤ q j t 1 := by
      have := hs (fromEnd e t) ⟨hτ0, hτδ.le.trans hδ⟩
      rwa [← hτt] at this
    have h4 : fromEnd e t / (c / p') < 4 := by
      rw [div_lt_iff₀ hcp, ← mul_div_assoc, lt_div_iff₀ hp']
      nlinarith
    have hy : fromEnd e t / (c / p') ∈ Icc (0 : ℝ) 4 := ⟨div_nonneg hτ0 hcp.le, h4.le⟩
    have e1 := hline _ hy
    rw [mul_div_cancel₀ _ hcp.ne', ← hτt] at e1
    have hyQ : (!₂[fromEnd e t / (c / p'), y₁] : EuclideanSpace ℝ (Fin 2)) ∈ swapSquare :=
      ⟨by simpa using hy.1, by simpa using hy.2, by simpa using hy₁⟩
    have e2 := h.injOn hyQ hxQ (e1.trans hq)
    have h0 : x 0 = fromEnd e t / (c / p') := by
      rw [← e2]
      simp
    refine ⟨fromEnd e t / (c / p'), ⟨hy.1, by rw [← h0]; exact hx3⟩, ?_⟩
    rw [mul_div_cancel₀ _ hcp.ne']
    exact hτt
  by_cases hea : (j, e) = a
  · refine Or.inl ⟨congrArg Prod.fst hea, hcase a a' (-1) hea ha (by norm_num) hsa fun y _ => ?_⟩
    rw [ruledMap_of_apply_one_eq_neg_one (c / a') (c / b')
      (by rw [hφa, KRel.fromEnd_zero]) (x := !₂[y, -1]) (by simp)]
    ext i
    fin_cases i <;> simp
  by_cases heb : (j, e) = b
  · refine Or.inr (Or.inl ⟨congrArg Prod.fst heb,
      hcase b b' 1 heb hb (by norm_num) hsb fun y _ => ?_⟩)
    rw [ruledMap_of_apply_one_eq_one (c / a') (c / b')
      (by rw [hφb, KRel.fromEnd_zero]) (x := !₂[y, 1]) (by simp)]
    ext i
    fin_cases i <;> simp
  exact Or.inr (Or.inr ⟨e, hea, heb, het.le.trans hδ', he0⟩)

end Skein
