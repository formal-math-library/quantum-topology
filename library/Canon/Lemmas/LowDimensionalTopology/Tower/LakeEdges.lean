/-
Edges between the marked ends of one cell.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapsedCells
import Canon.Lemmas.LowDimensionalTopology.Tower.EdgeLevels

/-!
# Edges between marked ends of a cell

A corner of the cell of a position with weight over one half at an end of an edge of at most two
intervals is joined to that end by a path outside the open bands, so the end is in the cell. Two
ends in one cell bound an edge that no disc crosses.

## Main results

* `LowDimensionalTopology.Tower.vertex_mem_cutBody_of_mark`: the end nearer to the corner is in the cell.
* `LowDimensionalTopology.Tower.edgeGaps_eq_one_of_marks`: the edge between two such ends has one interval.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {N : ℕ} {V : τ → Fin 4 → Fin N} {x : τ × Fin 10 → ℕ}

/-- A corner of a cell with weight over one half at an end lies on an edge at that end. -/
theorem exists_positionPoint_eq_edgePoint (c : Σ t : τ, Position x t)
    (j : CutCorner (positionCuts c.2)) {a : Fin 4} (ha : 1 / 2 < positionPoint c j a) :
    ∃ e, e ≠ a ∧ positionPoint c j = edgePoint a e (positionPoint c j e) := by
  obtain ⟨e, hea, hz⟩ : ∃ e, e ≠ a ∧ ∀ i, i ≠ a → i ≠ e → positionPoint c j i = 0 := by
    rcases j with ⟨b, hb⟩ | ⟨⟨q, b, b'⟩, hq⟩
    · obtain rfl : a = b := by
        by_contra hne
        simp [positionPoint, cutPoint, hne] at ha
        linarith
      obtain ⟨e, he⟩ := exists_ne a
      exact ⟨e, he, fun i hi _ => Pi.single_eq_of_ne hi _⟩
    · have hbb : b ≠ b' := fun h => by subst h; linarith [hq.1, hq.2.1]
      have hz := (edgeZero_apply (l := positionCuts c.2 q) hbb).2.2
      rcases eq_or_ne a b with rfl | hab
      · exact ⟨b', hbb.symm, hz⟩
      rcases eq_or_ne a b' with rfl | hab'
      · exact ⟨b, hbb, fun i hi hi' => hz i hi' hi⟩
      · have h0 : positionPoint c (.inr ⟨(q, b, b'), hq⟩) a = 0 := hz a hab hab'
        linarith
  have hsum : ∑ i, positionPoint c j i = 1 := cutPoint_mem j
  rw [← Finset.sum_subset (Finset.subset_univ {a, e}) fun i _ hi => hz i
    (fun h => hi (by simp [h])) (fun h => hi (by simp [h])), Finset.sum_pair hea.symm] at hsum
  obtain ⟨h₁, h₂, h₃⟩ := edgePoint_apply hea.symm (positionPoint c j e)
  refine ⟨e, hea, funext fun i => ?_⟩
  rcases eq_or_ne i a with rfl | hia
  · rw [h₁]; linarith
  rcases eq_or_ne i e with rfl | hie
  · exact h₂.symm
  · rw [h₃ i hia hie, hz i hia hie]

/-- **The end nearer to a corner on an edge of at most two intervals is in the cell.** -/
theorem vertex_mem_cutBody_of_mark (hx : IsDiscNumbers x) (c : Σ t : τ, Position x t)
    (j : CutCorner (positionCuts c.2)) {a : Fin 4}
    (hg : ∀ e, e ≠ a → positionPoint c j e ≠ 0 → edgeGaps x c.1 a e ≤ 2)
    (ha : 1 / 2 < positionPoint c j a) : Pi.single a 1 ∈ cutBody (positionCuts c.2) := by
  obtain ⟨e, hea, hP⟩ := exists_positionPoint_eq_edgePoint c j ha
  have hbody : positionPoint c j ∈ cutBody (positionCuts c.2) := cutPoint_mem_cutBody j
  have hs0 : 0 ≤ positionPoint c j e := (mem_stdSimplex_of_mem_cutBody hbody).1 e
  have hs : positionPoint c j e < 1 / 2 := by
    rw [hP, (edgePoint_apply hea.symm _).1] at ha
    linarith
  have key := mem_cutBody_of_segment (y := ⟨_, mem_stdSimplex_of_mem_cutBody hbody⟩)
    (z := ⟨edgePoint a e 0, edgePoint_mem hea.symm le_rfl zero_le_one⟩) hbody
    fun w r hr hw => ?_
  · simpa [edgePoint] using key
  have hw' : (w : Fin 4 → ℝ) = edgePoint a e ((1 - r) * positionPoint c j e) := by
    refine hw.trans ((congrArg (fun P => (1 - r) • P + r • edgePoint a e 0) hP).trans ?_)
    rw [edgePoint_line, mul_zero, add_zero]
  refine notMem_flatBand_edgePoint hx hea.symm hw' fun i hi => ?_
  rcases eq_or_ne (positionPoint c j e) 0 with h0 | h0
  · rw [h0, mul_zero, zero_mul, zero_sub, abs_neg, abs_of_pos (by positivity)]
    linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have h2 := hg e hea h0
  obtain rfl : i = 0 := by omega
  have hN : edgeGaps x c.1 a e = 2 := by omega
  have hoff := notMem_flatBand_of_mem_cutBody
    (y := ⟨_, mem_stdSimplex_of_mem_cutBody hbody⟩) hbody
  rw [mem_flatBand_edgePoint hx hea.symm (R := {r : ℝ | |r| < 1 / 4})
    (fun r hr => by simpa using hr)
    (fun r hr => lt_trans (show |r| < 1 / 4 from hr) (by norm_num)) (s := positionPoint c j e)
    hP] at hoff
  push Not at hoff
  have hoff0 := hoff 0 hi
  simp only [mem_ofPred_eq, not_lt, hN, Nat.cast_ofNat, Nat.cast_zero, zero_add] at hoff0 ⊢
  have h38 : positionPoint c j e ≤ 3 / 8 := by
    rw [abs_of_neg (by linarith)] at hoff0
    linarith
  have hle : (1 - r) * positionPoint c j e ≤ 3 / 8 :=
    (mul_le_of_le_one_left hs0 (by linarith [hr.1])).trans h38
  rw [abs_of_neg (by linarith)]
  linarith

/-- **An edge between two marked ends of one cell has one interval.** -/
theorem edgeGaps_eq_one_of_marks (h : IsLabelledNumbers V x) (c : Σ t : τ, Position x t)
    {j j' : CutCorner (positionCuts c.2)} {a a' : Fin 4} (hne : a ≠ a')
    (hg : ∀ e, e ≠ a → positionPoint c j e ≠ 0 → edgeGaps x c.1 a e ≤ 2)
    (hg' : ∀ e, e ≠ a' → positionPoint c j' e ≠ 0 → edgeGaps x c.1 a' e ≤ 2)
    (ha : 1 / 2 < positionPoint c j a) (ha' : 1 / 2 < positionPoint c j' a') :
    edgeGaps x c.1 a a' = 1 := by
  have hA := vertex_mem_cutBody_of_mark h.numbers c j hg ha
  have hA' := vertex_mem_cutBody_of_mark h.numbers c j' hg' ha'
  have hpos := edgeGaps_pos (x := x) (t := c.1) hne
  by_contra hone
  have h2 : 2 ≤ edgeGaps x c.1 a a' := by omega
  set n : ℕ := edgeGaps x c.1 a a' with hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hpos
  have hs1 : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn0]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hpos.ne'
  have hy := edgePoint_mem hne (one_div_nonneg.2 hn0.le) hs1
  refine notMem_flatBand_of_mem_cutBody (p := c.2) (y := ⟨_, hy⟩) ⟨hy.2, ?_⟩ ?_
  · rintro (i | q)
    · exact hy.1 i
    · have hq := hA.2 (.inr q)
      have hq' := hA'.2 (.inr q)
      simp only [cutForm, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at hq hq'
      show 0 ≤ ∑ i, edgePoint a a' (1 / (n : ℝ)) i * positionCuts c.2 q i
      rw [sum_edgePoint_mul]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 hs1) hq) (mul_nonneg (by positivity) hq')
  · rw [mem_flatBand_edgePoint h.numbers hne (R := {r : ℝ | |r| < 1 / 4})
      (fun r hr => by simpa using hr)
      (fun r hr => lt_trans (show |r| < 1 / 4 from hr) (by norm_num)) (s := 1 / (n : ℝ)) rfl]
    refine ⟨0, h2, ?_⟩
    rw [mem_ofPred_eq, ← hn, one_div, inv_mul_cancel₀ hn0.ne']
    norm_num

end LowDimensionalTopology.Tower
