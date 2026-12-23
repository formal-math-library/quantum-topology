import Canon.Other.Proofs.Lemmas.Knot.BlowUpDiagram
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.Basic

/-!
# Diagrams of split unions

A split union of two framed links is drawn by the split union of any diagrams of them: each part
is isotopic to a blackboard framed link, and such isotopies take place far from the other part.

## Main results

* `Canon.SpatialFramedLink.IsSplitUnion.representsFramed_disjointUnion`
-/

noncomputable section

open scoped ContDiff
open Function Set

namespace Canon.SpatialFramedLink

private abbrev E := EuclideanSpace ℝ (Fin 3)

private lemma abs_apply_le (x : E) : |x 0| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le (p := 2) x 0

/-- A split union is drawn by the split union of any diagrams of its parts. -/
theorem IsSplitUnion.representsFramed_disjointUnion {A B L : SpatialFramedLink}
    {D D' : LinkDiagram} (h : A.IsSplitUnion B L) (hD : D.RepresentsFramed A)
    (hD' : D'.RepresentsFramed B) : (D.disjointUnion D').RepresentsFramed L := by
  obtain ⟨A', B', hap, hA, hB, hl, hr, hL⟩ := h
  obtain ⟨K, hK, hKA⟩ := hD
  obtain ⟨K', hK', hKB⟩ := hD'
  obtain ⟨R₁, hA1, hK1, hjA⟩ := ((hKA.trans hA).symm).exists_join
  obtain ⟨R₂, hB2, hK2, hjB⟩ := ((hKB.trans hB).symm).exists_join
  set S := max R₁ 0 + max R₂ 0 + 1 with hS
  have hS' : R₁ < S ∧ R₂ < S ∧ R₁ + R₂ < S ∧ 0 < S := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hS] <;>
      linarith [le_max_left R₁ 0, le_max_right R₁ 0, le_max_left R₂ 0, le_max_right R₂ 0]
  set c : E := EuclideanSpace.single 0 S with hc
  have hc0 : c 0 = S := by simp [hc]
  -- the right-hand part moves away
  set σ := Real.smoothTransition
  have hσ : ∀ u, 0 ≤ σ u := Real.smoothTransition.nonneg
  have ap : ∀ u, A'.IsApart (B'.moved one_ne_zero (σ u • c)) := fun u i j s t e => by
    have h1 := hl i s
    have h2 := hr j t
    rw [e] at h1
    simp only [moved, one_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc0] at h1
    nlinarith [hσ u, hS'.2.2.2]
  have s₁ := join_moved_isIsotopic (a := fun _ => (1 : ℝ)) (c := fun u => σ u • c)
    (fun _ => one_ne_zero) contDiff_const
    (Real.smoothTransition.contDiff.smul contDiff_const) ap
  have hσ1 : σ 1 • c = c := by simp [σ]
  have apc : A'.IsApart (B'.moved one_ne_zero c) := hσ1 ▸ ap 1
  rw [join_congr_right (show B'.moved one_ne_zero (σ 0 • c) = B' by
        simp [σ, moved_one_zero]) (ap 0) hap,
    join_congr_right (show B'.moved one_ne_zero (σ 1 • c) = B'.moved one_ne_zero c by
        rw [hσ1]) (ap 1) apc] at s₁
  set Bc := B'.moved one_ne_zero c
  set F := K.blackboard hK.1.immersed
  set G := K'.blackboard hK'.1.immersed
  have hBc : ∀ j t, R₁ < ‖Bc.curve j t - 0‖ := fun j t => by
    have h1 := abs_apply_le (Bc.curve j t)
    have h2 := hr j t
    have h3 : Bc.curve j t 0 = S + B'.curve j t 0 := by simp [Bc, moved, hc0]
    rw [sub_zero]
    linarith [le_abs_self (Bc.curve j t 0), hS'.1]
  -- the left-hand part becomes a blackboard framed link
  have q₁ : (A'.moved one_ne_zero (0 : E)).IsApart Bc := fun i j s t e =>
    absurd (hA1 i s) (not_le.2 (by
      have := hBc j t
      rw [← e] at this
      simpa [moved] using this))
  have q₂ : (F.moved one_ne_zero (0 : E)).IsApart Bc := fun i j s t e =>
    absurd (hK1 i s) (not_le.2 (by
      have := hBc j t
      rw [← e] at this
      simpa [moved] using this))
  have m₁ := hjA 0 Bc hBc q₁ q₂
  rw [join_congr_left (moved_one_zero A') q₁ apc,
    join_congr_left (moved_one_zero F) q₂ (moved_one_zero F ▸ q₂)] at m₁
  -- so does the right-hand one
  have hFc : ∀ i s, R₂ < ‖F.curve i s - c‖ := fun i s => by
    have h1 := abs_apply_le (F.curve i s - c)
    have h2 := (abs_apply_le (F.curve i s)).trans (hK1 i s)
    have h3 : (F.curve i s - c) 0 = F.curve i s 0 - S := by simp [hc0]
    linarith [neg_abs_le ((F.curve i s - c) 0), le_abs_self (F.curve i s 0), hS'.2.2.1]
  have q₃ : Bc.IsApart F := fun i j s t e => absurd (hB2 i s) (not_le.2 (by
    have := hFc j t
    rw [← e] at this
    simpa [Bc, moved] using this))
  have q₄ : (G.moved one_ne_zero c).IsApart F := fun i j s t e => absurd (hK2 i s) (not_le.2 (by
    have := hFc j t
    rw [← e] at this
    simpa [moved] using this))
  have m₂ := hjB c F hFc q₃ q₄
  have hsep : ∀ i j s t, K.curve i s 0 ≠ c 0 + K'.curve j t 0 := fun i j s t e => by
    have h1 := abs_le.1 ((abs_apply_le (K.curve i s)).trans (hK1 i s))
    have h2 := abs_le.1 ((abs_apply_le (K'.curve j t)).trans (hK2 j t))
    linarith [hS'.2.2.1]
  refine (SpatialFramedLink.representsFramed_disjointUnion c hK hK' q₄.symm hsep).of_isIsotopic ?_
  exact (hL.trans ((((s₁.trans m₁).trans (join_isIsotopic_comm _)).trans m₂).trans
    (join_isIsotopic_comm _))).symm

end Canon.SpatialFramedLink

end
