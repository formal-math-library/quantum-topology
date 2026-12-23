/-
Weights on the five names of a bistellar flip.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Inv
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Algebra.Monoid

/-!
# Weights in a bistellar flip

A bistellar flip in dimension three splits five names into two non-empty sets `P` and `Pᶜ`. Before
the flip a point has five weights that vanish at some name of `P`, after it five that vanish at some
name of `Pᶜ`. Taking the least weight on `Pᶜ` away from each name there and giving the same total
to `P` in equal parts passes from the first to the second, and the same rule for `Pᶜ` back.

## Main definitions

* `SpineCalculus.Flip.FlipPoint`: the weights on one side of a flip.
* `SpineCalculus.Flip.shift`: the change of weights of a flip.
-/

noncomputable section

open Finset

namespace SpineCalculus.Flip

/-- Five weights of sum one that vanish at a name in `P`: a point before the flip at `P`. -/
def IsFlipPoint (P : Finset (Fin 5)) (u : Fin 5 → ℝ) : Prop :=
  u ∈ stdSimplex ℝ (Fin 5) ∧ ∃ p ∈ P, u p = 0

/-- The points before the flip at `P`. -/
abbrev FlipPoint (P : Finset (Fin 5)) : Type :=
  {u : Fin 5 → ℝ // IsFlipPoint P u}

variable {P : Finset (Fin 5)}

/-- The least weight at a name outside `P`. -/
def least (hP : Pᶜ.Nonempty) (u : Fin 5 → ℝ) : ℝ :=
  Pᶜ.inf' hP u

/-- The change of weights by the flip at `P`. -/
def shift (hP : Pᶜ.Nonempty) (u : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  if i ∈ P then u i + (Pᶜ.card : ℝ) / P.card * least hP u else u i - least hP u

/-- The least weight is continuous. -/
theorem continuous_least (hP : Pᶜ.Nonempty) : Continuous (least hP) :=
  Continuous.finset_inf'_apply hP fun i _ => continuous_apply i

/-- The change of weights is continuous. -/
theorem continuous_shift (hP : Pᶜ.Nonempty) : Continuous (shift hP) := by
  refine continuous_pi fun i => ?_
  unfold shift
  split_ifs
  · exact (continuous_apply i).add (continuous_const.mul (continuous_least hP))
  · exact (continuous_apply i).sub (continuous_least hP)

/-- The least of non-negative weights is non-negative. -/
theorem least_nonneg (hP : Pᶜ.Nonempty) {u : Fin 5 → ℝ} (hu : ∀ i, 0 ≤ u i) :
    0 ≤ least hP u :=
  Finset.le_inf' hP u fun i _ => hu i

/-- A weight that vanishes outside `P` is the least one. -/
theorem least_eq_zero (hP : Pᶜ.Nonempty) {u : Fin 5 → ℝ} (hu : ∀ i, 0 ≤ u i) {q : Fin 5}
    (hq : q ∉ P) (h : u q = 0) : least hP u = 0 :=
  le_antisymm ((Finset.inf'_le u (mem_compl.2 hq)).trans h.le) (least_nonneg hP hu)

/-- Weights that vanish at a name outside `P` are not changed. -/
theorem shift_eq_self (hP : Pᶜ.Nonempty) {u : Fin 5 → ℝ} (hu : ∀ i, 0 ≤ u i) {q : Fin 5}
    (hq : q ∉ P) (h : u q = 0) : shift hP u = u := by
  funext i
  simp [shift, least_eq_zero hP hu hq h]

/-- The flip carries a point before it to one after it. -/
theorem isFlipPoint_shift (hP : Pᶜ.Nonempty) {u : Fin 5 → ℝ} (hu : IsFlipPoint P u) :
    IsFlipPoint Pᶜ (shift hP u) := by
  obtain ⟨⟨h0, h1⟩, p, hp, -⟩ := hu
  have hPcard : (P.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 ⟨p, hp⟩).ne'
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · unfold shift
    split_ifs with h
    · exact add_nonneg (h0 i) (mul_nonneg (by positivity) (least_nonneg hP h0))
    · exact sub_nonneg.2 (Finset.inf'_le u (mem_compl.2 h))
  · have hin : ∀ i ∈ P, shift hP u i = u i + (Pᶜ.card : ℝ) / P.card * least hP u :=
      fun i hi => if_pos hi
    have hout : ∀ i ∈ Pᶜ, shift hP u i = u i - least hP u :=
      fun i hi => if_neg (mem_compl.1 hi)
    rw [← sum_add_sum_compl P, sum_congr rfl hin, sum_congr rfl hout, sum_add_distrib,
      sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← h1,
      ← sum_add_sum_compl P u]
    field_simp
    ring
  · obtain ⟨q, hq, he⟩ := Pᶜ.exists_mem_eq_inf' hP u
    refine ⟨q, hq, ?_⟩
    rw [shift, if_neg (mem_compl.1 hq), least, he, sub_self]

/-- The flip at `Pᶜ` undoes the flip at `P`. -/
theorem shift_shift (hP : Pᶜ.Nonempty) (hP' : Pᶜᶜ.Nonempty) {u : Fin 5 → ℝ}
    (hu : IsFlipPoint P u) : shift hP' (shift hP u) = u := by
  obtain ⟨⟨h0, -⟩, p, hp, hp0⟩ := hu
  set c : ℝ := (Pᶜ.card : ℝ) / P.card with hc
  have hPcard : (P.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 ⟨p, hp⟩).ne'
  have hQcard : (Pᶜ.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hP).ne'
  have hl : least hP' (shift hP u) = c * least hP u := by
    refine le_antisymm ((Finset.inf'_le _ (by simpa using hp)).trans (le_of_eq ?_))
      (Finset.le_inf' hP' _ fun i hi => ?_)
    · rw [shift, if_pos hp, hp0, zero_add]
    · rw [shift, if_pos (by simpa using hi)]
      exact le_add_of_nonneg_left (h0 i)
  funext i
  rw [shift, hl]
  by_cases hi : i ∈ P
  · rw [if_neg (by simpa using hi), shift, if_pos hi]
    ring
  · rw [if_pos (by simpa using hi), shift, if_neg hi, compl_compl, hc]
    field_simp
    ring

end SpineCalculus.Flip

end
