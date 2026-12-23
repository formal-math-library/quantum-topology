/-
Closed braids along the second circle as toroidal closures of braids round an axis.
-/
import Canon.Lemmas.Braid.ShiftedStrand
import Canon.Lemmas.SkeinStructure.TorusLoops.AxisGroup
import Canon.Lemmas.SkeinStructure.TorusLoops.SlopeClosure

/-!
# Braids of the strands round the axis

A braid of the strands other than the axis is drawn along the second circle: its toroidal closure
is the decoration of that circle by its closure in the annulus.

## Main results

* `SkeinStructure.TorusLoops.decorate_closure_eq_value_strands`: the equality.
-/

noncomputable section

namespace SkeinStructure.TorusLoops

open Braid Braid.ClosedBraid Skein

variable {n : ℕ}

/-- The loop of a word moved one slot away from the axis. -/
theorem strandPos_map_shiftLetter_succ (w : List (Fin (n + 1 - 1) × Bool)) (k : Fin (n + 1))
    (θ : ℝ) :
    strandPos (w.map (shiftLetter 1 (show 1 + (n + 1) ≤ n + 2 by omega))) k.succ θ =
      strandPos w k θ := by
  have hρ : ∀ j, strandPerm (w.map (shiftLetter 1 (show 1 + (n + 1) ≤ n + 2 by omega))) j.succ =
      (strandPerm w j).succ := fun j => Fin.ext (by
    rw [strandPerm_map_shiftLetter_val 1 _ w (j := j) (by simp [add_comm]), Fin.val_succ, add_comm])
  rw [strandPos, strandPos, zpow_apply_of_semiconj hρ, List.length_map,
    strand_map_shiftLetter 1 _ w
      (j := (strandPerm w ^ ⌊θ / (2 * Real.pi)⌋) k) (by simp [add_comm])]
  simp [pagePos]
  ring

/-- The axis rests beyond the word moved away from it. -/
theorem strandPos_map_shiftLetter_zero (w : List (Fin (n + 1 - 1) × Bool)) (θ : ℝ) :
    strandPos (w.map (shiftLetter 1 (show 1 + (n + 1) ≤ n + 2 by omega))) (0 : Fin (n + 2)) θ =
      ((n : ℝ) + 2, 0) := by
  rw [strandPos, Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self
      (strandPerm_map_shiftLetter_of_notMem 1 _ w (Or.inl (by simp))),
    strand_map_shiftLetter_of_notMem 1 _ w (Or.inl (by simp))]
  simp [pagePos]

variable {R : Type*} [CommRing R] (a z δ : R)

/-- **The closure of a braid of the strands decorates the second circle.** -/
theorem decorate_closure_eq_value_strands {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0]) (n : ℕ)
    (w : List (Fin (n + 1 - 1) × Bool)) :
    Homfly.TorusAlgebra.decorate a z δ γ (Homfly.FramedAnnulus.closure a z δ w) =
      value a z δ n (strands n (BraidGroup.mk (n + 1) (FreeGroup.mk w))) := by
  set w' := w.map (shiftLetter 1 (show 1 + (n + 1) ≤ n + 2 by omega))
  have h0 : strandPerm w' (0 : Fin (n + 2)) = 0 :=
    strandPerm_map_shiftLetter_of_notMem 1 _ w (Or.inl (by simp))
  obtain ⟨ε, hε⟩ := exists_torusWidth (isConfLoop_strandPos w') h0
  rw [value, show (strands n (BraidGroup.mk (n + 1) (FreeGroup.mk w)) : BraidGroup (n + 2)) =
    BraidGroup.mk (n + 2) (FreeGroup.mk w') from (mk_map_shiftLetter 1 _ w).symm,
    closure_mk a z δ h0 hε]
  refine decorate_closure a z δ (ι := Fin.succ) (A := (n : ℝ) + 2) (isConfLoop_strandPos w') h0
    (Fin.succ_injective _) Fin.succ_ne_zero (fun b hb => ⟨b.pred hb, Fin.succ_pred b hb⟩)
    (fun k => Fin.ext (by
      rw [strandPerm_map_shiftLetter_val 1 _ w (j := k) (by simp [add_comm]), Fin.val_succ,
        add_comm]))
    (fun k θ => by rw [strandPos_map_shiftLetter_succ]) (fun k θ => by
      rw [strandPos_map_shiftLetter_succ]) (fun θ => by rw [strandPos_map_shiftLetter_zero])
    (fun θ => by rw [strandPos_map_shiftLetter_zero]) (fun k θ => ?_) hγ _
    (mk_eq_torusClass _ h0 hε)
  have := (strand_re_mem w ((strandPerm w ^ ⌊θ / (2 * Real.pi)⌋) k)
    (w.length * Int.fract (θ / (2 * Real.pi)))).1
  simp only [strandPos, pagePos]
  push_cast
  linarith

end SkeinStructure.TorusLoops
