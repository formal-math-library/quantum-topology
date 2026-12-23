import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.TurnDoubling
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.BandSite

/-!
# A zigzag with a crossing

A zigzag with a crossing of its first and last piece is a zigzag with the framing changed by one:
the crossing with both pieces of the cup drops out, and the opposite crossing at the cap becomes a
chord with both ends on the strand.

## Main results

* `Canon.FiniteType.join_kink`
-/

noncomputable section

namespace Canon.FiniteType

open Gluing StrandBlocks HorizontalChordAlgebra ChordSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R] {m : ℕ} {a b : Fin m}

/-- A half-twist with a pair of strands at a turn is one modulo slides. -/
theorem congrMod_halfBraid_pair {B : Finset (Fin m)} (hab : a ≠ b) (ha : a ∉ B) (hb : b ∉ B)
    (c : ℤ) : CongrMod (slideSubmodule a b) (halfBraid (R := R) B ({a} ∪ {b}) c) 1 := by
  have hd : Disjoint B ({a} ∪ {b}) := by simp [ha, hb]
  have e : ∀ C : Finset (Fin m), Disjoint B C → halfBraid (R := R) B C c =
      strandMapSeries (blockMap B C ∅) (halfBraid ({0} : Finset (Fin 3)) {1} c) := fun C hC => by
    obtain ⟨h0, h1, -⟩ := preimage_blockMap hC (Finset.disjoint_empty_right B)
      (Finset.disjoint_empty_right C)
    rw [strandMapSeries_halfBraid _ (by decide), h0, h1]
  have h1 : halfBraid (R := R) B ∅ c = 1 := by
    rw [halfBraid, expHalf, GradedCompletion.exp_congr (y := 0) (by simp [pairChord]) _]
    exact GradedCompletion.exp_zero
  rw [← h1, e _ hd, e ∅ (Finset.disjoint_empty_right B)]
  refine congrMod_strandMapSeries_erase hab (fun k hk => ?_) ?_ ?_ ?_ _
  · obtain ⟨h₁, h₂⟩ := (mem_avoiding a b).1 hk
    simp [blockMap, h₁, h₂]
  · simp [blockMap, ha, hb]
  · simp [blockMap, ha]
  · simp [blockMap, hb]

variable {Φ : FreeSeries R (Fin 2)} (hΦ : IsDrinfeldSeries Φ)
include hΦ

/-- A zigzag with a crossing is a zigzag with the framing changed by its sign. -/
theorem join_kink {c : ℤ} (hc : c = 1 ∨ c = -1)
    (h0 : GradedCompletion.component 0
      (algebraMap ℚ R ((c : ℚ) / 2) • singleChord (R := R) (0 : Fin 1) 0) = 0) :
    join isGluing_zigzagPath
        (toChordSeries (assoc {2} {0} {1} Φ * halfBraid {0} {2} c * assoc {1} {2} {0} Φ)) =
      zigzagSeries Φ *
        GradedCompletion.exp (algebraMap ℚ R ((c : ℚ) / 2) • singleChord 0 0) h0 := by
  let none₃ : Fin 0 ↪ Fin 3 := ⟨Fin.elim0, fun a => a.elim0⟩
  have hbottom : ∀ w, join isGluing_zigzagPath
      (w * toChordSeries (halfBraid (R := R) {0} ({2} ∪ {1}) c)) =
        join isGluing_zigzagPath w := fun w => by
    have h := join_cupCongr isGluing_zigzagPath (c := 0) (L₁ := [(0, true)]) (L₂ := []) (a := 1)
      (b := 2) rfl (ι := none₃) (fun s => s.elim0) (fun s => s.elim0)
      (congrMod_halfBraid_pair (R := R) (B := {0}) (a := (1 : Fin 3)) (b := 2) (by decide)
        (by decide) (by decide) (-c)) w 1
    rw [antipodeSeries_halfBraid, neg_neg, Finset.union_comm] at h
    simpa using h
  set r : R := algebraMap ℚ R (1 / 2) * ((-c : ℤ) : R) with hr
  have hu : GradedCompletion.component 0 (r • singleChord (R := R) (0 : Fin 3) 1) = 0 := by
    rw [map_smul, component_zero_singleChord]
    exact smul_zero _
  have hhalf : toChordSeries (halfBraid (R := R) ({0} : Finset (Fin 3)) {1} (-c)) =
      GradedCompletion.evalSeries (r • singleChord 0 1) hu (PowerSeries.exp R) := by
    rw [halfBraid, toChordSeries_expHalf, GradedCompletion.exp]
    refine GradedCompletion.evalSeries_congr ?_ _ _
    rw [map_smul]
    simp [pairChord, toChordSeries_chordSeries (0 : Fin 3) 1 (by decide), hr, smul_smul]
  have hv : -r = algebraMap ℚ R ((c : ℚ) / 2) := by
    rw [hr, Int.cast_neg, mul_neg, neg_neg, ← map_intCast (algebraMap ℚ R) c, ← map_mul]
    congr 1
    ring
  rw [assoc_halfBraid_assoc_kink hΦ (a := ({0} : Finset (Fin 3))) (M := {1}) (N := {2})
    (by decide) (by decide) (by decide) hc, map_mul toChordSeries, map_mul toChordSeries, hbottom,
    hhalf,
    join_evalSeries_cap isGluing_zigzagPath (c := 0) (L₁ := []) (L₂ := [(2, true)]) (a := 0)
      (b := 1) rfl r hu rfl h0 (by rw [hv]) (PowerSeries.exp R)]
  exact (commute_evalSeries _ ((commute_singleChord_self 0 _).smul_left _) _).eq

end Canon.FiniteType

end
