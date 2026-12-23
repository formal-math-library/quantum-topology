/-
The short strands of a diagram with other kinds of crossings.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.Composite
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Lemmas.SkeinStructure.LoopExpansion.Straighten.CrossingKinds
import Canon.Lemmas.StrandChord.BraidRep
import Canon.Lemmas.StrandChord.GlueChord

/-!
# Diagrams with other kinds of crossings

The short strands of a diagram with other kinds of crossings are those of the diagram.

## Main definitions

* `SkeinStructure.LoopExpansion.withPosStrand`: the short strands with other kinds of crossings.
-/

open StrandChord StrandChord.CompletedChordAlgebra
open ChordAlgebra (degreePart)

noncomputable section

namespace SkeinStructure.LoopExpansion

section Bands

variable {R : Type*} [CommRing R] [Algebra ℚ R] {κ : Type*} [DecidableEq κ] [Fintype κ]

/-- The twist of a band of two strands is the product of their twists and twice the element of
their crossing. -/
theorem pullU_band_rMatrix {a b : κ} (hab : a ≠ b) {f : κ → Option (Fin 1)}
    (hf : ∀ x, f x = some 0 ↔ x = a ∨ x = b) :
    pullU R f (rMatrix R 0 0) =
      rMatrix R a a * rMatrix R b b * (rMatrix R a b * rMatrix R a b) := by
  have hz : ∀ x y : κ, GradedCompletion.component (degreePart R κ) 0 (halfChord R x y) = 0 :=
    component_zero_halfChord R
  have hc : ∀ (x : κ) (y : CompletedChordAlgebra R κ), Commute (halfChord R x x) y :=
    commute_halfChord_self R
  have hF : Finset.univ.filter (fun x => f x = some 0) = {a, b} := by
    ext x
    simp [hf]
  apply Units.ext
  rw [val_pullU, pull_rMatrix, pull_halfChord, hF, Finset.sum_pair hab, Finset.sum_pair hab,
    Finset.sum_pair hab, halfChord_comm R b a,
    show halfChord R a a + halfChord R a b + (halfChord R a b + halfChord R b b) =
      halfChord R a a + halfChord R b b + (halfChord R a b + halfChord R a b) by abel,
    GradedCompletion.exp_add (by rw [map_add, hz, hz, add_zero])
      (by rw [map_add, hz, add_zero]) ((hc a _).add_left (hc b _)),
    GradedCompletion.exp_add (hz a a) (hz b b) (hc a _),
    GradedCompletion.exp_add (hz a b) (hz a b) (Commute.refl _)]
  rfl

end Bands

section Strands

open Kontsevich Kontsevich.ParenthesizedDiagram

variable {k : ℕ} (D : ParenthesizedDiagram k) (b : ℕ → Bool)

/-- The short strands of the diagram with other kinds of crossings are those of the diagram. -/
def withPosStrand : (withPos D b).Strand ≃ D.Strand :=
  Equiv.subtypeEquivRight fun x => by rw [dirs_withPos, levels_withPos, List.length_mapIdx]

/-- A strand keeps its point. -/
@[simp]
theorem withPosStrand_val (s : (withPos D b).Strand) : (withPosStrand D b s).1 = s.1 := rfl

end Strands

end SkeinStructure.LoopExpansion

end
