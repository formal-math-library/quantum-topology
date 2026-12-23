/-
The product of the orientation-reversal maps of a set of strands, as one gluing.
-/
import Canon.StrandChord.ElementaryTangleValue
import Canon.Lemmas.StrandChord.GlueSupport

/-!
# Reversing a set of strands at once

`StrandChord.ElementaryTangle.reverseStrands_apply`: the product of the orientation-reversal
maps of the strands of a set is the gluing that turns these strands upside down and keeps the
others; `StrandChord.ElementaryTangle.component_reverseStrands` is the same statement degree by
degree.
-/

namespace StrandChord

namespace ElementaryTangle

/-- The product of the orientation-reversal maps of the strands of a set turns all of them
upside down at once: each diagram gets the end points on these strands in the opposite order
and the sign `-1` to the number of these end points. -/
theorem reverseStrands_apply {n : ℕ} (rev : Finset (Fin n))
    (x : CompletedChordAlgebra ℂ (Fin n)) :
    reverseStrands rev x =
      CompletedChordAlgebra.glue ℂ (fun c => (c, 0)) (fun c => decide (c ∈ rev)) x := by
  have inj : Function.Injective (fun c : Fin n => (c, 0)) := fun _ _ h => (Prod.mk.inj h).1
  unfold reverseStrands
  induction rev using Finset.induction_on with
  | empty =>
    simp only [Finset.noncommProd_empty, Finset.notMem_empty, decide_false]
    exact (CompletedChordAlgebra.glue_self ℂ (fun _ => 0) x).symm
  | insert c s hc ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hc, Module.End.mul_apply, ih,
      reverseStrand_eq_glue]
    refine CompletedChordAlgebra.glue_glue ℂ inj inj _ _ inj (fun _ => rfl)
      (fun _ _ _ h => absurd h (lt_irrefl _)) (fun a => ?_) x
    by_cases ha : a = c
    · subst ha
      simp [hc]
    · simp [ha]

/-- In every degree, the product of the orientation-reversal maps of the strands of a set is
the gluing that turns these strands upside down. -/
theorem component_reverseStrands {n : ℕ} (rev : Finset (Fin n)) (d : ℕ)
    (x : CompletedChordAlgebra ℂ (Fin n)) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin n)) d (reverseStrands rev x) =
      ChordAlgebra.glue ℂ (fun c => (c, 0)) (fun c => decide (c ∈ rev))
        (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin n)) d x) := by
  rw [reverseStrands_apply, CompletedChordAlgebra.component_glue]

end ElementaryTangle

end StrandChord
