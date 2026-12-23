/-
Reduced words of simple reflections as reduced sequences.
-/
import Canon.GroupTheory.Coxeter.ReducedSequence
import Canon.Lemmas.RootSystem.ReducedWord
import Mathlib.Algebra.Group.End

/-!
# Reduced words

The simple reflections of the root lattice of a Cartan datum are permutations of the lattice.  A
word is reduced for the Cartan datum exactly when it is a reduced sequence for these permutations.

## Main results

* `SharedLemmasB.ReducedWords.reflection`: a simple reflection as a permutation.
* `SharedLemmasB.ReducedWords.isReducedWord_iff`: reduced words are reduced sequences.
-/

open QuantumGroup

namespace SharedLemmasB.ReducedWords

variable {I : Type*} (C : CartanDatum I)

/-- The simple reflection of the root lattice as a permutation of the lattice. -/
noncomputable def reflection (i : I) : Equiv.Perm (I →₀ ℤ) :=
  Function.Involutive.toPerm (C.rootLatticeReflection i)
    (C.rootLatticeReflection_rootLatticeReflection i)

/-- The product of the reflections of a word is the composite of the reflections of its letters. -/
theorem sequenceProduct_apply (w : List I) (μ : I →₀ ℤ) :
    Group.sequenceProduct (reflection C) w μ = C.wordProd w μ := by
  induction w with
  | nil => rfl
  | cons i w ih => exact congrArg (C.rootLatticeReflection i) ih

/-- The reduced words are the reduced sequences of simple reflections. -/
theorem isReducedWord_iff (w : List I) :
    C.IsReducedWord w ↔ Group.IsReducedSequence (reflection C) w := by
  refine forall_congr' fun w' => imp_congr_left ⟨fun h => ?_, fun h => ?_⟩
  · exact Equiv.ext fun μ => by rw [sequenceProduct_apply, sequenceProduct_apply, h]
  · exact AddMonoidHom.ext fun μ => by
      rw [← sequenceProduct_apply, ← sequenceProduct_apply, h]

end SharedLemmasB.ReducedWords
