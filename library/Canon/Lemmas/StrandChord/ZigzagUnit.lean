/-
The zigzag of an associator is invertible.
-/
import Canon.Lemmas.KZAssociator.Calculus
import Canon.Lemmas.StrandChord.Completed
import Canon.Lemmas.StrandChord.GlueAlgebra
import Canon.Lemmas.StrandChord.Zigzag
import Canon.StrandChord.Associator

/-!
# The zigzag of an associator is invertible

The term of degree `0` of an associator is `1`, and gluing keeps the diagram without chords, so
the term of degree `0` of the zigzag of an associator is `1` (`StrandChord.component_zero_zigzag`).
Hence the zigzag is invertible in the completed algebra of chord diagrams on one strand
(`StrandChord.isUnit_zigzag`), and its inverse has the term `1` in degree `0`
(`StrandChord.component_zero_inverse_zigzag`).
-/

namespace StrandChord

open CompletedChordAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The term of degree `0` of the zigzag of an associator is `1`. -/
theorem component_zero_zigzag (h : IsAssociator R Φ) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) 0 (zigzag R Φ) = 1 := by
  unfold zigzag
  rw [component_glue, component_zero_eq_one_of_pull_eq_one R _ h.delete_zero]
  exact ChordAlgebra.glue_one (by decide) _

/-- The zigzag of an associator is invertible. -/
theorem isUnit_zigzag (h : IsAssociator R Φ) : IsUnit (zigzag R Φ) :=
  GradedCompletion.isUnit_of_component_zero_eq_one _ (component_zero_zigzag h)

/-- The term of degree `0` of the inverse of the zigzag of an associator is `1`. -/
theorem component_zero_inverse_zigzag (h : IsAssociator R Φ) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) 0
      (Ring.inverse (zigzag R Φ)) = 1 :=
  KZAssociator.component_zero_inverse (component_zero_zigzag h)

end StrandChord
