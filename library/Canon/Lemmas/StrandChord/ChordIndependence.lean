/-
The chords on three strands are linearly independent, and two of them do not commute.
-/
import Canon.Lemmas.StrandChord.BraidWeight
import Canon.Lemmas.StrandChord.Completed

/-!
# Linear independence of the chords on three strands

The additive map `ChordAlgebra.braidFunctional` is linear.  Its values on the products of a
combination of the three diagrams with one chord on three strands with single chords give back
the coefficients of the combination, so the three chords are linearly independent, in the
algebra of chord diagrams and in its completion.  In the completion the chord joining the first
two strands and the chord joining the last two strands do not commute.
-/

namespace StrandChord

open Diagram

namespace ChordAlgebra

variable (R : Type*) [CommRing R]

/-- The additive map given by the weight is linear over the ring of coefficients. -/
theorem braidFunctional_smul (c : R) (x : ChordAlgebra R (Fin 3)) :
    braidFunctional R (c • x) = c * braidFunctional R x := by
  have h : ∀ y, braidFunctional R (mk R (Fin 3) y) = braidSum R y := by
    intro y
    have h := RingQuot.addLift_mkRingHom (FourTermRel R (Fin 3)) (braidSum R).toAddMonoidHom
      (fun u v x y h => braidSum_mul_mul R u v x y h) y
    rw [← RingQuot.mkAlgHom_coe R] at h
    exact h
  obtain ⟨y, rfl⟩ : ∃ y, mk R (Fin 3) y = x :=
    RingQuot.mkAlgHom_surjective R (FourTermRel R (Fin 3)) x
  rw [← map_smul, h, h, map_smul, smul_eq_mul]

variable {R}

/-- The three diagrams with one chord on three strands are linearly independent in the algebra
of chord diagrams. -/
theorem smul_chord_add_eq_zero {x y z : R}
    (h : x • of R (Fin 3) (chord 0 1) + y • of R (Fin 3) (chord 0 2) +
      z • of R (Fin 3) (chord 1 2) = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have key : ∀ A B : Diagram (Fin 3),
      x * ((braidWeight (A * chord 0 1 * B) : ℤ) : R) +
        y * ((braidWeight (A * chord 0 2 * B) : ℤ) : R) +
        z * ((braidWeight (A * chord 1 2 * B) : ℤ) : R) = 0 := by
    intro A B
    have h1 := congrArg (fun w => braidFunctional R (of R (Fin 3) A * w * of R (Fin 3) B)) h
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, map_add, braidFunctional_smul,
      ← map_mul, braidFunctional_of, mul_zero, zero_mul, map_zero] at h1
    exact h1
  have h1 := key 1 (chord 0 1)
  have h2 := key 1 (chord 1 2)
  have h3 := key (chord 0 1) 1
  rw [show braidWeight (1 * chord (0 : Fin 3) 1 * chord 0 1) = 0 by decide,
    show braidWeight (1 * chord (0 : Fin 3) 2 * chord 0 1) = 1 by decide,
    show braidWeight (1 * chord (1 : Fin 3) 2 * chord 0 1) = 0 by decide] at h1
  rw [show braidWeight (1 * chord (0 : Fin 3) 1 * chord 1 2) = 1 by decide,
    show braidWeight (1 * chord (0 : Fin 3) 2 * chord 1 2) = -1 by decide,
    show braidWeight (1 * chord (1 : Fin 3) 2 * chord 1 2) = 0 by decide] at h2
  rw [show braidWeight (chord (0 : Fin 3) 1 * chord 0 1 * 1) = 0 by decide,
    show braidWeight (chord (0 : Fin 3) 1 * chord 0 2 * 1) = 0 by decide,
    show braidWeight (chord (0 : Fin 3) 1 * chord 1 2 * 1) = 1 by decide] at h3
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, zero_add, add_zero,
    mul_neg] at h1 h2 h3
  subst h1
  exact ⟨by rwa [neg_zero, add_zero] at h2, rfl, h3⟩

end ChordAlgebra

namespace CompletedChordAlgebra

variable {R : Type*} [CommRing R]

/-- The three diagrams with one chord on three strands are linearly independent in the completed
algebra of chord diagrams. -/
theorem smul_chord_add_eq_zero {x y z : R}
    (h : x • ofDiagram R (chord (0 : Fin 3) 1) + y • ofDiagram R (chord (0 : Fin 3) 2) +
      z • ofDiagram R (chord (1 : Fin 3) 2) = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have h1 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 1) h
  rw [map_add, map_add, map_smul, map_smul, map_smul, component_ofDiagram, component_ofDiagram,
    component_ofDiagram, degree_chord, degree_chord, degree_chord, if_pos rfl, if_pos rfl,
    if_pos rfl, map_zero] at h1
  exact ChordAlgebra.smul_chord_add_eq_zero h1

/-- Two combinations of the three diagrams with one chord on three strands are equal only if
they have the same coefficients. -/
theorem smul_chord_add_inj {x y z x' y' z' : R}
    (h : x • ofDiagram R (chord (0 : Fin 3) 1) + y • ofDiagram R (chord (0 : Fin 3) 2) +
        z • ofDiagram R (chord (1 : Fin 3) 2) =
      x' • ofDiagram R (chord (0 : Fin 3) 1) + y' • ofDiagram R (chord (0 : Fin 3) 2) +
        z' • ofDiagram R (chord (1 : Fin 3) 2)) : x = x' ∧ y = y' ∧ z = z' := by
  have h1 : (x - x') • ofDiagram R (chord (0 : Fin 3) 1) +
      (y - y') • ofDiagram R (chord (0 : Fin 3) 2) +
      (z - z') • ofDiagram R (chord (1 : Fin 3) 2) = 0 := by
    rw [sub_smul, sub_smul, sub_smul, ← sub_eq_zero.mpr h]
    abel
  obtain ⟨hx, hy, hz⟩ := smul_chord_add_eq_zero h1
  exact ⟨sub_eq_zero.mp hx, sub_eq_zero.mp hy, sub_eq_zero.mp hz⟩

/-- In the completed algebra of chord diagrams on three strands the chord joining the first two
strands and the chord joining the last two strands do not commute. -/
theorem ofDiagram_chord_mul_ne [Nontrivial R] :
    ofDiagram R (chord (0 : Fin 3) 1) * ofDiagram R (chord (1 : Fin 3) 2) ≠
      ofDiagram R (chord (1 : Fin 3) 2) * ofDiagram R (chord (0 : Fin 3) 1) := by
  intro h
  rw [← ofDiagram_mul, ← ofDiagram_mul] at h
  have h2 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 2) h
  rw [component_ofDiagram, component_ofDiagram, degree_mul, degree_mul, degree_chord,
    degree_chord, if_pos rfl, if_pos rfl] at h2
  have h3 := congrArg (ChordAlgebra.braidFunctional R) h2
  rw [ChordAlgebra.braidFunctional_of, ChordAlgebra.braidFunctional_of,
    show braidWeight (chord (0 : Fin 3) 1 * chord 1 2) = 1 by decide,
    show braidWeight (chord (1 : Fin 3) 2 * chord 0 1) = 0 by decide] at h3
  simp at h3

end CompletedChordAlgebra

end StrandChord
