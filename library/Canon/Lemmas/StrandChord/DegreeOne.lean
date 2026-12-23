/-
The part of degree one of the algebra of chord diagrams on strands.
-/
import Canon.Lemmas.StrandChord.Lines
import Canon.Lemmas.StrandChord.Chords
import Canon.Lemmas.RingTheory.GradedCompletion
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The chord diagrams with one chord

No four-term relation involves a diagram with one chord, so the classes of the diagrams with one
chord are linearly independent in the algebra of chord diagrams on strands.  On three strands
there are six of them and on two strands three, which gives the rank of the part of degree one.
The terms of a fixed degree of the elements of a graded completion fill the graded piece of
that degree.
-/

namespace GradedCompletion

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [SetLike.GradedMonoid 𝒜]

/-- The terms of degree `d` of the elements of the graded completion are exactly the elements
of the graded piece of degree `d`. -/
theorem range_component (d : ℕ) : LinearMap.range (component 𝒜 d) = 𝒜 d := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact component_mem d x
  · intro a ha
    exact ⟨ofHomogeneous 𝒜 d ⟨a, ha⟩, component_ofHomogeneous_self d ⟨a, ha⟩⟩

end GradedCompletion

namespace StrandChord

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι]

/-- For a diagram `E` with one chord there is a linear functional on the algebra of chord
diagrams that takes the value `1` on the class of `E` and `0` on the class of every other
diagram: the diagrams of a four-term relation have at least two chords. -/
theorem exists_linearMap_of_eq_ite {E : Diagram ι} (hE : E.degree = 1) :
    ∃ Φ : ChordAlgebra R ι →ₗ[R] R, ∀ D, Φ (of R ι D) = if D = E then 1 else 0 := by
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_linearMap R
    (fun D : Diagram ι => if D = E then (1 : R) else 0) (by
      intro D x y r hxy
      have hne : ∀ k, D.fourTerm x y r k ≠ E := fun k h => by
        have h1 := degree_fourTerm D x y r k
        rw [h, hE] at h1
        have h2 : 0 < D.degree := Finset.card_pos.mpr ⟨_, hxy⟩
        omega
      simp only [if_neg (hne _)])
  exact ⟨Φ, hΦ⟩

/-- The classes of pairwise different diagrams with one chord are linearly independent. -/
theorem linearIndependent_of_of_degree_eq_one {κ : Type*} (E : κ → Diagram ι)
    (hE : ∀ k, (E k).degree = 1) (hinj : Function.Injective E) :
    LinearIndependent R fun k => of R ι (E k) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg j hj
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_of_eq_ite R (hE j)
  have h := congrArg Φ hg
  rw [map_sum, map_zero] at h
  rw [Finset.sum_eq_single j] at h
  · rwa [map_smul, hΦ, if_pos rfl, smul_eq_mul, mul_one] at h
  · intro k _ hkj
    rw [map_smul, hΦ, if_neg (fun e => hkj (hinj e)), smul_zero]
  · intro hj'
    exact absurd hj hj'

/-- The six diagrams with one chord on three strands. -/
def chordsThree : Fin 6 → Diagram (Fin 3) :=
  ![chord 0 0, chord 0 1, chord 0 2, chord 1 1, chord 1 2, chord 2 2]

/-- The three diagrams with one chord on two strands. -/
def chordsTwo : Fin 3 → Diagram (Fin 2) :=
  ![chord 0 0, chord 0 1, chord 1 1]

/-- On three strands the part of degree one is spanned by the classes of the six diagrams with
one chord. -/
theorem degreePart_one_fin_three :
    degreePart R (Fin 3) 1 =
      Submodule.span R (Set.range fun k => of R (Fin 3) (chordsThree k)) := by
  rw [degreePart_one]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    fin_cases i <;> fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, congrArg _ (chord_comm (i := (0 : Fin 3)) (j := 1) (by decide))⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨2, congrArg _ (chord_comm (i := (0 : Fin 3)) (j := 2) (by decide))⟩
    · exact ⟨4, congrArg _ (chord_comm (i := (1 : Fin 3)) (j := 2) (by decide))⟩
    · exact ⟨5, rfl⟩
  · rintro ⟨k, rfl⟩
    fin_cases k
    · exact ⟨(0, 0), rfl⟩
    · exact ⟨(0, 1), rfl⟩
    · exact ⟨(0, 2), rfl⟩
    · exact ⟨(1, 1), rfl⟩
    · exact ⟨(1, 2), rfl⟩
    · exact ⟨(2, 2), rfl⟩

/-- On two strands the part of degree one is spanned by the classes of the three diagrams with
one chord. -/
theorem degreePart_one_fin_two :
    degreePart R (Fin 2) 1 =
      Submodule.span R (Set.range fun k => of R (Fin 2) (chordsTwo k)) := by
  rw [degreePart_one]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    fin_cases i <;> fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨1, congrArg _ (chord_comm (i := (0 : Fin 2)) (j := 1) (by decide))⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨k, rfl⟩
    fin_cases k
    · exact ⟨(0, 0), rfl⟩
    · exact ⟨(0, 1), rfl⟩
    · exact ⟨(1, 1), rfl⟩

/-- Over a field the part of degree one of the algebra of chord diagrams on three strands has
dimension six. -/
theorem finrank_degreePart_one_fin_three (K : Type*) [Field K] :
    Module.finrank K (degreePart K (Fin 3) 1) = 6 := by
  rw [degreePart_one_fin_three,
    finrank_span_eq_card (linearIndependent_of_of_degree_eq_one K chordsThree
      (by decide) (by decide))]
  rfl

/-- Over a field the part of degree one of the algebra of chord diagrams on two strands has
dimension three. -/
theorem finrank_degreePart_one_fin_two (K : Type*) [Field K] :
    Module.finrank K (degreePart K (Fin 2) 1) = 3 := by
  rw [degreePart_one_fin_two,
    finrank_span_eq_card (linearIndependent_of_of_degree_eq_one K chordsTwo
      (by decide) (by decide))]
  rfl

end ChordAlgebra

end StrandChord
