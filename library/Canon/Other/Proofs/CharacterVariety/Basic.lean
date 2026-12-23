import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.KrullDimension.Basic

/-!
# The `SL₂(ℂ)`-character variety of a group

The characters of representations `G →* SL(2, ℂ)` form a set of functions on `G`. Its algebraic
structure is carried by `coordinateRing G`, the algebra of functions on that set that the trace
functions generate: irreducible components are its minimal primes.
-/

open Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety

universe u v

variable {G : Type u} [Group G]

/-- The character of a representation in `SL₂`: the trace of its matrix at each group element.

-/
def character {R : Type v} [CommRing R] (ρ : G →* SL(2, R)) (g : G) : R :=
  (ρ g : Matrix (Fin 2) (Fin 2) R).trace

variable (G)

/-- The `SL₂(ℂ)`-character variety of `G`, as a set: all characters of representations
`G →* SL(2, ℂ)`. Its algebraic structure is given by `coordinateRing G`.

-/
def characterVariety : Set (G → ℂ) :=
  Set.range (character (R := ℂ))

/-- The trace function of `g` on the character variety: the value of a character at `g`.

-/
def traceFunction (g : G) : characterVariety G → ℂ :=
  fun χ => χ.1 g

/-- The coordinate ring of the character variety: the algebra of complex functions on the set of
characters that the trace functions generate.



-/
noncomputable def coordinateRing : Subalgebra ℂ (characterVariety G → ℂ) :=
  Algebra.adjoin ℂ (Set.range (traceFunction G))

/-- The irreducible components of the character variety, each given by its ideal of functions:
the minimal prime ideals of the coordinate ring.

-/
def componentIdeals : Set (Ideal (coordinateRing G)) :=
  minimalPrimes (coordinateRing G)

/-- The dimension of the subvariety that an ideal of the coordinate ring cuts out, such as an
irreducible component: the Krull dimension of its coordinate ring.



-/
noncomputable def subvarietyDim (P : Ideal (coordinateRing G)) : WithBot ℕ∞ :=
  ringKrullDim (coordinateRing G ⧸ P)

end Canon.CharacterVariety
