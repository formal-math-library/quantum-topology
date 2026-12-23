/-
The triply graded homology from Hochschild cohomology and the one from Hochschild homology.
-/
import Canon.Lemmas.Soergel.Hochschild
import Canon.Soergel.TriplyGraded

/-!
# The two triply graded homologies

The triply graded homology of a complex of graded bimodules is taken with Hochschild cohomology
(`Soergel.triplyGradedHomology`) or with Hochschild homology (`Soergel.tripleHomology`).  The two
are isomorphic up to a change of the degrees.
-/

namespace SharedLemmasB

open Soergel

/-- The member at `(i, j, l)` of the homology from Hochschild cohomology is the part of Hochschild
degree `n - j`, polynomial degree `i + 2 j` and cohomological degree `l` of the homology from
Hochschild homology, `n` being the number of variables. -/
theorem nonempty_triplyGradedHomology_equiv_tripleHomology {k : Type} [CommRing k] {n : ℕ}
    (M : BimoduleComplex k n) (i j l : ℤ) :
    Nonempty (triplyGradedHomology M (i, j, l) ≃ₗ[k]
      tripleHomology M ((n : ℤ) - j) (i + 2 * j) l) :=
  ⟨HHH.equivTripleHomology M i j l⟩

end SharedLemmasB
