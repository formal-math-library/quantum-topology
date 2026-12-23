import Canon.Geometry.Manifold.FlatConnection.Moduli
import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Code
import Canon.Surface.ConjugacyProblem.Proofs.SurfaceWordProblem

/-!
# Relators of closed surfaces in numbered generators

The decision procedures for surface groups and for closed Seifert groups write the relator of a
closed surface in numbered generators. For orientable surfaces it is the official word
`FlatConnection.surfaceWord`, the product of the commutators of the generators. Non-orientable
surfaces have no official word; there the letters are those of the relator of the base.

## Main results

* `Published3.Links.SurfaceWords.surfaceRelator_eq`: surface groups.
* `Published3.Links.SurfaceWords.surfaceLetters_true`, `mk_surfaceLetters`: bases of Seifert
  fibrations.
-/

namespace Published3.Links.SurfaceWords

open NormalSurfaces.Conjugacy NormalSurfaces.SeifertClass LowDimensionalTopology.ClosedFibred

/-- A word put together from the words of the numbers below `g`. -/
theorem flatMap_range {α : Type*} (g : ℕ) (w : ℕ → List α) :
    (List.range g).flatMap w = (List.finRange g).flatMap fun i : Fin g => w i := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

/-- **The relator of a surface group** is the official one, the two generators of the `i`-th
handle having the numbers `2i` and `2i + 1`. -/
theorem surfaceRelator_eq (G : ℕ) : surfaceRelator G = genWord (FlatConnection.surfaceWord G) := by
  rw [surfaceRelator, genWord, FlatConnection.surfaceWord, List.map_flatMap, flatMap_range]
  rfl

/-- **The relator of an orientable base** with `r` cones is the official one, the two generators
of the `i`-th handle having the numbers `r + 2i + 1` and `r + 2i + 2`. -/
theorem surfaceLetters_true (g r : ℕ) :
    surfaceLetters true g r = (FlatConnection.surfaceWord g).map fun x =>
      (r + 2 * (x.1.1 : ℕ) + (x.1.2 : ℕ) + 1, x.2) := by
  rw [surfaceLetters, FlatConnection.surfaceWord, List.map_flatMap, flatMap_range]
  rfl

/-- The letters are those of the relator of the base, orientable or not, in numbered generators. -/
theorem mk_surfaceLetters (ε : Bool) (g r : ℕ) :
    FreeGroup.mk (surfaceLetters ε g r) =
      FreeGroup.map (LowDimensionalTopology.ClosedFibred.letterIndex ε g r ∘ some) (surfaceWord ε g r) :=
  (FreeGroup.lift_of_apply _).symm.trans ((eval_surfaceLetters FreeGroup.of).trans
    (DFunLike.congr_fun FreeGroup.map_eq_lift.symm _))

end Published3.Links.SurfaceWords
