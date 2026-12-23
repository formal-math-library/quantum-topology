import Canon.Geometry.Manifold.FlatConnection.Moduli
import Canon.Lemmas.Port.Combinatorics.SurfaceWord.Standard

/-!
# The relator of a closed orientable surface

The ported lemmas present the fundamental group of the closed orientable surface of genus `g` by the
product `Port.SurfaceWord.orientableWord g` of the commutators of `g` pairs of generators. It is the
element of the free group given by the official word `FlatConnection.surfaceWord g`.

## Main results

* `Published3.Links.SurfaceRelator.mk_surfaceWord`
-/

open scoped commutatorElement

namespace Published3.Links.SurfaceRelator

/-- **Surface relators.** The official word of the closed orientable surface of genus `g` spells the
product of commutators of the ported lemmas, for the same generators. -/
theorem mk_surfaceWord (g : ℕ) :
    FreeGroup.mk (FlatConnection.surfaceWord g) = Port.SurfaceWord.orientableWord g := by
  have h (l : List (Fin g)) :
      FreeGroup.mk (l.flatMap fun i =>
        [((i, (0 : Fin 2)), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)]) =
        (l.map fun i => ⁅FreeGroup.of (i, (0 : Fin 2)), FreeGroup.of (i, (1 : Fin 2))⁆).prod := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, ← ih, List.flatMap_cons, ← FreeGroup.mul_mk]
      rfl
  rw [Port.SurfaceWord.orientableWord, List.ofFn_eq_map]
  exact h _

end Published3.Links.SurfaceRelator
