/-
The standard word of pairs of generators is the surface word.
-/
import Canon.Geometry.Manifold.FlatConnection.Moduli
import Canon.Lemmas.StableMappingClass.Generation.Blocks

/-!
# The word of pairs and the surface word

The standard word of a list of pairs `(a, b)` is the product of the words `a b a⁻¹ b⁻¹`.  It is
the word of the surface whose genus is the number of pairs, with the letters of the handle `i`
named by the pair `i`.

## Main results

* `Published3.Links.SurfaceWord.blocks_eq_map_surfaceWord`: the word of any list of pairs.
* `Published3.Links.SurfaceWord.surfaceWord_eq_blocks`: the surface word as such a word.
-/

open FlatConnection StableMappingClass.Generation

namespace Published3.Links.SurfaceWord

/-- The surface word is the standard word of the pairs of generators of its handles. -/
theorem surfaceWord_eq_blocks (g : ℕ) :
    surfaceWord g = blocks ((List.finRange g).map fun i => ((i, 0), (i, 1))) := by
  simp [surfaceWord, blocks, List.flatMap_map]

/-- **The standard word.**  The standard word of a list of pairs is the surface word of genus the
number of pairs, with the two letters of the handle `i` replaced by the members of the
pair `i`. -/
theorem blocks_eq_map_surfaceWord {α : Type*} (hs : List (α × α)) :
    blocks hs = (surfaceWord hs.length).map fun x =>
      (if x.1.2 = 0 then (hs.get x.1.1).1 else (hs.get x.1.1).2, x.2) := by
  conv_lhs => rw [← List.map_get_finRange hs, blocks, List.flatMap_map]
  simp [surfaceWord, List.map_flatMap]

end Published3.Links.SurfaceWord
