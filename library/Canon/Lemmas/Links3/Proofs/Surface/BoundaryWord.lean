/-
The words of the boundary circles of a surface made of crosscaps.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.CrosscapLoops
import Canon.Published3.Surface.BoundaryWord

/-!
# The boundary words of a surface that is not orientable

The words of the boundary circles in the free group on the crosscaps and the holes are the official
boundary words, after the letters have been renamed.

## Main results

* `Published3.Links.BoundaryWord.map_letter_boundaryWord`.
-/

namespace Published3.Links.BoundaryWord

/-- The free generators of a surface with `g` crosscaps and `m + 1` boundary circles: the crosscaps
and the first `m` circles. -/
def letter (g m : ℕ) : Fin g ⊕ Fin m ≃ Seifert.Generator g m false where
  toFun := Sum.elim .v .a
  invFun
    | .a i => .inr i
    | .v j => .inl j
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

/-- **The boundary words of a surface that is not orientable** are the official ones. -/
theorem map_letter_boundaryWord (g m : ℕ) (j : Fin (m + 1)) :
    FreeGroup.map (letter g m) (NormalSurfaces.SeifertClass.Crosscap.boundaryWord g m j) =
      boundaryWord false g m j := by
  induction j using Fin.lastCases with
  | last =>
    simp [NormalSurfaces.SeifertClass.Crosscap.boundaryWord_last, boundaryWord,
      Seifert.orbifoldWord, letter, map_list_prod, List.ofFn_eq_map, Function.comp_def]
  | cast j => simp [boundaryWord, letter]

end Published3.Links.BoundaryWord
