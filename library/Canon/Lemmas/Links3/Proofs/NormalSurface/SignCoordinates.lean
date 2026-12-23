import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.SignDiscs
import Canon.Published3.NormalSurface.SeparatingCoordinates

/-!
# Coordinates given by signs

Signs at the corners of tetrahedra separate the corners into two classes, and give at most one disc
in each tetrahedron, the one between the classes.  The numbers of these discs are the official
coordinates of a separating surface.

## Main results

* `Published3.Links.SignCoordinates.signCoords_eq`.
-/

open NormalSurfaces NormalSurfaces.Haken

namespace Published3.Links.SignCoordinates

/-- The disc in one tetrahedron. -/
theorem signType_eq : ∀ (u : Fin 4 → Bool) (k : Fin 7), signType u (k.castLE (by norm_num)) =
    if discSide k = ({a | u a = true} : Finset (Fin 4)) ∨
      discSide k = ({a | u a = true} : Finset (Fin 4))ᶜ then 1 else 0 := by
  decide

/-- The coordinates given by signs are those of the surface that separates the corners with one sign
from the corners with the other sign, and there is no octagon. -/
theorem signCoords_eq {n : ℕ} (s : Fin n → Fin 4 → Bool) (t : Fin n) (k : Fin 10) :
    signCoords s (t, k) =
      if h : k.val < 7 then separatingCoordinates (fun t => {a | s t a = true}) (t, ⟨k, h⟩)
      else 0 := by
  split_ifs with h
  · exact signType_eq (s t) ⟨k, h⟩
  · exact dif_neg h

end Published3.Links.SignCoordinates
