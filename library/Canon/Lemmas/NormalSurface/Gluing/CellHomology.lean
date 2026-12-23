/-
The Euler characteristic of the cells of coordinates.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellPieces

/-!
# Euler characteristic of the cells

The cells of coordinates are read as the surface of their flags: the Euler characteristics agree
(`TetrahedralGluing.HasEulerCharacteristic.eq_eulerChar`).  Hence connected cells have Euler
characteristic at most two.

Coordinates are compatible and have at most one octagon of each type in a tetrahedron.
-/

open Equiv StateCircles

namespace TetrahedralGluing

open NormalSurface FlagSurface

variable {τ : Type} (g : TetrahedralGluing τ) {x : τ × Fin 10 → ℕ}
  (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))

variable (hc : IsCompatible x) (hoct : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1)

variable [Fintype τ] (hrev : g.HasNoReversedEdge)

include hc hoct hrev in
/-- The Euler characteristic of coordinates is that of their flags. -/
theorem HasEulerCharacteristic.eq_eulerChar {χ : ℤ} (h : g.HasEulerCharacteristic x χ) :
    χ = eulerChar (endPerm x) (sidePerm x) (g.sheetPerm hx) := by
  have h4 := (g.isFlagSurface hx).card_eq_four_mul
  rw [card_cellFlag] at h4
  have hsum : (∑ t, ∑ a, ∑ b, (arcSum x (t, a) b : ℤ)) =
      2 * (numCircles (endPerm x) (g.sheetPerm hx) : ℤ) := by
    exact_mod_cast (by omega : ∑ t, ∑ a, ∑ b, arcSum x (t, a) b =
      2 * numCircles (endPerm x) (g.sheetPerm hx))
  have hp : (∑ p, (x p : ℤ)) = (numCircles (endPerm x) (sidePerm x) : ℤ) := by
    exact_mod_cast (numCircles_endPerm_sidePerm hc hoct).symm
  unfold HasEulerCharacteristic eulerTwice at h
  rw [hsum, hp, g.coordinateWeight_eq_numCircles hx hrev] at h
  unfold eulerChar
  omega

variable (hcon : g.IsConnectedCoordinates x)

include hx hc hoct hrev hcon in
/-- **Connected cells have Euler characteristic at most two.** -/
theorem HasEulerCharacteristic.le_two {χ : ℤ} (h : g.HasEulerCharacteristic x χ) : χ ≤ 2 :=
  (HasEulerCharacteristic.eq_eulerChar g hx hc hoct hrev h).trans_le
    ((g.isFlagSurface hx).eulerChar_le_two (hcon.isConnected hc hoct hx))

end TetrahedralGluing
