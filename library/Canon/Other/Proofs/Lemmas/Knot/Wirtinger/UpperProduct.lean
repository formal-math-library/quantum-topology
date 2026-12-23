import Canon.Other.Proofs.Knot.Diagram.Components
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# The upper arcs met along a component of a diagram

Along a component of a diagram every lower visit contributes the upper arc there, with the sign
of the crossing, to the longitude; the product of the contributions is taken with the later ones
on the left.

## Main definitions

* `Canon.LinkDiagram.longitudeExponent`
* `Canon.LinkDiagram.upperProduct`
-/

noncomputable section

namespace Canon.LinkDiagram

variable (D : LinkDiagram) {G H : Type*} [Group G] [Group H]

/-- The exponent of the upper arc that a visit contributes to a longitude: none at an upper
visit, the sign of the crossing at a lower one. -/
def longitudeExponent (x : Fin D.numCrossings × Bool) : ℤ :=
  if x.2 then 0 else D.sign x.1

/-- The product of the upper arcs at the first `j` visits after `v`, each with the exponent that
the visit contributes to a longitude, later ones on the left. -/
def upperProduct (g : Fin D.numCrossings × Fin 4 → G) (v : Fin D.numCrossings × Bool) : ℕ → G
  | 0 => 1
  | j + 1 => g ((D.nextVisit^[j + 1] v).1, 1) ^ D.longitudeExponent (D.nextVisit^[j + 1] v) *
      upperProduct g v j

@[simp]
theorem upperProduct_zero (g : Fin D.numCrossings × Fin 4 → G)
    (v : Fin D.numCrossings × Bool) : D.upperProduct g v 0 = 1 := rfl

theorem upperProduct_succ (g : Fin D.numCrossings × Fin 4 → G)
    (v : Fin D.numCrossings × Bool) (j : ℕ) :
    D.upperProduct g v (j + 1) =
      g ((D.nextVisit^[j + 1] v).1, 1) ^ D.longitudeExponent (D.nextVisit^[j + 1] v) *
        D.upperProduct g v j := rfl

theorem map_upperProduct (φ : G →* H) (g : Fin D.numCrossings × Fin 4 → G)
    (v : Fin D.numCrossings × Bool) (j : ℕ) :
    φ (D.upperProduct g v j) = D.upperProduct (fun x => φ (g x)) v j := by
  induction j with
  | zero => exact map_one φ
  | succ j ih => rw [upperProduct_succ, upperProduct_succ, map_mul, map_zpow, ih]

end Canon.LinkDiagram

end
